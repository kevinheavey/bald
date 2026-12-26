#![forbid(unsafe_code)]
mod spelling;
use anyhow::{Context, Result, ensure};
use bald_args_diagnostics::ColorMode;
use bald_error::implementation::{io_context_message, literal, message, missing, missing_message};
use bald_input_selection::wasm::{Mode as InputMode, Search};
use bald_lld_lto_options::wasm::{Requests as WorkerRequests, ThreadError, cache_policy};
use bald_wasm_binary::build_id;
use bald_wasm_memory_policy::args::{Operand, Requests};
use bald_wasm_options::Options;
use bald_wasm_output_kind as output;
use bald_wasm_unresolved::{Flag as UnresolvedFlag, Requests as UnresolvedRequests};
use std::io::Write as _;
use std::path::PathBuf;
#[cold]
fn configuration_error(
    partitions: Option<&str>,
    unresolved: Option<&str>,
    numbers: Option<bald_wasm_memory_policy::args::Errors<'_, '_>>,
    threads: Option<ThreadError>,
    build_id: Option<build_id::StyleError<'_>>,
    interfaces: Option<output::InterfaceConflicts>,
    limit: usize,
) -> anyhow::Error {
    let partitions = partitions.map(|v| format!("--lto-partitions={v}: number expected, but got '{v}'"));
    let unresolved = unresolved.map(|v| format!("unknown --unresolved-symbols value: {v}"));
    let threads = threads.map(|error| match error {
        ThreadError::Invalid(v) => format!("--threads: expected a positive integer, but got '{v}'"),
        ThreadError::AboveLimit(v) => format!("--threads: expected a count in 1..={}, got {v}", bald_env::MAX_THREADS),
    });
    let numbers = numbers.into_iter().flat_map(|errors| errors.diagnostics()).map(|error| error.to_string());
    let build_id = build_id.map(|error| error.to_string());
    let interfaces = interfaces.into_iter().flat_map(output::InterfaceConflicts::messages).map(str::to_owned);
    message(
        output::limit_errors(
            partitions.into_iter().chain(unresolved).chain(numbers).chain(threads).chain(build_id).chain(interfaces),
            limit,
        )
        .collect::<Vec<_>>()
        .join("\n"),
    )
}
#[cold]
fn link_error(
    link: Option<output::link::Errors<'_>>,
    backend: Option<bald_lld_lto_options::wasm::BackendErrors>,
    limit: usize,
) -> anyhow::Error {
    let partitions = backend
        .as_ref()
        .filter(|e| e.zero_partitions())
        .map(|_| "--lto-partitions: number of threads must be > 0".to_owned());
    let jobs = backend.and_then(|e| e.invalid_jobs()).map(|text| format!("--thinlto-jobs: invalid job count: {text}"));
    let errors = output::link::Errors::with_workers(link, partitions.into_iter().chain(jobs));
    message(output::limit_errors(errors, limit).collect::<Vec<_>>().join("\n"))
}
fn trim_allowlist(line: &str) -> &str {
    let bytes = line.as_bytes();
    let padding = |b: &u8| *b == b' ' || b.wrapping_sub(b'\t') <= b'\r' - b'\t';
    let start = bytes.iter().take_while(|b| padding(b)).count();
    let end = bytes[start..].iter().rposition(|b| !padding(b)).map_or(start, |at| start + at + 1);
    // Only single-byte ASCII padding is removed, preserving UTF-8 boundaries.
    &line[start..end]
}
/// Write command output (help or version text) to stdout, failing cleanly
/// rather than panicking when stdout is closed or full.
fn write_stdout(text: &str) -> Result<()> {
    use std::io::Write as _;
    let mut stdout = std::io::stdout().lock();
    stdout.write_all(text.as_bytes()).and_then(|()| stdout.flush()).context("cannot write command output")
}

fn integer<T: std::str::FromStr>(text: &str) -> Result<T> {
    if text.is_empty() || !text.bytes().all(|b| b.is_ascii_digit()) {
        return Err(message(format!("number expected: {text}")));
    }
    text.parse().map_err(|_| message(format!("number expected: {text}")))
}
fn lto_level(text: &str) -> Result<u8> {
    let level = integer::<u8>(text).context("invalid LTO optimization level")?;
    if level > 3 {
        return Err(literal("LTO optimization level must be 0 through 3"));
    }
    Ok(level)
}

fn codegen_level(text: &str) -> Result<u8> {
    let level = integer::<u8>(text)?;
    if level > 3 {
        return Err(literal("LTO code-generation level must be 0 through 3"));
    }
    Ok(level)
}
/// Read a -z value as wasm-ld does, with a C-style radix prefix: 0x, 0b,
/// 0o or a leading 0.
fn auto_radix(text: &str) -> Result<u64> {
    bald_args_spelling::numbers::llvm_unsigned(text, 0).ok_or_else(|| message(format!("invalid number: {text}")))
}

fn feature_list(text: &str) -> std::collections::BTreeSet<String> {
    text.split(',').filter(|s| !s.is_empty()).map(str::to_owned).collect()
}
/// The first candidate for `-l name` that exists. Those tried before it go
/// to `misses`.
fn library(name: &str, search: &[PathBuf], static_only: bool, misses: &mut Vec<PathBuf>) -> Result<PathBuf> {
    bald_input_selection::find(search, name, static_only, |dir, filename| {
        let candidate = bald_input_selection::wasm::candidate_path(dir, filename);
        if candidate.exists() {
            Some(candidate)
        } else {
            misses.push(candidate);
            None
        }
    })
    .ok_or_else(|| message(format!("cannot find library {name}")))
}
/// A command-line input: a file, or a `-l` name searched for once the link
/// mode is known.
enum Named {
    Path(PathBuf),
    Library(String),
}
/// Whether objects at these paths carry debug information; `None` when none
/// could be read (see `bald_debug_probe::sample`).
pub type DebugProbe = fn(&[&std::path::Path]) -> Option<bool>;

pub const HELP: &str = include_str!("help.txt");
pub type InputProbe = fn(&bald_par::Par, &mut dyn Iterator<Item = &std::path::Path>) -> bool;
type Parsed = Option<(Options, bald_args_diagnostics::Diagnostics)>;
struct Probes<'a> {
    debug: DebugProbe,
    detect: Option<(InputProbe, &'a bald_par::Par, &'a mut bool)>,
}

pub fn parse(args: &[&str], process_lifetime: bool) -> Result<Parsed> {
    parse_with(args, process_lifetime, None, true, None)
}

/// A link's parse: [`parse`], with the incremental layout as
/// `BALD_INCREMENTAL` asks where the command line gives no
/// `--[no-]incremental`; otherwise by default only when
/// `bald_env::default_incremental`, and then only if the link's objects
/// carry debug information. [`parse`] reads no input to decide.
pub fn parse_link(args: &[&str], process_lifetime: bool) -> Result<Parsed> {
    let probes = Probes { debug: sample_debug, detect: None };
    parse_with(args, process_lifetime, bald_env::incremental(), bald_env::default_incremental(), Some(probes))
}

fn sample_debug(paths: &[&std::path::Path]) -> Option<bool> {
    bald_debug_probe::sample(paths.iter().copied())
}

/// Speculatively parse a command whose inputs may establish a Wasm link.
pub fn parse_detected(
    par: &bald_par::Par,
    args: &[&str],
    process_lifetime: bool,
    probe: InputProbe,
) -> Option<Result<Parsed>> {
    let mut detected = false;
    let probes = Probes { debug: sample_debug, detect: Some((probe, par, &mut detected)) };
    let result =
        parse_with(args, process_lifetime, bald_env::incremental(), bald_env::default_incremental(), Some(probes));
    detected.then_some(result)
}

fn parse_with(
    args: &[&str],
    process_lifetime: bool,
    requested_incremental: Option<bool>,
    default_incremental: bool,
    probes: Option<Probes<'_>>,
) -> Result<Parsed> {
    let mut opts =
        Options { reproduce: bald_env::get(bald_env::Var::LldReproduce).map(PathBuf::from), ..Options::default() };
    let mut explicit_output = false;
    let mut link = output::link::LinkOptions::default();
    let mut repro = false;
    let mut rsp_quoting = None;
    let mut memory: Option<Requests> = None;
    let mut explicit_table_base = false;
    opts.lto_adapter.process_lifetime = process_lifetime;
    let original_args = args;
    let mut native_args = Vec::new();
    let mut native = bald_native_argv::Parse::default();
    if args.first() == Some(&bald_native_argv::HEADER) {
        native_args.extend_from_slice(args);
        native = bald_native_argv::Parse::prepare(&mut native_args);
    }
    let mut args = if native.active() { native_args.as_slice() } else { args }.iter().copied();
    let mut search = Vec::<PathBuf>::new();
    let mut mode = InputMode::default();
    let mut unresolved = UnresolvedRequests::default();
    let mut allow_muldefs = false;
    let mut print_gc = false;
    // BALD_INCREMENTAL, which `--[no-]incremental` overrides.
    let mut explicit_incremental = requested_incremental;
    let mut explicit_merge_data_segments = None;
    let mut explicit_export_dynamic = None;
    let mut memory_names = output::memory::Requests::default();
    let mut unknown_z = Vec::new();
    let mut inputs = Vec::<(Named, InputMode)>::new();
    let mut output = output::Requests::default();
    let mut table = output::table::Requests::default();
    let mut threading = output::ThreadRequests::default();
    let mut print_version = false;
    let (mut help, mut version) = (false, false);
    let mut workers: Option<WorkerRequests> = None;
    let mut build_id = build_id::Request::default();
    let mut color_option = None;
    let mut option_error = None;
    let mut binary_scope = bald_input_selection::wasm::BinaryProbeScope::default();
    while let Some(arg) = args.next() {
        if native.active() {
            if let Some(name) = native.unclaimed_option(arg).map_err(anyhow::Error::msg)? {
                option_error.get_or_insert_with(|| message(format!("unknown argument: {name}")));
                continue;
            }
            if let Some(path) = native.file(arg).map_err(anyhow::Error::msg)? {
                opts.direct_inputs.push((arg.as_ptr() as usize, arg.len()));
                inputs.push((Named::Path(path), mode));
                continue;
            }
        }
        if !arg.starts_with('-') {
            // wasm-ld skips an empty argument (`-Wl,` leaves one).
            if !arg.is_empty() {
                opts.direct_inputs.push((arg.as_ptr() as usize, arg.len()));
                inputs.push((Named::Path(arg.into()), mode));
            }
            continue;
        }
        let parsed = (|| -> Result<()> {
            let (key, inline) = spelling::split(arg).ok_or_else(|| message(format!("unknown argument: {arg}")))?;
            let mut value = || {
                use bald_input_selection::wasm::{OperandError, operand};
                let text = operand(arg, inline, &mut args).map_err(|error| match error {
                    OperandError::Missing => missing_message(format!("missing value for {key}")),
                    OperandError::JoinedOnly => message(format!("unknown argument: {arg}")),
                })?;
                if text.is_empty() && matches!(key, "--lto-library" | "--lto-backend") {
                    return Err(message(format!("{key}: path is empty")));
                }
                Ok(text)
            };
            match key {
                "--reproduce" => opts.reproduce = Some(value()?.into()),
                "--repro" | "-repro" => repro = true,
                "--dependency-file" | "-dependency-file" => {
                    let path = value()?;
                    opts.dependency_file = (!path.is_empty()).then(|| path.into());
                }
                "--verbose" => opts.verbose = true,
                // wasm-ld reads only the last --rsp-quoting.
                "--rsp-quoting" => rsp_quoting = Some(value()?),
                "--Map" | "-Map" => {
                    let path = value()?;
                    if !opts.print_map {
                        opts.map = (!path.is_empty()).then(|| path.into());
                    }
                }
                "--print-map" | "-M" => {
                    opts.print_map = true;
                    opts.map = None;
                }
                "--wrap" | "-wrap" => opts.wrap.insert(value()?),
                "--trace" | "-t" => opts.trace = true,
                "--time" => opts.time = true,
                "--stats" | "--perf" | "-perf" => opts.stats = true,
                "--fork" | "-fork" | "--no-fork" | "-no-fork" => {
                    opts.no_fork = matches!(key, "--no-fork" | "-no-fork");
                    opts.relink_ignored_args.push(original_args.len() - args.len() - 1);
                }
                "--incremental" => explicit_incremental = Some(true),
                "--no-incremental" => explicit_incremental = Some(false),
                "--time-trace" => opts.time_trace.set_name(inline.unwrap_or("")),
                "--trace-symbol" | "-y" => {
                    opts.trace_symbols.insert(value()?.to_owned());
                }
                "--why-extract" => {
                    let path = value()?;
                    opts.why_extract = (!path.is_empty()).then(|| path.into());
                }
                "--print-gc-sections" => print_gc = true,
                "--no-print-gc-sections" => print_gc = false,
                "--build-id" => build_id.select(inline),
                "-O" => {
                    opts.module.optimize = (bald_args_spelling::numbers::llvm_signed::<10>(value()?)
                        .context("invalid optimization level")? as u32)
                        .min(255) as u8
                }
                "-mllvm" | "--mllvm" => {
                    // LLVM's option parser runs on every link, LTO or not.
                    let option = value()?;
                    anyhow::ensure!(option.starts_with('-'), "-mllvm: Unknown command line argument '{option}'");
                    if let Some(level) =
                        option.strip_prefix("-O").filter(|level| matches!(*level, "0" | "1" | "2" | "3"))
                    {
                        opts.lto_optimization = Some(lto_level(level)?);
                    } else {
                        opts.llvm_args.push(option.to_owned());
                    }
                }
                "--page-size" => memory.get_or_insert_default().set(Operand::PageSize, value()?),
                "--initial-heap" => memory.get_or_insert_default().set(Operand::InitialHeap, value()?),
                "-r" | "--relocatable" => output.apply(output::Flag::Relocatable),
                "--shared" | "-shared" => output.apply(output::Flag::Shared),
                "--pie" | "-pie" => output.apply(output::Flag::Pie),
                "--no-pie" => output.apply(output::Flag::NoPie),
                "--Bsymbolic" | "-Bsymbolic" => opts.symbolic = true,
                "--soname" | "-soname" => opts.soname = Some(value()?.to_owned()),
                "--demangle" => opts.diagnostics.demangle = true,
                "--no-demangle" => opts.diagnostics.demangle = false,
                "--rpath" | "-rpath" => opts.runtime_paths.push(value()?.to_owned()),
                "--Bstatic" | "-Bstatic" | "--static" | "-static" | "--non_shared" | "-non_shared" | "--dn" | "-dn" => {
                    mode.search = Search::Static
                }
                "--Bdynamic" | "-Bdynamic" | "--call_shared" | "-call_shared" | "--dy" | "-dy" => {
                    mode.search = Search::Dynamic
                }
                "--experimental-pic" => {}
                "--check-features" => opts.diagnostics.check_features = true,
                "--no-check-features" => opts.diagnostics.check_features = false,
                "--features" => opts.features = Some(feature_list(value()?)),
                "--extra-features" => opts.extra_features = feature_list(value()?),
                "--merge-data-segments" => explicit_merge_data_segments = Some(true),
                "--no-merge-data-segments" => explicit_merge_data_segments = Some(false),
                "--shared-memory" => threading.shared_memory = true,
                "--cooperative-threading" => threading.cooperative = true,
                "--compress-relocations" => link.compress = true,
                "--no-growable-memory" => memory.get_or_insert_default().fix_maximum(),
                "--table-base" => {
                    explicit_table_base = true;
                    // wasm-ld reads it as a signed 64-bit number.
                    opts.module.table_base = integer::<i64>(value()?).context("invalid table base")? as u64;
                }
                "--keep-section" => {
                    opts.keep_sections.insert(value()?.to_owned());
                }
                "--emit-relocs" => opts.emit_relocs = true,
                "--noinhibit-exec" => opts.no_inhibit_exec = true,
                "--allow-multiple-definition" => opts.allow_multiple_definition = true,
                "--no-allow-multiple-definition" => opts.allow_multiple_definition = false,
                "--lto-O" => opts.lto_optimization = Some(lto_level(value()?)?),
                "--lto-adapter" => bald_lld_lto_options::set_adapter(&mut opts.lto_adapter.helper, value()?)?,
                "--cache" => bald_env::set_cache_option(&mut opts.cache, value()?).map_err(message)?,
                "--lto-CGO" => opts.lto_adapter.codegen_level = Some(codegen_level(value()?)?),
                "--lto-partitions" => workers.get_or_insert_default().partitions = Some(value()?),
                "--save-temps" => opts.lto_adapter.save_temps = true,
                "--thinlto-cache-policy" => opts.lto_adapter.cache_policy = Some(cache_policy(value()?)?.into()),
                "--thinlto-emit-index-files" => opts.lto_adapter.emit_indexes = true,
                "--thinlto-emit-imports-files" => opts.lto_adapter.emit_imports = true,
                "--thinlto-index-only" => {
                    opts.lto_adapter.index_only.request(inline.map(std::path::Path::new));
                }
                "--thinlto-prefix-replace" => {
                    let s = value()?;
                    ensure!(
                        (2..=3).contains(&s.split(';').count()),
                        "ThinLTO prefix replacement requires OLD;NEW[;NATIVE]"
                    );
                    opts.lto_adapter.prefix_replace = Some(s.into());
                }
                "--thinlto-object-suffix-replace" => {
                    let s = value()?;
                    ensure!(s.split(';').count() == 2, "ThinLTO suffix replacement requires OLD;NEW");
                    opts.lto_adapter.suffix_replace = Some(s.into());
                }
                "--lto-debug-pass-manager" => opts.lto_adapter.debug_pass_manager = true,
                "--disable-verify" => opts.llvm_args.push("-disable-llvm-verifier".into()),
                "--lto-obj-path" => opts.lto_object = Some(value()?.into()),
                "--thinlto-jobs" => workers.get_or_insert_default().jobs = Some(value()?),
                "--lto-library" => opts.lto_library = Some(value()?.into()),
                "--lto-backend" => opts.lto_backend = Some(value()?.into()),
                "--thinlto-cache-dir" => opts.lto_cache = Some(value()?.into()),
                "--stack-first" => opts.module.stack_first = true,
                "--no-stack-first" => opts.module.stack_first = false,
                "--global-base" => {
                    // As in wasm-ld, a zero base is no base: data starts at its
                    // default address.
                    // wasm-ld reads it as a signed 64-bit number.
                    let base = integer::<i64>(value()?).context("invalid global base")?;
                    opts.module.global_base = (base != 0).then_some(base as u64);
                }
                "--help" | "--help-all" | "--help-hidden" | "-h" => help = true,
                "--version" => version = true,
                // As in wasm-ld, -v prints the version and still links; only
                // a command line without input files stops there.
                "-v" => {
                    print_version = true;
                }
                "-m" => {
                    opts.memory64 = Some(match value()? {
                        "wasm32" => false,
                        "wasm64" => true,
                        _ => return Err(literal("unsupported WebAssembly emulation")),
                    })
                }
                "-mwasm32" => opts.memory64 = Some(false),
                "-mwasm64" => opts.memory64 = Some(true),
                "-o" | "--output" => {
                    explicit_output = true;
                    opts.module.output = native.output(value()?).map_err(message)?;
                }
                "--undefined" | "-u" => opts.undefined.push(value()?.to_owned()),
                "--export-dynamic" => explicit_export_dynamic = Some(true),
                "--no-export-dynamic" => explicit_export_dynamic = Some(false),
                "--fatal-warnings" => opts.diagnostics.fatal_warnings = true,
                "--no-fatal-warnings" => opts.diagnostics.fatal_warnings = false,
                "--no-shlib-sigcheck" => opts.diagnostics.check_shared_signatures = false,
                "--error-limit" => {
                    opts.diagnostics.error_limit = bald_args_spelling::numbers::llvm_signed::<10>(value()?)
                        .ok_or_else(|| literal("invalid error limit"))?
                        as usize
                }
                "--color-diagnostics" | "--no-color-diagnostics" => color_option = Some(arg),
                "--warn-unresolved-symbols" => unresolved.apply(UnresolvedFlag::Warn),
                "--error-unresolved-symbols" => unresolved.apply(UnresolvedFlag::Error),
                "--no-warnings" => opts.diagnostics.no_warnings = true,
                "--export" => opts.exports.push(value()?.to_owned()),
                "--export-if-defined" => opts.export_if_defined.push(value()?.to_owned()),
                "--import-memory" => memory_names.import(inline),
                "--export-memory" => memory_names.export(inline),
                "--import-table" => table.import = true,
                "--export-table" => table.export = true,
                "--growable-table" => table.growable = true,
                "--entry" | "-e" => link.entry = Some(value()?),
                "--threads" => workers.get_or_insert_default().threads = Some(value()?),
                "--no-threads" => workers.get_or_insert_default().threads = Some("1"),
                "--no-entry" => link.entry = Some(""),
                "--export-all" => opts.export_all = true,
                "--allow-undefined" => unresolved.apply(UnresolvedFlag::AllowUndefined),
                "--import-undefined" => unresolved.apply(UnresolvedFlag::ImportUndefined),
                "--unresolved-symbols" => unresolved.apply(UnresolvedFlag::Symbols(value()?)),
                "--allow-undefined-file" => opts.aux_files.push(value()?.into()),
                "--gc-sections" => link.gc = Some(true),
                "--no-gc-sections" => link.gc = Some(false),
                "--start-lib" => {
                    ensure!(mode.start_lib(), "nested --start-lib");
                }
                "--end-lib" => {
                    if !mode.end_lib() {
                        return Err(missing("stray --end-lib"));
                    }
                }
                "--whole-archive" => mode.whole = true,
                "--no-whole-archive" => mode.whole = false,
                "--strip-all" | "-s" => link.strip = output::link::Strip::All,
                "--strip-debug" | "-S" => link.strip.strip_debug(),
                "--initial-memory" => memory.get_or_insert_default().set(Operand::InitialMemory, value()?),
                "--max-memory" => memory.get_or_insert_default().set(Operand::MaxMemory, value()?),
                "-z" => {
                    let v = value()?;
                    if v == "muldefs" {
                        allow_muldefs = true;
                        return Ok(());
                    }
                    if v == "stack-size" {
                        return Err(literal("invalid stack-size:"));
                    }
                    if let Some(size) = v.strip_prefix("stack-size=") {
                        opts.module.stack_size = auto_radix(size).context("invalid stack size")?;
                    } else {
                        unknown_z.push(v.to_owned());
                    }
                }
                "-L" => search.push(value()?.into()),
                "-l" => {
                    let n = value()?;
                    inputs.push((Named::Library(n.to_owned()), mode));
                }
                "--" => {
                    if native.active() {
                        // Advance both views together, including on a decoding error.
                        let tail = bald_native_argv::positions(original_args).rev().take(args.len()).rev();
                        let positions = args.by_ref().zip(tail).map(|(_, position)| position);
                        for path in native.positional_paths(positions) {
                            inputs.push((Named::Path(path.map_err(message)?), mode));
                        }
                    } else {
                        inputs.extend(args.by_ref().map(|a| (Named::Path(a.into()), mode)));
                    }
                    return Ok(());
                }
                _ if arg.starts_with("--lto-CGO") => opts.lto_adapter.codegen_level = Some(codegen_level(&arg[9..])?),
                _ if arg.starts_with("--lto-O") => opts.lto_optimization = Some(lto_level(&arg[7..])?),
                _ if arg.starts_with("-y") => {
                    opts.trace_symbols.insert(arg[2..].to_owned());
                }
                _ if arg.starts_with("-u") => opts.undefined.push(arg[2..].to_owned()),
                _ if arg.starts_with("-L") => search.push(arg[2..].into()),
                _ if arg.starts_with("-l") => {
                    inputs.push((Named::Library(arg[2..].to_owned()), mode));
                }
                _ => return Err(message(format!("unsupported WebAssembly option: {arg}"))),
            }
            Ok(())
        })();
        if let Err(error) = parsed {
            option_error.get_or_insert(error);
            if probes.as_ref().is_some_and(|p| p.detect.is_some()) {
                binary_scope.rejected_option(arg, &mut args, &mut inputs);
            }
        }
    }
    if let Some(mode) = rsp_quoting.filter(|mode| !matches!(*mode, "posix" | "windows")) {
        option_error.get_or_insert_with(|| message(format!("invalid response file quoting: {mode}")));
    }
    let debug_info = probes.as_ref().map(|p| p.debug);
    if let Some(Probes { detect: Some((probe, par, detected)), .. }) = probes {
        binary_scope.finish(&mut inputs);
        let mut paths = inputs
            .iter()
            .filter_map(|(input, _)| match input {
                Named::Path(path) => Some(path.as_path()),
                Named::Library(_) => None,
            })
            .peekable();
        *detected = if paths.peek().is_some() {
            probe(par, &mut paths)
        } else {
            let mut misses = Vec::new();
            let libraries: Vec<_> = inputs
                .iter()
                .filter_map(|(input, mode)| {
                    let Named::Library(name) = input else { return None };
                    library(name, &search, mode.search.static_only(output.prefer_shared_libraries()), &mut misses).ok()
                })
                .collect();
            probe(par, &mut libraries.iter().map(PathBuf::as_path))
        };
        if !*detected {
            return Ok(None);
        }
    }
    if help || version {
        bald_env::check()?;
        if help {
            write_stdout(HELP)?;
        } else {
            write_stdout(&bald_args_gnu_defaults::lld_version::<false>())?;
        }
    } else if print_version {
        let version = bald_args_gnu_defaults::lld_version::<false>();
        if bald_wasm_options::names_stdout(&opts.module.output) {
            let _ = write!(std::io::stderr(), "{version}");
        } else {
            write_stdout(&version)?;
        }
    }
    let color = match color_option.and_then(bald_args_diagnostics::color_value) {
        Some(value) => {
            ColorMode::parse(value).ok_or_else(|| message(format!("unknown option: --color-diagnostics={value}")))?
        }
        None => ColorMode::Auto,
    };
    if let Some(error) = option_error {
        return Err(error);
    }
    if help {
        return Ok(None);
    }
    let interfaces = output.interfaces(memory_names, table, threading);
    let limits = memory.as_ref().map(Requests::resolve).transpose();
    let (partitions, threads) = match &workers {
        Some(requests) => (requests.partition_count(), requests.linker_workers::<{ bald_env::MAX_THREADS }>()),
        None => (Ok(Default::default()), Ok(None)),
    };
    let build_id_error = build_id.apply_to(&mut opts.build_id).err();
    let (partitions, interfaces) = match (partitions, unresolved.resolve(), limits, threads, interfaces) {
        (Ok(p), Ok(policy), Ok(limits), Ok(threads), Ok(interfaces)) if build_id_error.is_none() => {
            opts.unresolved = policy;
            if let Some(limits) = limits {
                opts.memory = limits;
            }
            opts.threads = threads;
            (p, interfaces)
        }
        (p, u, m, t, i) => {
            return Err(configuration_error(
                p.err(),
                u.err(),
                m.err(),
                t.err(),
                build_id_error,
                i.err(),
                opts.diagnostics.error_limit,
            ));
        }
    };
    if version {
        return Ok(None);
    }
    if print_version && inputs.iter().all(|(input, _)| matches!(input, Named::Library(_))) {
        return Ok(None);
    }
    if debug_info.is_some() {
        bald_env::check_incremental(explicit_incremental.is_some())?;
    }
    let release = link.strip != output::link::Strip::None
        || opts.module.optimize >= 2
        || opts.lto_optimization.is_some_and(|level| level > 0);
    opts.incremental_requested = explicit_incremental == Some(true);
    opts.incremental = explicit_incremental.unwrap_or_else(|| {
        default_incremental
            && !release
            && debug_info.is_none_or(|probe| {
                let paths: Vec<_> = (inputs.iter())
                    .filter_map(|(input, _)| match input {
                        Named::Path(path) => Some(path.as_path()),
                        Named::Library(_) => None,
                    })
                    .collect();
                probe(&paths) != Some(false)
            })
    });
    ensure!(
        !(opts.lto_adapter.emit_indexes
            && !opts.lto_adapter.index_only.enabled()
            && (opts.lto_adapter.prefix_replace.is_some() || opts.lto_adapter.suffix_replace.is_some())),
        "ThinLTO path replacement requires --thinlto-index-only"
    );
    ensure!(
        !(opts
            .lto_adapter
            .prefix_replace
            .as_deref()
            .is_some_and(|prefix| bald_lto_control::native::needs_module_list(prefix.as_bytes()))
            && opts.lto_adapter.index_only.list().is_none()),
        "ThinLTO native prefix requires --thinlto-index-only=FILE"
    );
    opts.allow_multiple_definition |= allow_muldefs;
    // Once a library is missing, every input that cannot be opened is reported
    // with it, in command-line order; otherwise opening the inputs tells.
    let mut missing = Vec::new();
    let unopened = |path: &PathBuf| Some(format!("cannot open {}: {}", path.display(), path.metadata().err()?));
    for (index, (input, mode)) in inputs.into_iter().enumerate() {
        let static_only = mode.search.static_only(output.prefer_shared_libraries());
        let path = match input {
            Named::Path(path) => {
                if !missing.is_empty() {
                    missing.extend(unopened(&path));
                }
                path
            }
            Named::Library(name) => match library(&name, &search, static_only, &mut opts.library_misses) {
                Ok(path) => path,
                Err(error) => {
                    if missing.is_empty() {
                        missing.extend(opts.inputs.iter().filter_map(|(path, _)| unopened(path)));
                    }
                    missing.push(error.to_string());
                    // This link fails, and so records nothing that it looked for.
                    opts.library_misses.clear();
                    let limit = opts.diagnostics.error_limit;
                    if limit != 0 && missing.len() > limit {
                        break;
                    }
                    continue;
                }
            },
        };
        if mode.lazy() {
            opts.lazy_inputs.insert(index);
        }
        if static_only {
            opts.static_inputs.insert(index);
        }
        opts.inputs.push((path, mode.whole));
    }
    if !missing.is_empty() {
        let errors = output::limit_errors(missing.into_iter(), opts.diagnostics.error_limit);
        return Err(message(errors.collect::<Vec<_>>().join("\n")));
    }
    ensure!(!opts.inputs.is_empty(), "no WebAssembly input files");
    link.force_undefined = !opts.undefined.is_empty();
    link.shared_memory = interfaces.threading == output::Threading::SharedMemory;
    link.global_base = opts.module.global_base.is_some_and(|base| base != 0);
    link.table_base = explicit_table_base && opts.module.table_base != 0;
    link.missing_output =
        (!explicit_output || opts.module.output.as_os_str().is_empty()) && !opts.lto_adapter.index_only.enabled();
    let backend = workers.map(|requests| requests.backend(partitions)).transpose();
    let validated = match (link.validate(output, interfaces.table), backend) {
        (Ok(validated), Ok(backend)) => {
            if let Some(backend) = backend {
                opts.lto_adapter.partitions = backend.partitions.map(|n| n.get() as usize);
                opts.lto_threads = backend.jobs;
            }
            validated
        }
        (link, backend) => return Err(link_error(link.err(), backend.err(), opts.diagnostics.error_limit)),
    };
    opts.module.entry = validated.entry;
    opts.sections = validated.sections;
    opts.module.kind = validated.kind;
    opts.table = validated.table;
    for path in &opts.aux_files {
        let text = std::fs::read_to_string(path)
            .map_err(|error| io_context_message(error, format!("reading {}", path.display())))?;
        opts.aux_hash = text
            .bytes()
            .fold(opts.aux_hash.rotate_left(5) ^ 0xff, |h, b| (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01B3));
        opts.allowed_undefined.extend(
            text.lines().map(trim_allowlist).filter(|s| !s.is_empty() && !s.starts_with('#')).map(str::to_owned),
        );
    }
    opts.module.gc = bald_wasm_options::gc::GarbageCollection::new(validated.gc, print_gc);
    opts.module.merge_data_segments = explicit_merge_data_segments.unwrap_or(!opts.relocatable());
    // As in wasm-ld, -r --shared output exports nothing by default.
    opts.export_dynamic = explicit_export_dynamic.unwrap_or(opts.shared() && !opts.relocatable());
    opts.memory_interface = interfaces.memory.into_owned();
    opts.threading = interfaces.threading;
    if opts.pic() {
        // As in wasm-ld, the loader owns the table, while memory limits and
        // the initial heap still apply to the memory the module asks for.
        opts.module.table_base = 0;
        opts.module.global_base = Some(0);
        // The dynamic loader owns stack allocation for both PIE and shared output.
        opts.module.stack_size = 0;
        opts.module.stack_first = false;
    } else {
        opts.module.table_base = opts.module.table_base.max(1);
    }
    if repro && opts.reproduce.is_none() {
        let mut path = opts.module.output.clone().into_os_string();
        path.push(".repro.tar");
        opts.reproduce = Some(path.into());
    }
    let diagnostics = bald_args_diagnostics::Diagnostics::default();
    diagnostics.set_color(color);
    diagnostics.set_error_limit(opts.diagnostics.error_limit);
    if opts.diagnostics.fatal_warnings {
        diagnostics.report_warnings_as_errors();
    }
    if opts.diagnostics.no_warnings {
        diagnostics.silence();
    }
    for value in unknown_z {
        diagnostics.warn(format_args!("unknown -z value: {value}"));
    }
    if opts.symbolic && !opts.shared() {
        diagnostics.warn(format_args!("-Bsymbolic is only meaningful when combined with -shared"));
    }
    if opts.reproduce.is_some() {
        opts.command_line = original_args.iter().map(|s| (*s).to_owned()).collect();
    }
    native.finish().map_err(anyhow::Error::msg)?;
    Ok(Some((opts, diagnostics)))
}

#[cfg(test)]
mod tests;
