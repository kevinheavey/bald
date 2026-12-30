use anyhow::{Context as _, Result as AnyResult};
use bald_args_diagnostics::Diagnostics;
use bald_args_types::Args;
use bald_error_core::ErrorKind;
use bald_input_format::InputFormat;
use bald_output_io::OutputTransaction;

/// GNU ld's ELF emulations reject PE-only options.
pub fn check_elf_options(pe: &bald_args_pe::PeArgs, elf: &bald_args_elf::ElfArgs) -> bald_error_core::Result<()> {
    if let Some(flag) = &pe.gnu_pe_option {
        return Err(bald_error::message(
            ErrorKind::InvalidInvocation,
            format!("unknown flag: {flag} (a PE/COFF option)"),
        ));
    }
    if pe.pdb.is_some()
        || (pe.out_implib.is_some() && !elf.linking.cmse_implib && elf.linking.ld_lld)
        || pe.output_def.is_some()
        || pe.export_all_symbols
        || !pe.exports.is_empty()
        || !pe.definitions.is_empty()
    {
        return Err(bald_error::message(
            ErrorKind::UnsupportedFeature,
            "--pdb/--out-implib/--output-def/--export-all-symbols/--export and /DEF require a PE/COFF link",
        ));
    }
    Ok(())
}

/// Whether the link reports what reading its inputs finds, which a null
/// link or patch does not read: such a link never stores a null key.
/// `--dependency-file` is served from the cached input list instead.
pub fn reports_reading_inputs(args: &Args<'_>) -> bool {
    let diagnostics = &args.elf.diagnostics;
    args.common.reproduce.is_some()
        || args.common.trace != 0
        || args.elf.linking.verbose
        || args.elf.linking.gc_report.enabled()
        || args.elf.layout.print_icf_sections
        || args.elf.optimization.print_memory_usage
        || diagnostics.why_extract.is_some()
        || diagnostics.print_archive_stats.is_some()
        || diagnostics.print_symbol_counts.is_some()
        || diagnostics.print_symbol_order.is_some()
        || !diagnostics.trace_symbols.is_empty()
        || !diagnostics.why_live.is_empty()
        || diagnostics.cref
        || diagnostics.print_dependencies
        || args.pe.print_search_paths
        // Split DWARF units are backend outputs, not part of the image cache.
        || args.pe.lto_tuning.dwo_dir.is_some()
        || args.pe.lto_tuning.save_temps.is_some()
        // Nor is what LLVM reports of the modules it compiles.
        || args.common.llvm_options.iter().any(|option| bald_lto_cache_dir::reports_modules(option))
}

/// The automatic driver takes Mach-O options before it knows the format. The
/// Mach-O driver prints their warnings itself; print them for other formats.
pub fn warn_macho_options(diagnostics: &Diagnostics, args: &Args<'_>, input_format: InputFormat) {
    if input_format != InputFormat::Macho {
        for warning in &args.macho.warnings {
            diagnostics.warn(format_args!("{warning}"));
        }
    }
}

/// Check switches that only make sense for the detected input format.
pub fn validate_format_options(args: &Args<'_>, input_format: InputFormat) -> bald_error_core::Result<()> {
    if input_format != InputFormat::Macho
        && let Some(option) = args.macho.output_option.or(args.macho.arch.is_some().then_some("-arch"))
    {
        return Err(bald_error::message(ErrorKind::InvalidInvocation, format!("{option} requires Mach-O inputs")));
    }
    if input_format != InputFormat::Coff
        && let Some(option) = args.common.pe_dll_option
    {
        return Err(bald_error::message(ErrorKind::InvalidInvocation, format!("{option} requires PE/COFF inputs")));
    }
    if input_format != InputFormat::Elf {
        if let Some(option) = args.elf.layout.content.explicit_elf_option {
            return Err(bald_error::message(
                ErrorKind::InvalidInvocation,
                format!("{} requires ELF inputs", option.spelling()),
            ));
        }
        let options = &args.elf.optimization;
        if options.emulation.is_some() || options.oformat_explicit || options.oformat.is_some() {
            let option = if options.emulation.is_some() {
                "an ELF -m emulation"
            } else if options.oformat_explicit {
                "--oformat"
            } else {
                "OUTPUT_FORMAT"
            };
            let format = match input_format {
                InputFormat::Elf => "ELF",
                InputFormat::Macho => "Mach-O",
                InputFormat::Coff => "PE/COFF",
                InputFormat::Wasm => "WebAssembly",
            };
            return Err(bald_error::message(
                ErrorKind::UnsupportedFeature,
                format!("{option} requires ELF inputs; this link is {format}"),
            ));
        }
    }
    if !args.elf.script.script_targets.is_empty() && !matches!(input_format, InputFormat::Elf | InputFormat::Coff) {
        return Err(bald_error::message(
            ErrorKind::UnsupportedFeature,
            format!(
                "OUTPUT_FORMAT/OUTPUT_ARCH in a linker script constrains an ELF target; this link is {input_format:?}"
            ),
        ));
    }
    let script = &args.elf.script;
    if script.script_sections.is_some()
        && !script.defsyms_only
        && !matches!(input_format, InputFormat::Elf | InputFormat::Coff)
    {
        return Err(bald_error::message(
            ErrorKind::UnsupportedFeature,
            "a linker script's SECTIONS command is an ELF feature; this link is not ELF",
        ));
    }
    if let Some(be8) = args.elf.optimization.arm_be8
        && input_format != InputFormat::Elf
    {
        return Err(bald_error::message(
            ErrorKind::InvalidInvocation,
            format!(
                "--be{} applies to big-endian ARM ELF only; this link is {input_format:?}",
                if be8 { 8 } else { 32 }
            ),
        ));
    }
    Ok(())
}

pub fn print_version_banner(banner: Option<String>) {
    if let Some(text) = banner {
        let _ = std::io::Write::write_all(&mut std::io::stdout(), text.as_bytes());
    }
}

pub fn check_stdout(args: &Args<'_>) -> bald_error_core::Result<()> {
    if bald_special_output::names_stdout(&args.common.output) {
        check_text_reports(args)?;
    }
    Ok(())
}

/// Check the output stream before any of the link's reports write to it.
#[cold]
fn check_text_reports(args: &Args<'_>) -> bald_error_core::Result<()> {
    let common = &args.common;
    let diagnostics = &args.elf.diagnostics;
    let linking = &args.elf.linking;
    let paths = [
        common.map_file.as_deref(),
        common.dependency_file.as_deref(),
        common.time_trace.as_deref(),
        diagnostics.why_extract.as_deref(),
        diagnostics.print_archive_stats.as_deref(),
        diagnostics.print_symbol_counts.as_deref(),
        diagnostics.print_symbol_order.as_deref(),
        linking.gc_report.path(),
        args.pe.map.as_deref(),
        args.pe.lld_map.as_deref(),
        args.pe.output_def.as_deref(),
        args.pe.manifest_file.as_deref(),
        args.pe.full_path_rsp.as_deref(),
        args.pe.print_symbol_order.as_deref(),
    ];
    if common.version_banner.is_some()
        || common.trace != 0
        || diagnostics.print_map
        || diagnostics.cref && common.map_file.is_none()
        || diagnostics.print_dependencies
        || !diagnostics.why_live.is_empty()
        || !diagnostics.trace_symbols.is_empty()
        || args.elf.optimization.print_memory_usage
        || args.elf.layout.print_icf_sections
        || linking.ld_lld && linking.gc_report.uses_default_stream()
        || args.macho.why_load
        || args.macho.print_dylib_search
        || args.pe.print_search_paths
        || paths.into_iter().flatten().any(bald_special_output::names_stdout)
    {
        return Err(bald_error::message(
            ErrorKind::InvalidInvocation,
            "cannot write both the linked image and text reports to standard output",
        ));
    }
    Ok(())
}

#[derive(Clone, Copy)]
pub struct CommandLine<'a, 'link> {
    pub program: Option<&'a std::ffi::OsStr>,
    pub frontend: Option<InputFormat>,
    pub argv: &'a [&'a str],
    /// Read pipe contents and selected library spellings only for a reproduction.
    pub inputs: Option<&'a bald_input_load::InputContext<'link>>,
}

/// The failed image has already been rolled back. Only errors reached
/// after input selection can give the build system a usable make rule.
#[cold]
#[expect(clippy::too_many_arguments, reason = "the side reports and their failed link")]
pub fn write_failure_reports(
    par: &bald_par::Par,
    diagnostics: &Diagnostics,
    transaction: &OutputTransaction,
    args: &Args<'_>,
    command: CommandLine<'_, '_>,
    dependencies: &[std::path::PathBuf],
    phases: &[bald_timing::PhaseSample],
    elf: bool,
    named_output: &std::path::Path,
    error: &bald_error_core::Error,
) -> AnyResult<()> {
    write_side_reports(par, diagnostics, transaction, args, command, dependencies, phases, elf)?;
    if elf
        && let Some(path) = &args.common.dependency_file
        && (diagnostics.error_dependencies() || bald_error::refused_settled_layout(error))
        && matches!(
            error.kind(),
            ErrorKind::InvalidInput | ErrorKind::InvalidInvocation | ErrorKind::SymbolResolution | ErrorKind::FatalWarnings
        )
        // Both references check the output path before reporting a missing
        // symbol. Do not disturb a prior rule if it could not be opened.
        && !named_output.is_dir()
        && named_output.parent().is_none_or(|dir| dir.as_os_str().is_empty() || dir.is_dir())
        && !bald_special_output::same_destination(path, named_output)
    {
        write_dependency_file(par, path, named_output, dependencies, &args.common.aux_files, transaction)?;
    }
    // Xcode reruns a failed link when a file this ledger lists as read or
    // missed changes, so ld64.lld writes it whatever the inputs did wrong.
    if !elf
        && matches!(
            error.kind(),
            ErrorKind::InvalidInput | ErrorKind::SymbolResolution | ErrorKind::FatalWarnings | ErrorKind::Environment
        )
    {
        bald_macho_dependency_info::write(par, diagnostics, &args.macho, dependencies, named_output, transaction)?;
    }
    Ok(())
}

#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn write_side_reports(
    par: &bald_par::Par,
    diagnostics: &Diagnostics,
    output_transaction: &OutputTransaction,
    args: &Args<'_>,
    command: CommandLine<'_, '_>,
    dependencies: &[std::path::PathBuf],
    phases: &[bald_timing::PhaseSample],
    elf: bool,
) -> AnyResult<()> {
    if let Some(path) = &args.common.time_trace {
        bald_timing::write_time_trace(par, path, args.common.time_trace_granularity, phases, output_transaction)?;
    }
    if let Some(path) = &args.common.reproduce {
        write_reproduction(par, diagnostics, output_transaction, args, command, dependencies, elf, path)?;
    }
    Ok(())
}

// Keep reproduction-only collections and remap machinery out of the ordinary
// report path's frame and instruction working set.
#[cold]
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
fn write_reproduction(
    par: &bald_par::Par,
    diagnostics: &Diagnostics,
    output_transaction: &OutputTransaction,
    args: &Args<'_>,
    command: CommandLine<'_, '_>,
    dependencies: &[std::path::PathBuf],
    elf: bool,
    path: &std::path::Path,
) -> AnyResult<()> {
    use bald_args_common::InputKind;
    let remap = args.elf.optimization.input_remap();
    let mapped =
        |path: &std::path::Path, at| remap.as_ref().and_then(|f| f(path, at)).unwrap_or_else(|| path.to_owned());
    let inputs = &args.common.inputs;
    let mut binary_inputs: Vec<_> = inputs
        .iter()
        .enumerate()
        .filter(|(_, input)| elf && input.binary)
        .filter_map(|(position, input)| {
            let path = match &input.kind {
                InputKind::File(name) => std::path::Path::new(name.as_ref()),
                InputKind::ScriptFile(file) => &file.path,
                InputKind::NativeFile(_) | InputKind::Lib(_) | InputKind::Framework(_) => return None,
            };
            Some((path.to_str()?, mapped(path, position)))
        })
        .collect();
    let syntax =
        bald_reproduce::ResponseSyntax::Linker { driver: args.driver.grammar(), coff_output: args.pe.lld_link };
    let found = command
        .inputs
        .and_then(|c| c.raw_libraries.as_deref())
        .map(|found| found.with(|paths| paths.clone()))
        .unwrap_or_default();
    let mut replay_args = if !elf || found.is_empty() {
        command.argv.iter().map(|arg| (*arg).to_owned()).collect()
    } else {
        let mut libraries = inputs
            .iter()
            .enumerate()
            .filter_map(|(i, input)| {
                let InputKind::Lib(name) = &input.kind else { return None };
                Some((i, name.as_str()))
            })
            .peekable();
        syntax.pin_inputs(command.argv, args.elf.linking.ld_lld, |name| {
            let (index, _) = libraries.next_if(|(_, expected)| name == *expected)?;
            let path = found.get(&index)?;
            let spelling = path.to_str()?;
            // Leave a search intact if its result could become an option or a response file.
            if spelling.starts_with(['-', '@']) {
                return None;
            }
            // GNU remaps the library request, LLD remaps the selected file.
            let source = if args.elf.linking.ld_lld { mapped(path, index) } else { path.clone() };
            binary_inputs.push((spelling, source));
            Some(spelling.to_owned())
        })
    };
    if args.pe.lld_link {
        let mut directories = args.common.lib_dirs.clone();
        if !args.pe.lld_mingw
            && !args.pe.ignore_env
            && let Some(lib) = bald_env::get(bald_env::Var::Lib)
        {
            directories.extend(bald_input_file_name::split_windows_list(&lib));
        }
        replay_args.extend(directories.iter().map(|path| format!("/libpath:{}", bald_input_file_name::of_path(path))));
    }
    let argv: Vec<&str> = replay_args.iter().map(String::as_str).collect();
    let response = bald_reproduce::replay_response(
        &argv,
        (!args.pe.lld_link).then_some(args.elf.linking.incremental),
        args.pe.lld_link && !args.pe.lld_mingw,
    );
    {
        bald_reproduce::write(
            par,
            path,
            &args.common.output,
            &args.common.aux_files,
            dependencies.iter().cloned(),
            &argv,
            bald_args_spelling::program::cli_version(env!("CARGO_PKG_VERSION")),
            &replay_command(command.program, command.frontend, response),
            output_transaction,
            args.common.chroot.as_deref(),
            elf,
            syntax,
            &binary_inputs,
            &command.inputs.map(|c| c.piped.all()).unwrap_or_default(),
            |file, error| {
                diagnostics.warn(format_args!("--reproduce: cannot read {}: {error}", file.display()));
            },
        )
    }?;
    Ok(())
}

fn replay_command(program: Option<&std::ffi::OsStr>, frontend: Option<InputFormat>, response: &str) -> String {
    use bald_args_spelling::program::{flavor, name, target};
    let executable = match frontend {
        Some(InputFormat::Elf) => "bald-elf",
        Some(InputFormat::Macho) => "bald-macho",
        Some(InputFormat::Coff) => "bald-pe",
        Some(InputFormat::Wasm) => "bald-wasm",
        None => "bald",
    };
    let shell_word = |word: &str| {
        !word.is_empty() && word.bytes().all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'-' | b'_' | b'.'))
    };
    // A configured cross linker can derive its default target from tooldir/bin.
    if let Some(alias @ ("ld" | "ld.bfd" | "ld.lld" | "ld.gold" | "ld.mold")) = name(program)
        && let Some(directory) = target(program).filter(|dir| dir.contains('-') && shell_word(dir))
    {
        return format!("./{directory}/bin/{alias} {response}\n\nUse {executable} at {directory}/bin/{alias}.\n");
    }
    match name(program) {
        Some(flavor @ ("ld.bfd" | "ld.lld" | "ld64.lld" | "lld-link")) => {
            format!("{executable} --flavor {flavor} {response}\n")
        }
        Some("link") => format!("{executable} --flavor lld-link {response}\n"),
        Some("ld64") => format!("{executable} --flavor ld64.lld {response}\n"),
        Some(frontend @ ("bald-elf" | "bald-macho" | "bald-pe")) => format!("{frontend} {response}\n"),
        Some(alias)
            if shell_word(alias)
                && (flavor(program).is_some() || matches!(alias, "ld" | "ld.gold") || target(program).is_some()) =>
        {
            format!("{alias} {response}\n\nUse {executable} under the name {alias}.\n")
        }
        _ => format!("{executable} {response}\n"),
    }
}

/// Write the `--dependency-file` make rule: the output depends on every
/// input, and every input depends on nothing — the empty rules are what
/// keep `make` from failing when a header, object or library is deleted.
/// `output` is the path the command line named, which the build's own rule
/// names. The inputs include the files the argument parser read itself
/// (`aux_files`: linker scripts, version scripts, symbol lists), as GNU ld
/// and lld list them: an edit to one must relink too.
pub fn write_dependency_file(
    par: &bald_par::Par,
    path: &std::path::Path,
    output: &std::path::Path,
    dependencies: &[std::path::PathBuf],
    aux_files: &[std::path::PathBuf],
    output_transaction: &bald_output_io::OutputTransaction,
) -> AnyResult<()> {
    write_dependency_file_for_link(par, path, output, dependencies, aux_files, output_transaction, false)
}

/// A completed ELF link rejected for warnings can still supply its inputs.
/// Only that failure should keep the rule past rollback. Any failure to
/// write or validate the rule must leave the previous report intact.
pub fn write_dependency_file_for_link(
    par: &bald_par::Par,
    path: &std::path::Path,
    output: &std::path::Path,
    dependencies: &[std::path::PathBuf],
    aux_files: &[std::path::PathBuf],
    output_transaction: &OutputTransaction,
    keep_for_warning: bool,
) -> AnyResult<()> {
    if keep_for_warning && bald_special_output::same_destination(path, output) {
        return Ok(());
    }
    // Make reads bytes: name the native file, as GNU ld and lld do, rather
    // than a lossy spelling that distinct inputs may share.
    let escape = |text: &mut Vec<u8>, p: &std::path::Path, place| {
        let path = native_bytes(p);
        let target = matches!(place, MakeToken::Target);
        let escaped = (!matches!(place, MakeToken::FinalPrerequisite) && path.ends_with(b"\\"))
            || path.iter().any(|&byte| matches!(byte, b'$' | b' ' | b'\t' | b'#' | b':') || (target && byte == b'%'));
        if escaped {
            make_escape_into(text, &path, place);
        } else {
            text.extend_from_slice(&path);
        }
    };
    let mut seen = rustc_hash::FxHashSet::default();
    let all: Vec<&std::path::PathBuf> =
        (dependencies.iter().chain(aux_files)).filter(|dep| seen.insert(*dep)).collect();
    let mut text = Vec::with_capacity(64 * (all.len() + 1));
    escape(&mut text, output, MakeToken::Target);
    text.push(b':');
    for (index, dep) in all.iter().enumerate() {
        let place = if index + 1 == all.len() { MakeToken::FinalPrerequisite } else { MakeToken::Prerequisite };
        text.extend_from_slice(b" \\\n  ");
        escape(&mut text, dep, place);
    }
    // Use the same whitespace delimiter after the last prerequisite as
    // between prerequisites, including names ending in backslashes.
    text.extend_from_slice(b" \n");
    for dep in &all {
        text.push(b'\n');
        escape(&mut text, dep, MakeToken::Target);
        text.extend_from_slice(b":\n");
    }
    if keep_for_warning {
        use std::io::Write as _;
        bald_output_io::write_failure_report(par, path, output_transaction, |file| Ok(file.write_all(&text)?))
    } else {
        bald_output_io::write_artifact(par, path, &text, output_transaction)
    }
    .with_context(|| format!("writing --dependency-file {}", path.display()))
}

/// Escape a path for a make rule the way GNU make reads one back (and lld
/// writes one): a `$` doubled, and a space, `#` or `:` escaped with a backslash,
/// doubling the backslashes right before it. Any other backslash is literal
/// to make — doubling it would name a different file.
pub fn make_escape(path: &str) -> String {
    let mut out = Vec::with_capacity(path.len() + 8);
    make_escape_into(&mut out, path.as_bytes(), MakeToken::FinalPrerequisite);
    String::from_utf8(out).expect("escaping inserts only ASCII")
}

/// Unix paths are bytes. Elsewhere a path that is not Unicode has no byte
/// spelling make could reopen; keep the readable replacement there.
fn native_bytes(path: &std::path::Path) -> std::borrow::Cow<'_, [u8]> {
    #[cfg(unix)]
    return std::os::unix::ffi::OsStrExt::as_bytes(path.as_os_str()).into();
    #[cfg(not(unix))]
    match path.to_string_lossy() {
        std::borrow::Cow::Borrowed(text) => text.as_bytes().into(),
        std::borrow::Cow::Owned(text) => text.into_bytes().into(),
    }
}

#[derive(Clone, Copy)]
enum MakeToken {
    Target,
    Prerequisite,
    FinalPrerequisite,
}

// Every special character is ASCII, so multibyte UTF-8 and native bytes
// pass through unchanged.
fn make_escape_into(out: &mut Vec<u8>, path: &[u8], place: MakeToken) {
    let target = matches!(place, MakeToken::Target);
    let mut backslashes = 0;
    for &c in path {
        match c {
            b'$' => out.push(b'$'),
            b'\t' if target => {
                // Make splits raw target tabs before removing backslashes.
                // Expand the tab after that scan, then let target unquoting
                // consume its escape just as it does for an ordinary space.
                out.extend(std::iter::repeat_n(b'\\', backslashes + 1));
                out.extend_from_slice(b"$(subst t,\t,t)");
                backslashes = 0;
                continue;
            }
            b' ' | b'\t' | b'#' | b':' => out.extend(std::iter::repeat_n(b'\\', backslashes + 1)),
            b'%' if target => out.extend(std::iter::repeat_n(b'\\', backslashes + 1)),
            _ => {}
        }
        backslashes = if c == b'\\' { backslashes + 1 } else { 0 };
        out.push(c);
    }
    // Make unquotes before ':' and between prerequisites, but preserves a
    // final run after trimming the rule's trailing whitespace.
    if !matches!(place, MakeToken::FinalPrerequisite) {
        out.extend(std::iter::repeat_n(b'\\', backslashes));
    }
}
pub mod protection;
pub mod unparsed;

/// A bound ELF LLD driver and the automatic ELF fallback can report every input
/// error in link order. Other drivers keep the first failure from format detection.
#[cold]
pub fn unreadable_input(
    args: &Args<'_>,
    target: Option<InputFormat>,
    error: bald_input_format::UnreadableInput<'_>,
) -> bald_error_core::Result<InputFormat> {
    check_elf_options(&args.pe, &args.elf)?;
    if args.elf.linking.ld_lld && matches!(target, None | Some(InputFormat::Elf)) {
        return Ok(InputFormat::Elf);
    }
    let (path, source) = error.into_parts();
    let cause =
        anyhow::Error::new(source).context(format!("cannot read input {} while detecting its format", path.display()));
    Err(bald_error::categorize(ErrorKind::Environment, cause))
}
