#![forbid(clippy::pub_use)]
pub mod information;
#[cfg(test)]
mod ownership;
use anyhow::{Result, bail};
use bald_args_common::InputKind;
use bald_args_diagnostics::{ColorMode, Diagnostics};
use bald_args_parse_macho::dylib_versions::Target;
use bald_args_pe_gnu::ScriptSearch;
use bald_args_pe_options::slash;
use bald_args_spelling::{canonical_option, scan::joined_emulation};
use bald_args_state::{ParseAction, ParseState, PrintRequest};
use bald_driver_options::Driver;
use information::Reply;
use std::borrow::Cow;
use std::ops::ControlFlow;
use std::path::PathBuf;
pub type OptionsOutcome<'arg> = ControlFlow<information::Reply, ParseState<'arg>>;

pub fn parse_options<'arg>(
    diagnostics: &Diagnostics,
    (chroot, mut pe_flags, selected): (Option<PathBuf>, slash::Flags, bald_args_pe_gnu::ParserDriver),
    native_argv: bald_native_argv::Parse,
    script_remap: Option<bald_args_elf::InputRemap>,
    requested_incremental: Option<bool>,
    rejected: Option<&mut Option<bald_args_native::rejected::RejectedElfInputs<'arg>>>,
    (words, target, program): (&[&'arg str], Target<'_>, Option<&std::ffi::OsStr>),
) -> Result<OptionsOutcome<'arg>> {
    let driver = selected.grammar();
    let last_wins = last_wins_grammar(selected);
    let syntax = selected.elf_lld_syntax();
    let pe_gnu = selected.is_pe();
    let lld = selected.lld_semantics();
    let mut state = ParseState::default();
    // BALD_INCREMENTAL precedes command-line switches, including /INCREMENTAL[:NO].
    if let Some(on) = requested_incremental {
        state.elf_link.set_incremental(on);
    }
    state.common.args.chroot = chroot;
    state.script.file_remap = script_remap;
    state.input.native_argv = native_argv;
    let directories = || selected.script_directories(words);
    let search = selected.script_search();
    let script_dirs = std::cell::OnceCell::new();
    state.set_lld(lld, if search == ScriptSearch::BeforeParsing { directories() } else { Vec::new() });
    let mut rest = words.iter().copied();
    let argv = &mut bald_args_spelling::JoinedValues::new(&mut rest, syntax);
    diagnostics.set_lld(lld);
    state.common.llvm_grammar = driver.llvm();
    // The native driver follows LLD, which reads LLD_REPRODUCE.
    if driver.llvm() || driver == Driver::Native {
        state.common.args.reproduce = bald_env::get(bald_env::Var::LldReproduce).map(PathBuf::from);
    }
    state.common.cross_driver_options = driver == Driver::Native;
    state.common.gold_or_mold =
        !pe_gnu && matches!(driver, Driver::Ld | Driver::Native) && bald_args_native::gold_or_mold(program);
    state.common.gold =
        state.common.gold_or_mold && bald_args_spelling::program::name(program).is_some_and(|s| s.ends_with(".gold"));
    state.macho.ld64_syntax = driver == Driver::Macho;
    state.pe.lld_link = driver == Driver::Coff;
    state.pe.lld_mingw = driver == Driver::Mingw;
    let mut dylib_versions = Default::default();
    let mut empty_input = false;
    let mut empty_soname = false;
    let mut mingw_build_id = bald_args_pe_lld::BuildId::default();
    let mut mingw_rpath = None;
    let mut short_options = Vec::new();
    let mut mingw_xlink = Vec::new();
    let reply =
        |request, coff| Ok(ControlFlow::Break(if coff { Reply::Coff(request) } else { Reply::Driver(request) }));
    let mut retry = None;
    while let Some((expanded, source)) =
        retry.take().or_else(|| short_options.pop().or_else(|| argv.next().map(|arg| (None, arg))))
    {
        #[cfg(test)]
        ownership::dispatched(source);
        let arg = expanded.as_deref().unwrap_or(source);
        if state.input.native_argv.active() {
            if driver != Driver::Coff && bald_native_argv::is_option_word(arg) {
                native_option(driver, arg, &mut state)?;
                continue;
            }
            if let Some(name) = state.input.native_argv.unclaimed_option(arg).map_err(anyhow::Error::msg)? {
                if driver == Driver::Coff {
                    diagnostics.warn(format_args!("ignoring unknown argument '{name}'"));
                    continue;
                }
                bail!("unknown argument: {name}");
            }
            if bald_args_native::handle(&mut state, arg, argv)? {
                continue;
            }
        }
        if arg.is_empty() {
            // ld.lld skips an empty argument (`-Wl,` leaves one); GNU ld
            // looks for a file of that name.
            if syntax || state.common.mode.lld() {
                continue;
            }
            empty_input = true;
        }
        if driver == Driver::Coff || driver == Driver::Native && pe_flags.coff_options_only(&state) {
            if slash::is_help(arg) {
                return reply(PrintRequest::Help, true);
            }
            if arg.eq_ignore_ascii_case("--version") {
                return reply(PrintRequest::Version, true);
            }
        }
        // Relative files and nested absolute paths cannot be options. Avoid
        // PE option dispatch and lowercasing for ordinary absolute inputs.
        if !arg.starts_with(['-', '/']) || slash::is_nested_absolute_path(arg) {
            state.input.push_file(source);
            continue;
        }
        if arg.starts_with('/') && !matches!(driver, Driver::Native | Driver::Coff) {
            state.input.push_file(source);
            continue;
        }
        let second = arg.as_bytes().get(1);
        if matches!(second, Some(b'e' | b'E' | b'?'))
            && matches!(driver, Driver::Native | Driver::Coff)
            && bald_args_coff_error_limit::handle(arg, driver == Driver::Coff, &mut state, diagnostics)
        {
            continue;
        }
        let normalized = if second == Some(&b'?') { bald_driver_options::normalize_coff(driver, arg) } else { None };
        let arg = normalized.as_deref().unwrap_or(arg);
        if matches!(arg, "--flavor" | "-flavor") {
            bail!("{arg} must be the first option and may only be specified once");
        }
        if arg == "--personality" || arg.starts_with("--personality=") {
            bail!("--personality was removed; start with --flavor ld.bfd or --flavor ld.lld");
        }
        if state.common.gold_or_mold && matches!(arg, "--icf" | "--spare-program-headers") {
            let value = bald_args_values::required_value(argv, arg)?;
            retry = Some((Some(format!("{arg}={value}")), source));
            continue;
        }
        let Some(option) = bald_driver_options::validate(driver, arg) else {
            let native_name = state.input.native_argv.separate_path_value(source).map_err(anyhow::Error::msg)?;
            let arg = native_name.as_deref().unwrap_or(arg);
            if driver == Driver::Coff {
                // lld-link's option table has no bare `-`: it names an input.
                if arg == "-" || arg.starts_with('/') && std::path::Path::new(arg).is_file() {
                    state.input.push_file(normalized.map_or(Cow::Borrowed(source), Cow::Owned));
                    continue;
                }
                if arg.starts_with('/') {
                    bail!("unknown option {}", arg.split(':').next().unwrap_or(arg));
                }
                diagnostics.warn(format_args!("ignoring unknown argument '{arg}'"));
                continue;
            }
            bail!("unknown argument: {arg}");
        };
        // ld64 -ySYMBOL and MinGW -OLEVEL use joined operands. A bare
        // spelling leaves the following word available to the driver.
        if driver == Driver::Macho && arg == "-y" {
            diagnostics.warn(format_args!("option -y is obsolete; ignored"));
            continue;
        }
        if driver == Driver::Mingw && arg == "-O" {
            continue;
        }
        if driver == Driver::Macho && arg == "-i" {
            diagnostics.warn(format_args!("-i is undocumented and ignored"));
            continue;
        }
        if driver == Driver::Coff && arg[1..].eq_ignore_ascii_case("summary") {
            state.common.args.stats = true;
            continue;
        }
        // Record token identity after operands/`--`: text alone cannot classify a switch.
        if matches!(arg, "--stats" | "-stats" | "-print_statistics" | "--no-fork")
            || arg.starts_with("-plugin-opt=-fresolution=")
        {
            state.relink_ignored_args.push(source);
        }
        if !syntax
            && !matches!(driver, Driver::Macho | Driver::Coff)
            && let Some(short) = bald_args_gnu_clusters::misread_long_option(arg)
        {
            bail!("{arg}: GNU ld reads this as -{short} {}; spell the long option with two dashes (-{arg})", &arg[2..]);
        }
        if let Some(name) = option.pe_library(driver, arg) {
            state.input.push(InputKind::Lib(name.to_owned()));
            continue;
        }
        let arg = if arg == "-undefined" && driver == Driver::Macho {
            arg
        } else if arg == "-undefined" && matches!(driver, Driver::Gnu | Driver::Ld | Driver::GnuPe) {
            "--undefined"
        } else if arg.starts_with('-') && !option.short_joined {
            if expanded.is_some() { argv.split_expanded(arg, source) } else { argv.split(source) }
        } else {
            arg
        };
        let original_arg = arg;
        let canonical = if option.short_joined || matches!(driver, Driver::Macho | Driver::Coff) {
            None
        } else {
            canonical_option(arg, syntax)
                .filter(|_| !matches!(driver, Driver::Gnu | Driver::Ld) || !bald_args_pe_gnu::elf_short_operand(arg))
        };
        let arg = canonical.as_deref().unwrap_or(arg);
        // LLVM validates only the last occurrence of most valued options.
        let slot = last_wins(arg).and_then(|grammar| bald_args_last_wins::slot(arg, grammar));
        if let Some(slot) = slot {
            state.last_wins.replace(slot);
        }
        macro_rules! last_wins {
            ($result:expr) => {
                match $result {
                    Ok(value) => value,
                    Err(error) => match slot {
                        Some(slot) => {
                            state.last_wins.defer(slot, error.into());
                            continue;
                        }
                        None => return Err(error.into()),
                    },
                }
            };
        }
        if pe_gnu && !syntax && (arg == "-Ttext-segment" || arg.starts_with("-Ttext-segment=")) {
            if arg == "-Ttext-segment" {
                argv.next().ok_or_else(|| anyhow::anyhow!("-Ttext-segment requires an argument"))?;
            }
            continue;
        }
        if pe_gnu
            && syntax
            && let Some(spelling) = bald_args_pe_lld::rpath_spelling(original_arg)
        {
            mingw_rpath = Some(spelling);
        }
        if pe_gnu && syntax && bald_args_pe_lld::handle(arg, original_arg, &mut mingw_build_id)? {
            continue;
        }
        if arg.starts_with("--")
            && let Some(name) = bald_args_targets::option(arg)
        {
            state.elf_link.args.target_options.push(name);
        }
        if let Some(name) = bald_args_targets::negative_option(arg) {
            state.elf_link.args.target_options.retain(|&item| item != name);
        }
        state.input.lld_options |= bald_args_spelling::lld_only_option(arg);
        if matches!(arg, "--color-diagnostics" | "--no-color-diagnostics") {
            diagnostics.set_color(if arg == "--color-diagnostics" { ColorMode::Always } else { ColorMode::Never });
            continue;
        }
        if let Some(when) = arg.strip_prefix("--color-diagnostics=") {
            let mode = last_wins!(
                ColorMode::parse(when)
                    .ok_or_else(|| anyhow::anyhow!("--color-diagnostics={when}: expected always, never or auto"))
            );
            diagnostics.set_color(mode);
            continue;
        }
        if let Some(on) = bald_args_spelling::demangle_option(arg) {
            diagnostics.set_demangle(on);
            state.macho.demangle = on;
            continue;
        }
        if matches!(arg, "-soname" | "--soname" | "-h") || arg.starts_with("-soname=") || arg.starts_with("--soname=") {
            let name = match arg.split_once('=') {
                Some((_, name)) => name,
                None => bald_args_values::required_value(argv, arg)?,
            };
            // GNU ld keeps an earlier name over an empty one at once, but
            // warns about a final empty SONAME only after the whole command
            // line, where -w and a later --fatal-warnings apply to it.
            if name.is_empty() && !lld && state.common.args.soname.is_some() {
                diagnostics.warn(format_args!("SONAME must not be empty string; keeping previous one"));
            } else {
                empty_soname = name.is_empty() && !lld;
                state.common.args.soname = (!name.is_empty()).then(|| name.to_owned());
            }
            continue;
        }
        if matches!(driver, Driver::Coff | Driver::Native)
            && let (option @ ("--msvc-ltcg" | "--msvc-c2"), value) = arg.split_once('=').unwrap_or((arg, ""))
        {
            let path = PathBuf::from(value);
            if !path.is_absolute() {
                bail!("{option} requires an absolute backend path, as {option}=<path>");
            }
            if state.pe.msvc_ltcg.replace(path).is_some() {
                bail!("only one MSVC LTCG backend may be specified");
            }
            state.pe.msvc_c2 = option == "--msvc-c2";
            // The toolset and temporary codegen inputs are outside our relink key.
            bald_env::set_cache_option(&mut state.common.args.cache, "0").map_err(anyhow::Error::msg)?;
            continue;
        }
        if last_wins!(bald_args_lto::handle(arg, argv, &mut state, pe_gnu)) {
            state.pe.lld_link |= arg.starts_with('/');
            continue;
        }
        if arg.eq_ignore_ascii_case("-lldmingw") || arg.eq_ignore_ascii_case("/lldmingw") {
            state.pe.use_lld_mingw();
            continue;
        }
        if let Some(options) = bald_args_pe_compat::mingw_option(arg, pe_gnu, || argv.next(), &mut state.pe)? {
            pe_flags.gnu_option(arg);
            if driver == Driver::Mingw && arg.trim_start_matches('-').split('=').next() == Some("Xlink") {
                mingw_xlink.extend(options);
            } else {
                last_wins!(bald_args_pe_lld::forward_options(options, &mut state, diagnostics, &mut pe_flags));
            }
            continue;
        }
        // GNU ld and lld's MinGW driver read `-entry:x` as `-e ntry:x`: a
        // dash starts an lld-link option only on an lld-link command line.
        if (matches!(driver, Driver::Native | Driver::Coff)
            || pe_gnu && (original_arg.starts_with('/') || state.pe.lld_link && state.pe.lld_mingw))
            && last_wins!(slash::handle(original_arg, &mut state, diagnostics, &mut pe_flags))
        {
            continue;
        }
        if !arg.starts_with('-') {
            if matches!(driver, Driver::Native | Driver::Coff) || pe_gnu {
                slash::check_input(arg)?;
            }
            state.input.push_file(normalized.map_or(Cow::Borrowed(source), Cow::Owned));
            continue;
        }
        if !syntax
            && !state.macho.ld64_syntax
            && ((pe_gnu || !original_arg.starts_with("--")) && original_arg.len() > 2
                || matches!(driver, Driver::Gnu | Driver::GnuPe)
                    && bald_args_spelling::gnu_prefix_collision(original_arg))
            && (pe_gnu || !original_arg.starts_with("-L"))
            && (pe_gnu || joined_emulation(original_arg).is_none() || original_arg.contains('='))
            && let Some(expanded) = (if pe_gnu {
                bald_args_spelling::gnu_abbreviation_iter(original_arg, bald_driver_options::scan::pe_long_options())
            } else {
                bald_args_spelling::gnu_abbreviation_target(
                    original_arg,
                    std::iter::empty(),
                    bald_args_gnu_defaults::abbreviation_options(state.optimization.args.emulation),
                )
            })
            .map_err(|error| spelling_error(error, original_arg, source, &mut state.input.native_argv))?
        {
            retry = Some((Some(argv.retry_expanded(expanded)), source));
            continue;
        }
        let long = pe_gnu.then(|| bald_args_pe_gnu::long_option(arg)).flatten();
        let arg = long.as_deref().unwrap_or(arg);
        if !syntax
            && !state.common.cross_driver_options
            && !state.macho.ld64_syntax
            && let Some((flags, tail)) = bald_args_gnu_clusters::expand(arg, diagnostics.silenced())?
        {
            // GNU checks the second letter, after `-w` has silenced it.
            let grouped = flags[1..].iter().any(|flag| *flag != flags[0]) || tail.is_some() && flags.len() > 1;
            if grouped && flags[0] != "-w" {
                diagnostics.warn(format_args!("grouped short command line options are deprecated: {arg}"));
            }
            if let Some(tail) = tail {
                short_options.push((Some(format!("-{}", &arg[tail..])), source));
            }
            short_options.extend(flags.into_iter().rev().map(|flag| (None, flag)));
            continue;
        }
        pe_flags.gnu_option(arg);
        if pe_gnu && bald_args_pe_defaults::gnu::option(&mut state, arg, || argv.next())? {
            continue;
        }
        // GNU's optional -G operand is numeric; otherwise this is the
        // Solaris spelling of -shared and the next argument stays in argv.
        let arg = if arg == "-G" && !syntax && !state.macho.ld64_syntax {
            if let Some(value) = argv.next_if_map(bald_args_spelling::scan::g_operand) {
                bald_args_values::gpsize(value)?;
                continue;
            }
            "-shared"
        } else {
            arg
        };
        match last_wins!(
            bald_args_parse_a::handle(
                diagnostics,
                arg,
                argv,
                bald_args_parse_a::State {
                    formats: &mut state.script.input_format_events,
                    input: &mut state.input,
                    common: &mut state.common,
                    elf_layout: &mut state.elf_layout,
                    elf_link: &mut state.elf_link,
                    elf_dynamic: &mut state.elf_dynamic,
                    diagnostics: &mut state.diagnostics,
                    macho: &mut state.macho,
                    dylib_versions: &mut dylib_versions,
                    pe_gnu,
                },
            )
            .map_err(|error| {
                if state.input.native_argv.active()
                    && error.downcast_ref::<bald_args_common::UnknownFlag>().is_some()
                    && let Ok(Some(name)) = state.input.native_argv.separate_path_value(source)
                {
                    return bald_args_common::UnknownFlag(name).into();
                }
                error
            })
        ) {
            ParseAction::Handled => continue,
            ParseAction::Print(request) => {
                return reply(request, driver == Driver::Coff || pe_flags.coff_options_only(&state));
            }
            ParseAction::Unrecognized => {}
        }
        match last_wins!(bald_args_parse_b::handle(
            diagnostics,
            (arg, source),
            argv,
            bald_args_parse_b::State {
                pe_size_errors: &mut state.pe_size_errors,
                gnu_pe_i386: selected.gnu_pe_i386(),
                input: &mut state.input,
                input_stack: &mut state.input_stack,
                common: &mut state.common,
                diagnostics: &mut state.diagnostics,
                elf_dynamic: &mut state.elf_dynamic,
                elf_layout: &mut state.elf_layout,
                elf_link: &mut state.elf_link,
                macho: &mut state.macho,
                optimization: &mut state.optimization,
                pe: &mut state.pe,
            },
        )) {
            ParseAction::Handled => continue,
            ParseAction::Print(request) => {
                return reply(request, driver == Driver::Coff || pe_flags.coff_options_only(&state));
            }
            ParseAction::Unrecognized => {}
        }
        let result = bald_args_parse_c::handle(
            diagnostics,
            arg,
            argv,
            bald_args_parse_c::State {
                script_dirs: &|| search.for_explicit_script(&script_dirs, directories),
                input: &mut state.input,
                common: &mut state.common,
                diagnostics: &mut state.diagnostics,
                elf_dynamic: &mut state.elf_dynamic,
                elf_layout: &mut state.elf_layout,
                elf_link: &mut state.elf_link,
                macho: &mut state.macho,
                optimization: &mut state.optimization,
                pe: &mut state.pe,
                script: &mut state.script,
            },
        );
        if let Err(error) = result {
            if !syntax
                && !pe_gnu
                && !state.macho.ld64_syntax
                && error.downcast_ref::<bald_args_common::UnknownFlag>().is_some()
                && let Some(expanded) = bald_args_spelling::gnu_abbreviation_target(
                    original_arg,
                    std::iter::empty(),
                    bald_args_gnu_defaults::abbreviation_options(state.optimization.args.emulation),
                )
                .map_err(|error| spelling_error(error, original_arg, source, &mut state.input.native_argv))?
            {
                retry = Some((Some(argv.retry_expanded(expanded)), source));
                continue;
            }
            if let Some(slot) = slot {
                state.last_wins.defer(slot, error);
                continue;
            }
            return Err(error);
        }
    }
    if empty_soname {
        diagnostics.warn(format_args!("SONAME must not be empty string; ignored"));
    }
    if selected.native_output(
        &state.pe,
        state.common.mode.relocatable(),
        state.common.information.output_format.as_deref(),
    ) {
        state.common.information.output_format = None;
        state.optimization.args.oformat_explicit = false;
    }
    if let Some(name) = bald_args_native::rejected::format_to_check(&state, pe_gnu)
        && let Err(error) = bald_args_parse_c::optimization::oformat(lld, name)
    {
        bald_args_native::rejected::RejectedElfInputs::format_error(rejected, state, pe_gnu);
        return Err(error);
    }
    if matches!(state.common.deferred_print, Some(PrintRequest::Help)) {
        if let Some(name) = dylib_versions.missing_operand() {
            diagnostics.recovered_error(format_args!("{name}: missing argument"));
        }
    } else {
        dylib_versions.finish_parse(&mut state, target)?;
    }
    bald_args_script_command::finish_default(&mut state)?;
    // MinGW prints its own help or version before it runs the translated COFF command.
    if driver == Driver::Mingw
        && let Some(request) = state.common.deferred_print.take()
    {
        return reply(request, false);
    }
    bald_args_pe_lld::finish_xlink(mingw_xlink, &mut state, diagnostics, &mut pe_flags)?;
    if pe_gnu && syntax {
        state.pe.include_glob.append(&mut state.elf_dynamic.args.undefined_glob);
    }
    let result = slash::finish(&mut state, pe_flags);
    if let Some(operand) = state.coff_limit_error.take() {
        let later = result.and_then(|()| state.pe_size_errors.finish());
        return Err(bald_args_coff_error_limit::invalid(&operand, later));
    }
    result?;
    if state.pe.msvc_c2 && state.pe.msvc_ltcg.is_none() && state.pe.lld_link && !state.pe.lld_mingw {
        bald_env::set_cache_option(&mut state.common.args.cache, "0").map_err(anyhow::Error::msg)?;
    }
    if state.pe.msvc_ltcg.is_some() && state.pe.msvc_ltcg_off {
        bail!("/LTCG:OFF requires the automatic MSVC per-object compiler");
    }
    if state.pe.msvc_ltcg.is_some() && (!state.pe.lld_link || state.pe.lld_mingw) {
        bail!("MSVC LTCG requires the MSVC-style PE driver");
    }
    if matches!(driver, Driver::Coff | Driver::Mingw) && !state.pe.timestamp_explicit {
        state.pe.timestamp = bald_args_pe_gnu::source_date_epoch().map_err(anyhow::Error::msg)?;
    }
    if state.pe.lld_link && !state.pe.lld_mingw {
        state.pe.export_all_symbols = false;
    }
    if state.pe.runtime_pseudo_reloc_v1 {
        bail!(
            "--enable-runtime-pseudo-reloc-v1 is not supported: bald writes version 2 \
             pseudo-relocations only (--enable-runtime-pseudo-reloc-v2)"
        );
    }
    if pe_gnu {
        bald_args_pe_defaults::gnu::finish(&mut state);
    }
    if pe_gnu && syntax {
        // Stripping suppresses MinGW's default build ID unless a PDB was requested.
        let stripped = state.common.args.strip_all || state.common.args.strip_debug;
        state.pe.build_id = mingw_build_id.finish(!stripped || state.pe.pdb.is_some(), diagnostics);
        if let Some(spelling) = mingw_rpath {
            diagnostics.warn(format_args!("parameter {spelling} has no effect on PE/COFF targets"));
        }
    }
    if state.common.args.fatal_warnings && (lld || driver == Driver::Coff) {
        diagnostics.report_warnings_as_errors();
    }
    if driver == Driver::Coff && state.common.args.fatal_warnings && diagnostics.warnings() != 0 {
        // lld-link reported each warning as an error and adds nothing more.
        return Err(bald_error::fatal_warnings().into_anyhow());
    }
    if empty_input && state.pe.lld_link {
        state.input.inputs.retain(|input| {
            !matches!(&input.kind,
            InputKind::File(path) if input.direct && path.is_empty())
        });
    }
    Ok(ControlFlow::Continue(state))
}

/// An option word with non-UTF-8 bytes: joined `-L` takes them as a
/// directory, as GNU ld and ld.lld do; no other option can.
#[cold]
fn native_option(driver: Driver, source: &str, state: &mut ParseState<'_>) -> Result<()> {
    let word = state.input.native_argv.operand(source).map_err(anyhow::Error::msg)?.unwrap_or_default();
    use bald_native_argv::NativeOption;
    let bytes = word.as_os_str().as_encoded_bytes();
    match bald_native_argv::classify_option(bytes, driver == Driver::Macho, || {
        bald_driver_options::validate(driver, &word.to_string_lossy()).is_some()
    }) {
        NativeOption::LibraryDirectory(dir) => {
            #[cfg(unix)]
            let dir = std::path::PathBuf::from(<std::ffi::OsStr as std::os::unix::ffi::OsStrExt>::from_bytes(dir));
            #[cfg(not(unix))]
            let dir = std::path::PathBuf::from(String::from_utf8_lossy(dir).into_owned());
            state.input.lib_dirs.push(dir);
            Ok(())
        }
        NativeOption::UnsupportedValue => {
            bail!("{}: non-UTF-8 values are not supported for this option", bald_input_file_name::of_path(&word))
        }
        NativeOption::Unknown => bail!("unknown argument: {}", bald_input_file_name::of_path(&word)),
    }
}

#[cold]
fn spelling_error(error: String, spelling: &str, source: &str, native: &mut bald_native_argv::Parse) -> anyhow::Error {
    match native.separate_path_value(source) {
        Ok(Some(word)) => anyhow::Error::msg(error.replace(spelling, &word)),
        Ok(None) => anyhow::Error::msg(error),
        Err(error) => anyhow::Error::msg(error),
    }
}

/// The grammar of an option LLVM's drivers validate only at its last occurrence.
fn last_wins_grammar(
    selected: bald_args_pe_gnu::ParserDriver,
) -> impl Fn(&str) -> Option<bald_args_last_wins::Grammar> {
    use bald_args_last_wins::Grammar;
    let default = if selected.grammar() == Driver::Coff {
        Some(Grammar::Coff)
    } else if !selected.lld_semantics() || selected.grammar() == Driver::Macho {
        None
    } else if selected.is_pe() {
        Some(Grammar::MingwLld)
    } else {
        Some(Grammar::ElfLld)
    };
    move |arg| default.map(|grammar| if arg.starts_with('/') { Grammar::Coff } else { grammar })
}

#[test]
fn last_wins_preserves_driver_policy_for_slash_words() {
    use bald_args_last_wins::Grammar::{Coff, ElfLld, MingwLld};
    use bald_args_pe_gnu::ParserDriver as DriverMode;
    for (selected, dash, slash) in [
        (DriverMode::Coff { pe_emulation: false }, Some(Coff), Some(Coff)),
        (DriverMode::Mingw, Some(MingwLld), Some(Coff)),
        (DriverMode::Elf { bfd_semantics: false }, Some(ElfLld), Some(Coff)),
        (DriverMode::Elf { bfd_semantics: true }, None, None),
        (DriverMode::Macho { pe_emulation: true }, None, None),
        (DriverMode::Gnu, None, None),
        (DriverMode::Native, Some(ElfLld), Some(Coff)),
    ] {
        let grammar = last_wins_grammar(selected);
        assert_eq!(grammar("--entry"), dash);
        assert_eq!(grammar("/entry"), slash);
        assert_eq!(grammar("-e"), dash);
    }
}
