#![forbid(clippy::pub_use)]
pub mod information;
#[cfg(test)]
mod ownership;
use anyhow::{Result, bail};
use bald_args_common::InputKind;
use bald_args_diagnostics::{ColorMode, Diagnostics};
use bald_args_parse_macho::dylib_versions::Target;
use bald_args_pe_compat::MingwAction;
use bald_args_pe_gnu::{
    ScriptSearch,
    switch::{Action, PrefixSearch, Spellings, inspect, note_resolution_files},
};
use bald_args_pe_options::slash;
use bald_args_state::{ParseAction, ParseState, PrintRequest};
use bald_driver_options::Driver;
use information::Reply;
use std::borrow::Cow;
use std::ops::ControlFlow;
use std::path::PathBuf;
pub type OptionsOutcome<'arg> = ControlFlow<information::Reply, ParseState<'arg>>;

type Head<'arg, T> = (Option<T>, &'arg str);

/// Finish the current expansion before any remaining short switches,
/// then take the next word (which may itself be a restored operand).
#[inline]
fn next_option<'arg, T>(
    retry: &mut Option<Head<'arg, T>>,
    shorts: &mut Vec<Head<'arg, T>>,
    argv: &mut impl Iterator<Item = &'arg str>,
) -> Option<Head<'arg, T>> {
    if let Some(head) = retry.take() {
        return Some(head);
    }
    if let Some(head) = shorts.pop() {
        return Some(head);
    }
    Some((None, argv.next()?))
}

enum WordRole {
    Skip,
    Help,
    Version,
    File,
    Switch,
}

#[inline]
fn word_role(driver: Driver, arg: &str, skip_empty: bool, coff_only: bool) -> WordRole {
    let info = driver == Driver::Coff || driver == Driver::Native && coff_only;
    if skip_empty && arg.is_empty() {
        WordRole::Skip // ld.lld skips an empty argument left by -Wl, while GNU ld opens it.
    } else if info && slash::is_help(arg) {
        WordRole::Help
    } else if info && arg.eq_ignore_ascii_case("--version") {
        WordRole::Version
    } else {
        file_or_switch(arg, matches!(driver, Driver::Native | Driver::Coff))
    }
}

// A second slash before the colon identifies a nested absolute path.
fn file_or_switch(arg: &str, pe: bool) -> WordRole {
    match arg.as_bytes() {
        // A file of this name, for GNU ld and lld alike.
        b"-" => WordRole::File,
        [b'-', ..] => WordRole::Switch,
        [b'/', ..] if pe && !slash::is_nested_absolute_path(arg) => WordRole::Switch,
        _ => WordRole::File,
    }
}

/// Pass on what the words that `front` read ask of the diagnostics and of the list of exports.
fn settle_front(diagnostics: &Diagnostics, state: &mut ParseState<'_>) -> Result<()> {
    if state.common.args.no_warnings {
        diagnostics.silence();
        diagnostics.allow_recovered_errors();
    }
    if state.common.args.fatal_warnings {
        diagnostics.begin_fatal_warnings();
    }
    let dynamic = &mut state.elf_dynamic;
    let exports = std::mem::take(&mut dynamic.exports);
    dynamic.dynamic_list_explicit |= bald_args_exports::add(exports, &mut dynamic.args.dynamic_list)?;
    Ok(())
}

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
    state.script.file_remap = script_remap.map(bald_args_state::FileRemap);
    state.input.native_argv = native_argv;
    let directories = || selected.script_directories(words);
    let search = selected.script_search();
    let script_dirs = std::cell::OnceCell::new();
    state.set_lld(lld, if search == ScriptSearch::BeforeParsing { directories() } else { Vec::new() });
    // A compiler's line for GNU ld needs no other handler.
    let read = if driver == Driver::Gnu { bald_args_plain::words::front(words, &mut state) } else { 0 };
    settle_front(diagnostics, &mut state)?;
    note_resolution_files(&words[..read], &state.elf_link.args, &mut state.relink_ignored_args);
    let mut rest = words[read..].iter().copied();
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
    state.common.lld_macho = selected.lld_macho();
    state.pe.lld_link = driver == Driver::Coff;
    state.pe.lld_mingw = driver == Driver::Mingw;
    let mut dylib_versions = Default::default();
    let mut empty_input = false;
    let mut empty_soname = false;
    let mut foreign = None;
    let mut mingw_build_id = bald_args_pe_lld::BuildId::default();
    let mut mingw_rpath = None;
    let mut short_options = Vec::new();
    let mut mingw_xlink = Vec::new();
    let mut versions = bald_args_pe_lld::versions::Versions::default();
    let reply =
        |request, coff| Ok(ControlFlow::Break(if coff { Reply::Coff(request) } else { Reply::Driver(request) }));
    let mut retry = None;
    while let Some((expanded, source)) = next_option(&mut retry, &mut short_options, argv) {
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
        match word_role(driver, arg, syntax || state.common.mode.lld(), pe_flags.coff_options_only(&state)) {
            WordRole::Skip => continue,
            WordRole::Help => return reply(PrintRequest::Help, true),
            WordRole::Version => return reply(PrintRequest::Version, true),
            WordRole::File => {
                empty_input |= arg.is_empty();
                state.input.push_file(source);
                continue;
            }
            WordRole::Switch => {}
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
        let (option, probe_gnu) = match inspect(driver, arg, state.common.gold_or_mold, syntax) {
            Action::LateFlavor => bail!("{arg} must be the first option and may only be specified once"),
            Action::RemovedPersonality => {
                bail!("--personality was removed; start with --flavor ld.bfd or --flavor ld.lld");
            }
            Action::JoinNext => {
                let value = bald_args_values::required_value(argv, arg)?;
                retry = Some((Some(format!("{arg}={value}")), source));
                continue;
            }
            Action::Unknown => {
                let native_name = state.input.native_argv.separate_path_value(source).map_err(anyhow::Error::msg)?;
                if driver == Driver::Coff {
                    if bald_args_pe_lld::unmatched_coff_input(native_name.as_deref().unwrap_or(source), diagnostics)? {
                        state.input.push_file(source);
                    }
                    continue;
                }
                let arg = native_name.as_deref().unwrap_or(arg);
                bail!("unknown argument: {arg}");
            }
            Action::ObsoleteY => {
                diagnostics.warn(format_args!("option -y is obsolete; ignored"));
                continue;
            }
            Action::UndocumentedI => {
                diagnostics.warn(format_args!("-i is undocumented and ignored"));
                continue;
            }
            Action::IgnoreO => continue,
            Action::Summary => {
                state.common.args.stats = true;
                continue;
            }
            Action::Accepted { option, ignore_in_relink, probe_gnu } => {
                // Use token identity here. The same text can be an operand or a file.
                if ignore_in_relink {
                    state.relink_ignored_args.push(source);
                }
                (option, probe_gnu)
            }
        };
        if probe_gnu && let Some(short) = bald_args_gnu_clusters::misread_long_option(arg) {
            bail!("{arg}: GNU ld reads this as -{short} {}; spell the long option with two dashes (-{arg})", &arg[2..]);
        }
        foreign = foreign.or_else(|| bald_driver_options::foreign_to_elf(driver, arg).then_some(source));
        if let Some(name) = option.pe_library(driver, arg) {
            state.input.push(InputKind::Lib(name.to_owned()));
            continue;
        }
        let (original_arg, parts) =
            selected.prepare_argument(argv, arg, source, expanded.is_some(), option.short_joined);
        let canonical = parts.map(|(prefix, rest)| format!("{prefix}{rest}"));
        let arg = canonical.as_deref().unwrap_or(original_arg);
        // LLVM validates only the last occurrence of most valued options.
        let occurrence = state.last_wins.begin(arg, last_wins(arg));
        macro_rules! last_wins {
            ($result:expr) => {
                match $result {
                    Ok(value) => value,
                    Err(error) => {
                        occurrence.reject(&mut state.last_wins, error.into())?;
                        continue;
                    }
                }
            };
        }
        if pe_gnu && !syntax && (arg == "-Ttext-segment" || arg.starts_with("-Ttext-segment=")) {
            let address = arg.strip_prefix("-Ttext-segment=").or_else(|| argv.next());
            bald_args_values::check_text_segment(address)?;
            continue;
        }
        if pe_gnu
            && syntax
            && let Some(spelling) = bald_args_pe_lld::rpath_spelling(original_arg, source.contains('='))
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
        if matches!(arg, "-soname" | "--soname" | "-h") {
            let name = bald_args_values::required_value(argv, arg)?;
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
        // GNU ld looks for a library called `ldmingw`.
        if driver != Driver::Gnu && (arg.eq_ignore_ascii_case("-lldmingw") || arg.eq_ignore_ascii_case("/lldmingw")) {
            state.pe.use_lld_mingw();
            continue;
        }
        if let Some(action) = bald_args_pe_compat::mingw_action(arg, pe_gnu, || argv.next(), &mut state.pe)? {
            pe_flags.gnu_option(arg);
            match action {
                MingwAction::Handled => {}
                MingwAction::Xlink(word) if driver == Driver::Mingw => mingw_xlink.push(word),
                MingwAction::Translated(word) | MingwAction::Xlink(word) => {
                    last_wins!(bald_args_pe_lld::forward_options([word], &mut state, diagnostics, &mut pe_flags));
                }
            }
            continue;
        }
        // GNU ld and lld's MinGW driver read `-entry:x` as `-e ntry:x`: a
        // dash starts an lld-link option only on an lld-link command line.
        if (matches!(driver, Driver::Native | Driver::Coff)
            || pe_gnu && (original_arg.starts_with('/') || state.pe.lld_link && state.pe.lld_mingw))
            && slash::handle(original_arg, &mut state, diagnostics, &mut pe_flags)?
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
        let spellings = Spellings {
            lld: syntax,
            ld64: state.macho.ld64_syntax,
            pe: pe_gnu,
            cross_driver: state.common.cross_driver_options,
        };
        let expansion = match spellings.search(driver, original_arg) {
            PrefixSearch::Skip => Ok(None),
            PrefixSearch::Pe => {
                bald_args_spelling::gnu_abbreviation_iter(original_arg, bald_driver_options::scan::pe_long_options())
            }
            PrefixSearch::Emulation => bald_args_spelling::gnu_abbreviation_target(
                original_arg,
                std::iter::empty(),
                bald_args_gnu_defaults::abbreviation_options(state.optimization.args.emulation),
            ),
        };
        if let Some(expanded) =
            expansion.map_err(|error| spelling_error(error, original_arg, source, &mut state.input.native_argv))?
        {
            retry = Some((Some(argv.retry_expanded(expanded)), source));
            continue;
        }
        let long = pe_gnu.then(|| bald_args_pe_gnu::long_option(arg)).flatten();
        let arg = long.as_deref().unwrap_or(arg);
        if spellings.clusters()
            && let Some((flags, tail)) = bald_args_gnu_clusters::expand(arg, diagnostics.silenced())?
        {
            if bald_args_gnu_clusters::warn(&flags, tail.is_some()) {
                diagnostics.warn(format_args!("grouped short command line options are deprecated: {arg}"));
            }
            let joined = tail.map(|i| format!("-{}", &arg[i..]));
            bald_args_gnu_clusters::enqueue(&mut short_options, flags, joined, source);
            continue;
        }
        pe_flags.gnu_option(arg);
        if driver == Driver::Mingw && versions.record(source, || argv.next(), &mut state)? {
            continue;
        }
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
                    input_stack: &mut state.input_stack,
                    common: &mut state.common,
                    elf_layout: &mut state.elf_layout,
                    elf_link: &mut state.elf_link,
                    elf_dynamic: &mut state.elf_dynamic,
                    diagnostics: &mut state.diagnostics,
                    macho: &mut state.macho,
                    optimization: &mut state.optimization,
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
            occurrence.reject(&mut state.last_wins, error)?;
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
    bald_args_script_command::check_repeated_inputs(&state)?;
    bald_args_script_command::finish_default(&mut state)?;
    // MinGW prints its own help or version before it runs the translated COFF command.
    if driver == Driver::Mingw
        && let Some(request) = state.common.deferred_print.take()
    {
        return reply(request, false);
    }
    if driver == Driver::Mingw {
        versions.apply(&mut state, diagnostics, &mut pe_flags)?;
        // --pdb translates to /debug and /pdb before any forwarded options.
        state.pe.debug = state.pe.pdb.is_some();
        bald_args_pe_lld::finish_xlink(mingw_xlink, &mut state, diagnostics, &mut pe_flags)?;
    }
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
    if let Some(option) = foreign.filter(|_| state.optimization.args.emulation.is_some()) {
        bail!("unknown argument: {option} (not an option of ELF links, which -m selects)");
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
            diagnostics.mingw_driver_warning(format_args!("parameter {spelling} has no effect on PE/COFF targets"));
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

/// Order files are link inputs. Help and version requests never need them.
pub fn finish_order_files(state: &mut ParseState<'_>) -> Result<()> {
    bald_args_parse_c::optimization::finish_order(state)?;
    bald_args_parse_macho::finish_order(&mut state.common, &mut state.macho)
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
    // slash::handle owns COFF options, including -name:value. Joined
    // --rsp-quoting= is a driver option even in lld-link mode.
    move |arg| match default {
        Some(Grammar::Coff) if !arg.starts_with("--") => None,
        _ if arg.starts_with('/') => None,
        _ => default,
    }
}
