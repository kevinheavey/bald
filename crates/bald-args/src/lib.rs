mod info;

use anyhow::{Result, bail};
use bald_args_build_elf::{ElfBuildStates, build_elf_args};
use bald_args_diagnostics::Diagnostics;
use bald_args_elf::{OrphanHandling, SectionOrder};
use bald_args_native::information::{LinkParse, short_version};
use bald_args_native::rejected::{RejectedElfInputs, normalize_input_paths};
use bald_args_parse_macho::dylib_versions::Target;
use bald_args_pe_options::slash;
use bald_args_spelling::{names_ld_bfd, names_lld_link_or_ld64};
use bald_args_state::{InputState, ParseState, PrintRequest};
use bald_args_types::Args;
use bald_args_values::print_text;
use bald_driver_options::{Driver, scan};
use bald_error::ResultExt as _;
use bald_error::implementation::anyhow_context as context_error_literal;
use bald_error_core::ErrorKind;
use bald_input_format::InputFormat;
use std::ops::ControlFlow;
use std::path::PathBuf;
pub type ParseOutcome<'arg> = ControlFlow<String, Args<'arg>>;
pub fn parse<'arg, I: Iterator<Item = &'arg str>>(
    par: &bald_par::Par,
    argv: I,
) -> bald_error_core::Result<ParseOutcome<'arg>> {
    parse_with_diagnostics(par, &Diagnostics::default(), argv)
}
pub fn parse_with_diagnostics<'arg, I: Iterator<Item = &'arg str>>(
    par: &bald_par::Par,
    diagnostics: &Diagnostics,
    argv: I,
) -> bald_error_core::Result<ParseOutcome<'arg>> {
    let program = std::env::args_os().next();
    parse_with_diagnostics_and_program(par, diagnostics, argv, program.as_deref())
}

pub fn parse_with_diagnostics_and_program<'arg, I: Iterator<Item = &'arg str>>(
    par: &bald_par::Par,
    diagnostics: &Diagnostics,
    argv: I,
    program: Option<&std::ffi::OsStr>,
) -> bald_error_core::Result<ParseOutcome<'arg>> {
    parse_with_diagnostics_inner(
        par,
        diagnostics,
        argv,
        program,
        Default::default(),
        (None, Target::Options),
        None,
        false,
    )
    .with_kind(ErrorKind::InvalidInvocation)
}

/// A link's parse: [`parse_with_diagnostics_and_program`], with the program
/// name from the process when not given, and what the link knows besides
/// its command line for the incremental layout's default. A version error
/// records a recognized input format in `link` for diagnostic dispatch.
pub fn parse_link<'arg, I: Iterator<Item = &'arg str>>(
    par: &bald_par::Par,
    diagnostics: &Diagnostics,
    argv: I,
    program: Option<&std::ffi::OsStr>,
    incremental: bald_args_incremental::Hints,
    link: &mut LinkParse<'arg>,
    default_pe: bool,
) -> bald_error_core::Result<(ParseOutcome<'arg>, bool)> {
    let process = program.is_none().then(|| std::env::args_os().next()).flatten();
    let program = program.or(process.as_deref());
    let mut probe_wasm = false;
    let parsed = parse_with_diagnostics_inner(
        par,
        diagnostics,
        argv,
        program,
        incremental,
        (link.frontend, Target::for_link(&mut link.frontend, bald_args_native::input_format, par)),
        Some((&mut probe_wasm, &mut link.version_banner, &mut link.rejected_inputs)),
        default_pe,
    )
    .with_kind(ErrorKind::InvalidInvocation);
    if let Some(inputs) = &mut link.rejected_inputs {
        inputs.prepare();
    }
    Ok((parsed?, probe_wasm))
}

#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
fn parse_with_diagnostics_inner<'arg, I: Iterator<Item = &'arg str>>(
    par: &bald_par::Par,
    diagnostics: &Diagnostics,
    argv: I,
    program: Option<&std::ffi::OsStr>,
    incremental: bald_args_incremental::Hints,
    (frontend, target): (Option<InputFormat>, Target<'_>),
    link_info: Option<(&mut bool, &mut Option<String>, &mut Option<RejectedElfInputs<'arg>>)>,
    default_pe: bool,
) -> Result<ParseOutcome<'arg>> {
    let linking = link_info.is_some();
    let (mut probe_wasm, link_banner, mut rejected) = match link_info {
        Some((probe, banner, inputs)) => (Some(probe), Some(banner), Some(inputs)),
        None => (None, None, None),
    };
    let mut argv: Vec<&'arg str> = argv.collect();
    let native_argv = bald_native_argv::Parse::prepare(&mut argv);
    let bfd = program.is_some_and(names_ld_bfd);
    let gnu_emulation = bfd.then(|| bald_env::get_string(bald_env::Var::LdEmulation)).flatten();
    let selected = bald_args_pe_gnu::ParserDriver::select(program, &argv, default_pe, gnu_emulation.as_deref());
    let gnu_emulation = gnu_emulation.as_deref().map(|name| name.strip_prefix("gld").unwrap_or(name));
    let pe_gnu = selected.is_pe();
    if default_pe && !pe_gnu {
        bail!("this PE/COFF driver requires a PE emulation");
    }
    // The program name picks the option grammar; ld.lld's is LLVM's.
    let syntax = selected.elf_lld_syntax();
    let driver = selected.grammar();
    // `--chroot` applies to every parser read, wherever the option appears.
    let chroot = bald_chroot::prescan(scan::chroot_args_with_driver(&argv, driver));
    let script_remap = if syntax { bald_args_remap::option_files(&mut argv, chroot.as_deref())? } else { None };
    let lld = selected.lld_semantics();
    // The banner names the personality the link will use, so plain `ld`
    // (LLD semantics unless invoked as `ld.bfd`) does not claim to be GNU ld.
    let elf_lld = lld && !matches!(driver, Driver::Mingw);
    let version = || {
        info::version(program).unwrap_or_else(|| {
            if program.is_some_and(names_lld_link_or_ld64) {
                bald_args_gnu_defaults::lld_version::<false>()
            } else {
                bald_args_gnu_defaults::version(syntax || elf_lld)
            }
        })
    };
    let mut render = |request, selected_driver| {
        if matches!(request, PrintRequest::Help | PrintRequest::DetailedHelp | PrintRequest::Version)
            && let Some(probe) = probe_wasm.as_deref_mut()
        {
            *probe = selected_driver == Driver::Native;
        }
        if matches!(request, PrintRequest::Version) {
            if selected_driver == Driver::Coff && driver == Driver::Native {
                return bald_args_gnu_defaults::lld_version::<false>();
            }
            return version();
        }
        if matches!(request, PrintRequest::Help | PrintRequest::DetailedHelp)
            && let Some(help) = info::help(program, selected_driver, matches!(request, PrintRequest::DetailedHelp))
        {
            return help;
        }
        // Toolchains inspect the traditional help when invoking a compatible driver.
        let request = if matches!(request, PrintRequest::Help) && selected_driver != Driver::Native {
            PrintRequest::DetailedHelp
        } else {
            request
        };
        print_text(request)
    };
    if !lld && matches!(driver, Driver::Native | Driver::Gnu) {
        gnu_emulation_prescan(&argv, gnu_emulation)?;
    }
    // lld reads its whole command line before warning: a later /WX or
    // --fatal-warnings still makes an option's warning an error.
    let (fatal, silent) = scan::warning_controls(&argv, driver, lld);
    if fatal == Some(true) {
        diagnostics.report_warnings_as_errors();
    }
    if silent {
        diagnostics.silence();
    }
    // Unknown options do not end the parse of a frontend that reports them all.
    let mut unknown = Vec::new();
    let parsed = bald_args_parser::parse_options(
        (diagnostics, &mut unknown),
        (chroot, slash::Flags::for_program(program), selected),
        native_argv,
        script_remap,
        incremental.requested,
        rejected.as_deref_mut(),
        (&argv, target.for_driver(driver), program),
    );
    if !unknown.is_empty() {
        unknown.extend(parsed.err());
        bald_args_diagnostics::input_errors::fail_on_all(unknown, diagnostics)?;
        bail!("unknown arguments");
    }
    let request = match parsed {
        Ok(ControlFlow::Continue(mut state)) => {
            state.elf_layout.args.control.dot_addresses = syntax;
            // Automatic Mach-O detection may learn the driver after -w was
            // parsed. Apply ld64's final policy before its deferred warnings.
            if state.macho.ld64_syntax && state.common.args.fatal_warnings {
                diagnostics.resume_warnings();
                diagnostics.report_warnings_as_errors();
                state.common.args.no_warnings = false;
            }
            state.input.native_argv.finish().map_err(anyhow::Error::msg)?;
            if let Some(error) = &state.optimization.emulation_error {
                bail!("{error}");
            }
            if matches!(state.common.deferred_print, Some(PrintRequest::Help)) {
                let frontend =
                    if driver == Driver::Native && state.macho.uses_macho_options() { Driver::Macho } else { driver };
                return Ok(ControlFlow::Break(render(PrintRequest::Help, frontend)));
            }
            let address_error = state
                .elf_layout
                .named_address_error
                .take()
                .or_else(|| state.elf_layout.check_short_section_starts().err().map(anyhow::Error::from));
            let asks_version =
                state.common.print_version || matches!(state.common.deferred_print, Some(PrintRequest::Version));
            let elf_banner = asks_version && bald_args_native::is_elf_lld(&state, pe_gnu);
            let pending = link_banner.filter(|_| elf_banner);
            if let Some(error) = address_error {
                bald_args_native::information::address_error_banner(&state, version, pending);
                return Err(error);
            }
            let mut other_banner = None;
            let banner = pending.unwrap_or(&mut other_banner);
            if let ControlFlow::Break(version) = short_version(&state, elf_banner, version, linking.then_some(banner)) {
                if let Some(probe) = probe_wasm {
                    *probe = elf_banner && driver == Driver::Native;
                }
                return Ok(ControlFlow::Break(version));
            }
            if !pe_gnu
                && !state.macho.ld64_syntax
                && !state.pe.lld_link
                && state.optimization.args.emulation.is_none()
                && state.optimization.emulation_error.is_none()
            {
                let program_default = bald_args_gnu_defaults::program_emulation(program).or_else(|| {
                    let driver = bfd.then(|| bald_env::get(bald_env::Var::CollectGcc)).flatten()?;
                    bald_args_gnu_defaults::driver_emulation(&driver)
                });
                let name = gnu_emulation.or(program_default.as_deref());
                if let Some(name) = name {
                    state.optimization.args.emulation_default = gnu_emulation.is_none();
                    let selected = bald_args_values::emulation(name)?;
                    state.optimization.args.emulation = selected.target.map(|arch| {
                        bald_args_gnu_defaults::implicit_byte_order(arch, state.optimization.args.big_endian)
                    });
                    state.optimization.args.osabi = selected.osabi;
                    state.optimization.args.arm.bare_metal = selected.bare_metal;
                    state.common.generic_ppc = name == "elf32ppc";
                }
            }
            if !lld {
                state.optimization.args.emulation =
                    state.optimization.args.emulation.map(|arch| {
                        bald_args_gnu_defaults::implicit_byte_order(arch, state.optimization.args.big_endian)
                    });
            }
            if pe_gnu && state.pe.machine.is_none() {
                let selected = gnu_emulation.map(bald_args_values::emulation).transpose()?;
                state.pe.machine = selected
                    .and_then(|emulation| emulation.pe_machine)
                    .or_else(|| bald_driver_options::scan::program_machine(program));
            }
            if let Some(request) = state.common.deferred_print.take() {
                return Ok(ControlFlow::Break(render(request, driver)));
            }
            if !pe_gnu
                && let Some(error) = if lld { state.input.groups.lld_error() } else { state.input.groups.lib_error() }
            {
                bail!("{error}");
            }
            for _ in 0..state.input.groups.gnu_unclosed() {
                diagnostics.warn(format_args!("missing --end-group; added as last command line option"));
            }
            // -nostdlib means the same as /nodefaultlib.
            state.pe.no_default_libraries |= state.common.information.no_standard_libraries;
            if state.input.default_dirlist.is_some() {
                state.common.information.no_standard_libraries = true;
            }
            if pe_gnu {
                bald_args_pe_defaults::gnu::search_paths(&mut state, program);
            }
            let finished = bald_args_native::elf_output::finish_options(&mut state, pe_gnu, linking);
            if let Err(error) = finished {
                RejectedElfInputs::mode_error(rejected, state, pe_gnu);
                return Err(error);
            }
            // GNU ld fopens `-o -` as a file named `-`; only LLVM's drivers stream.
            if !state.common.mode.lld()
                && !state.pe.lld_link
                && !state.macho.ld64_syntax
                && state.common.args.output.as_os_str() == "-"
            {
                state.common.args.output = "./-".into();
            }
            if let Some(arch) = state.optimization.args.emulation {
                state.common.aux_hash ^= (arch as u64).wrapping_add(1).rotate_left(29)
                    ^ u64::from(state.optimization.args.osabi.unwrap_or(0)).rotate_left(41);
            }
            if linking
                && driver == Driver::Native
                && state.common.information.print_output_format
                && !state.input.inputs.is_empty()
            {
                let text = bald_args_parser::information::infer_output_format(par, &mut state, frontend)?;
                return Ok(ControlFlow::Break(text));
            }
            if (state.common.information.print_output_format || state.elf_link.args.verbose)
                && let Some(text) = bald_args_parser::information::finish(&mut state, pe_gnu, program)?
            {
                return Ok(ControlFlow::Break(text));
            }
            if linking {
                if driver == Driver::Gnu {
                    bald_args_native::elf_output::check_gnu_filtees(&state).map_err(bald_error::invalid_invocation)?;
                }
                if state.macho.selected_platform_error(state.common.mode.relocatable()).is_some() {
                    bald_args_native::macho_platform::infer(&mut state)?;
                }
                if let Some(message) = state.macho.selected_platform_error(state.common.mode.relocatable()) {
                    bail!(message);
                }
                bald_env::check_incremental(state.elf_link.args.incremental_requested)?;
            }
            state.pe_size_errors.finish()?;
            state.last_wins.finish()?;
            // Order files are link inputs. Help and version requests never need them.
            bald_args_parse_c::optimization::finish_order(&mut state)?;
            bald_args_parse_macho::finish_order(&mut state.common, &mut state.macho)?;
            let search_dirs = state.common.print_version;
            let mut args = finish_parse(diagnostics, state, selected, incremental, rejected)?;
            args.macho.print_search_dirs = args.macho.ld64_syntax && search_dirs;
            // ld64.lld also traces the dylib search when this is set, to any value.
            if args.macho.ld64_syntax && !args.macho.print_dylib_search {
                args.macho.print_dylib_search = bald_env::get(bald_env::Var::RcTraceDylibSearching).is_some();
            }
            args.common.version_banner = banner.take();
            if lld {
                args.elf.dynamic.lld_binding_defaults();
                args.elf.linking.ld_lld = true;
                args.elf.layout.control.ld_lld = true;
                args.elf.linking.z_flags.symbols.ld_lld = true;
            }
            return Ok(ControlFlow::Continue(args));
        }
        Ok(ControlFlow::Break(request)) => request,
        Err(_) if bald_args_parser::information::coff_version_requested(&argv, driver) => {
            bald_args_parser::information::Reply::Coff(PrintRequest::Version)
        }
        Err(error) => {
            RejectedElfInputs::version_on_error(rejected, link_banner, version);
            return Err(error);
        }
    };
    bald_args_parser::information::render_request(&argv, driver, request, linking, render).map(ControlFlow::Break)
}

/// GNU ld picks its emulation from `-m` (or LDEMULATION) before it parses
/// anything else (`get_emulation`), so an unknown one fails even a
/// `--version` probe. `ldemul_choose_mode` drops a leading "gld".
fn gnu_emulation_prescan<'a>(argv: &[&'a str], configured: Option<&'a str>) -> Result<()> {
    use scan::EmulationOption;
    let chosen = match scan::gnu_emulation_option(argv) {
        Some(EmulationOption::Named(name)) => Some(name),
        Some(EmulationOption::Missing) => bail!("-m requires an argument"),
        None => configured,
    };
    match chosen {
        Some(name) => bald_args_values::check_emulation(name.strip_prefix("gld").unwrap_or(name)).map(drop),
        None => Ok(()),
    }
}

/// lld rejects a malformed glob in any option that takes one; the matchers
/// behind these options would otherwise take it literally.
fn check_lld_globs(diagnostics: &Diagnostics, state: &ParseState<'_>) -> Result<()> {
    let check = |option: &str, pattern: &[u8], echo: bool| -> Result<()> {
        // LLD unescapes a plain name too, so it cannot end in half an escape.
        let escapes = pattern.iter().rev().take_while(|&&byte| byte == b'\\').count();
        let stray = escapes % 2 == 1 && !bald_llvm_glob::has_wildcards(pattern);
        let checked = if stray {
            Err("invalid glob pattern: stray '\\'")
        } else {
            bald_llvm_glob::normalize(pattern).map(|_| ())
        };
        checked.map_err(|error| {
            let error = error.replacen("pattern: ", "pattern, ", 1);
            let pattern = String::from_utf8_lossy(pattern);
            if echo { anyhow::anyhow!("{option}: {error}: {pattern}") } else { anyhow::anyhow!("{option}: {error}") }
        })
    };
    if let SectionOrder::ShuffleMatching(rules) = &state.elf_layout.args.section_order {
        rules.iter().try_for_each(|(glob, _)| check("--shuffle-sections=", glob.as_bytes(), true))?;
    }
    for (glob, _, _) in &state.optimization.args.remap_inputs {
        // LLD looks up a plain name as it is.
        if bald_llvm_glob::has_wildcards(glob) {
            check("--remap-inputs", glob, true)?;
        }
    }
    for (glob, _) in &state.elf_link.z.flags.dead_reloc {
        check("-z dead-reloc-in-nonalloc=", glob.as_bytes(), true)?;
    }
    for glob in &state.elf_dynamic.args.undefined_glob {
        check("--undefined-glob", glob.as_bytes(), true)?;
    }
    for glob in &state.pe.include_glob {
        check("/includeglob", glob.as_bytes(), true)?;
    }
    for glob in diagnostics.backrefs_exclude_globs() {
        check("--warn-backrefs-exclude", glob.as_bytes(), true)?;
    }
    for (glob, _) in &state.elf_layout.args.compress_rules {
        check("--compress-sections", glob.as_bytes(), false)?;
    }
    for glob in &state.diagnostics.args.why_live {
        check("--why-live", glob.as_bytes(), false)?;
    }
    Ok(())
}

struct FinalizedOptions {
    build_id: Option<bald_args_elf::BuildId>,
    separate_debug_file: Option<PathBuf>,
    time_trace: Option<PathBuf>,
}

fn finalize_state(diagnostics: &Diagnostics, state: &mut ParseState<'_>) -> Result<FinalizedOptions> {
    state.diagnostics.args.print_map = state.common.print_map;
    state.diagnostics.args.trace_symbols = std::mem::take(&mut state.elf_link.reports.traced);
    bald_args_lto::validate_elf(state)?;
    if state.common.mode.lld() || state.pe.lld_link {
        check_lld_globs(diagnostics, state)?;
    }
    let selection = std::mem::take(&mut state.elf_layout.build_id);
    let ignored_style = matches!(selection, bald_args_build_id::Selection::IgnoredStyle);
    let build_id = selection.resolve()?;
    bald_args_startup::prepend(state);
    if !state.common.args.output_explicit
        && let Some(output) = state.script.output_from_script.take()
    {
        state.common.args.output = output;
        state.common.args.output_explicit = true;
    }
    if state.common.generic_ppc
        && !state.common.mode.lld()
        && !state.common.mode.shared()
        && !state.common.mode.pie()
        && !state.common.mode.relocatable()
    {
        state.common.args.image_base.get_or_insert(0x0180_0000);
    }
    // GNU's bare-metal emulation defaults (TARGET2 as REL32, ...) are not LLD's.
    state.optimization.args.arm.bare_metal &= !state.common.mode.lld();
    if !state.common.mode.lld()
        && !state.common.mode.relocatable()
        && state.optimization.args.arm.bare_metal
        && state.script.script_sections.is_none()
    {
        state.elf_link.z.relro = false;
        if !state.elf_layout.args.section_start.iter().any(|(name, _)| name == ".stack") {
            state.elf_layout.args.section_start.push((".stack".into(), 0x80000));
        }
        state.elf_dynamic.args.defsyms.push(("_stack".into(), 0x80000));
    }
    // Event endpoints still name the source command program. INSERT can prune
    // duplicate PROVIDEs, so preserve that program before applying its ranges.
    bald_args_defsym_order::implicit::snapshot(&mut state.script.script_sections, &mut state.elf_dynamic);
    if let Some(sections) = state.script.script_sections.as_mut()
        && sections.pending_inserts
    {
        bald_script_inserts::apply(sections)?;
        sections.pending_inserts = false;
    }
    let dynamic = &mut state.elf_dynamic;
    let ordered_defsyms_only = bald_args_script::ordered_defsym_assignments(
        &mut state.script.script_sections,
        dynamic,
        state.common.mode.relocatable(),
        state.common.mode.lld(),
    )?;
    state.script.defsyms_only = bald_args_script::add_defsym_assignments(
        &mut state.script.script_sections,
        &dynamic.defsym_exprs,
        &mut dynamic.args.defsyms,
        &mut dynamic.args.defsym_aliases,
        state.common.mode.relocatable(),
        state.common.mode.lld(),
    )? || ordered_defsyms_only;
    if state.common.mode.lld() {
        state.script.defsyms_only |= promote_wrapped_definitions(
            &mut state.script.script_sections,
            &mut dynamic.args.defsyms,
            &mut dynamic.args.defsym_aliases,
            &dynamic.args.wrap,
        );
    }
    let mut sections = state.script.script_sections.as_mut();
    if let Some(script) = sections.as_deref_mut() {
        script.lld = state.common.mode.lld();
    }
    if state.common.mode.lld() {
        bald_script_wrap::roots::original_reads(
            sections.as_deref(),
            &dynamic.args.defsym_aliases,
            &dynamic.args.wrap,
            &mut dynamic.args.wrap_script_reads,
        );
        bald_script_wrap::rename_value_names(&mut dynamic.args.defsyms, &dynamic.args.wrap);
        bald_script_wrap::rename_assignments(
            sections.as_deref_mut(),
            &mut dynamic.args.defsym_aliases,
            &dynamic.args.wrap,
        );
    }
    bald_script_wrap::rename_references(sections, &mut dynamic.args.defsym_aliases, &dynamic.args.wrap);
    bald_args_script::apply_address_overrides(state);
    if ignored_style {
        diagnostics.warn(format_args!("unrecognized --build-id style ignored"));
    }
    // GNU ld checks only the final map destination, after -w and --fatal-warnings.
    if state.common.empty_map_file && !state.common.print_map && !state.common.mode.lld() && !state.common.llvm_grammar
    {
        diagnostics.warn(format_args!("no file/directory name provided for map output; ignored"));
    }
    for value in state.elf_link.ignored_z.drain(..) {
        if state.common.args.fatal_warnings && !diagnostics.silenced() {
            return Err(bald_error::invalid_invocation(format!("unsupported option: -z {value}")));
        }
        diagnostics.warn(format_args!("-z {value} ignored"));
    }
    (state.script.warnings.drain(..)).for_each(|w| diagnostics.warn(format_args!("{w}")));
    (state.optimization.args.memtag).settle(|w| diagnostics.warn(format_args!("{w}")));
    match (state.elf_link.args.orphan_handling, state.script.script_sections.as_mut()) {
        (OrphanHandling::Place, _) => {}
        (OrphanHandling::Discard, Some(sections)) if sections.insert().is_none() => {
            sections.set_discard_orphans();
        }
        _ => {}
    }
    bald_args_script::load_script_named_files(state)?;
    if !state.common.mode.lld()
        && let (Some(common), Some(maximum)) = (state.elf_link.z.flags.common_page_size, state.elf_link.z.max_page_size)
        && common > maximum
    {
        bail!("common page size ({common:#x}) > maximum page size ({maximum:#x})");
    }
    if let (order @ (SectionOrder::SortByName | SectionOrder::SortByAlignment), Some(sections)) =
        (&state.elf_layout.args.section_order, state.script.script_sections.as_mut())
    {
        bald_script_sort_section::apply(sections, *order == SectionOrder::SortByAlignment);
    }
    if state.common.mode.lld() && state.elf_link.args.orphan_handling == OrphanHandling::Discard {
        bail!("unknown --orphan-handling mode: discard");
    }
    state.finish_output_format()?;
    if state.optimization.args.oformat.is_some() {
        if !state.common.mode.lld() {
            state.elf_layout.args.gc_sections = false;
        }
        // A raw image has no loader: -pie and -shared cannot apply (gold PR
        // 21518), so keep the requested address origin while suppressing
        // ELF-only tables such as .interp and .dynamic.
        if state.common.mode.shared() || state.common.mode.pie() {
            state.common.args.image_base.get_or_insert(0);
        }
        state.common.mode.suppress_dynamic();
        state.elf_layout.static_mode = true;
        state.elf_layout.args.dynamic_linker.clear();
        state.elf_layout.args.dynamic_linker_given = false;
        state.elf_layout.args.eh_frame_hdr = false;
    }
    if !state.common.mode.lld()
        && state.optimization.args.oformat.is_none()
        && let Some(format) = &state.common.information.output_format
    {
        // GNU's CLI target replaces the script target for every ELF link.
        state.script.script_targets.clear();
        state.script.script_targets.push(format.clone());
    }
    bald_args_common::finish_library_search(&mut state.input.inputs, state.common.mode.relocatable());
    // A replacing script controls .eh_frame_hdr placement, as in GNU ld.
    if !state.elf_layout.eh_frame_hdr_explicit
        && (state.optimization.args.oformat.is_some()
            || state.script.script_sections.as_ref().is_some_and(|sc| sc.insert().is_none()))
    {
        state.elf_layout.args.eh_frame_hdr = false;
    }
    if state.common.icf == bald_args_state::IcfRequest::SafeThunks {
        if state.macho.arch.is_some_and(|arch| !arch.is_arm64()) {
            bail!("--icf=safe_thunks is only supported on arm64 targets");
        }
        state.macho.warnings.push("--icf=safe_thunks uses safe ICF without address-taken thunks".into());
    }
    if state.macho.platform.variant.is_some() && !state.common.mode.shared() && !state.macho.bundle {
        bail!("zippered output requires -dylib or -bundle");
    }
    if state.macho.bundle_loader.is_some() && !state.macho.bundle {
        bail!("-bundle_loader can only be used with MachO bundle output");
    }
    state.take_script_entry();
    if !state.elf_dynamic.version_text.is_empty() {
        state.elf_dynamic.args.version_script = Some(
            bald_args_implicit_directives::version_files(
                std::mem::take(&mut state.elf_dynamic.version_text),
                state.common.mode.lld(),
            )
            .map_err(|e| context_error_literal(e, "version script"))?,
        );
    }
    if state.elf_link.default_symver {
        let output = &state.common.args.output;
        let name = state.common.args.soname.clone().unwrap_or_else(|| {
            let base = output.file_name().unwrap_or(output.as_os_str());
            base.to_string_lossy().into_owned()
        });
        let script = state
            .elf_dynamic
            .args
            .version_script
            .take()
            .unwrap_or_else(|| bald_version_script::VersionScript::empty(state.common.mode.lld()));
        state.elf_dynamic.args.version_script = Some(script.with_default_version(&name));
    }
    if !bald_args_native::has_link_inputs(state) {
        bail!("no input files");
    }
    if state.elf_link.args.no_define_common && !state.common.mode.shared() {
        bail!("--no-define-common may not be used without -shared");
    }
    normalize_input_paths(state);
    let root = state.common.args.chroot.clone();
    // Resolve the logical trace name first so explicit and derived names
    // pass through the same output-path rebase exactly once.
    let mut time_trace = std::mem::take(&mut state.common.time_trace).into_trace(&state.common.args.output);
    bald_chroot::rebase(root.as_deref(), &mut state.common.args.output);
    if let bald_args_common::GcReport::File(path) = &mut state.elf_link.args.gc_report {
        bald_chroot::rebase(root.as_deref(), path);
    }
    for path in
        [&mut state.common.args.map_file, &mut state.common.args.dependency_file, &mut time_trace].into_iter().flatten()
    {
        bald_chroot::rebase(root.as_deref(), path);
    }
    let image = &state.common.args.output;
    if state.common.repro && state.common.args.reproduce.is_none() {
        state.common.args.reproduce = Some(bald_args_common::side_output::beside(image, ".repro.tar"));
    }
    let separate_debug_file = std::mem::take(&mut state.diagnostics.separate_debug_file)
        .into_debug(image, |path| bald_chroot::rebase(root.as_deref(), path));
    Ok(FinalizedOptions { build_id, separate_debug_file, time_trace })
}

fn finish_parse<'arg>(
    diagnostics: &Diagnostics,
    mut state: ParseState<'arg>,
    driver: bald_args_pe_gnu::ParserDriver,
    incremental: bald_args_incremental::Hints,
    rejected: Option<&mut Option<RejectedElfInputs<'arg>>>,
) -> Result<Args<'arg>> {
    let pe_gnu = driver.is_pe();
    // GNU ld's ARM emulation applies --thumb-entry last, over -e and ENTRY.
    if let Some(symbol) = state.common.args.thumb_entry.as_deref() {
        let entry = &mut state.common.args.entry;
        if entry.explicit() && entry.text() != symbol {
            diagnostics.warn(format_args!("'--thumb-entry {symbol}' is overriding '-e {}'", entry.text()));
        }
        entry.set_explicit(symbol);
    }
    if state.macho.ld64_syntax && state.diagnostics.args.save_temps {
        bail!("option -save-temps is not supported by bald: Mach-O LTO keeps no intermediate files");
    }
    if state.macho.ld64_syntax
        && let Some(option) = state.macho.balanced_order.refused()
    {
        bail!("option {option} is not supported by bald: sections are not ordered by balanced partitioning");
    }
    if state.macho.ld64_syntax
        && let Some((option, why)) = state.macho.negatable_refusals.refused()
    {
        bail!("option {option} is not supported by bald: {why}");
    }
    let warn = |warning: &str| diagnostics.warn(format_args!("{warning}"));
    bald_args_pe_compat::mingw_guard(&mut state.pe, |warning| {
        diagnostics.mingw_driver_warning(format_args!("{warning}"));
    });
    let bp = &state.optimization.args.balanced_order;
    if (bp.startup || bp.startup_compression) && bp.traces.is_none() {
        bail!("startup section ordering requires --irpgo-profile");
    }
    if bp.enabled() && !state.optimization.args.call_graph_order.is_empty() {
        bail!("balanced section ordering is incompatible with --call-graph-ordering-file");
    }
    // GNU ld's lexsup.c refuses the pair too.
    if state.elf_link.z.no_section_headers && state.common.mode.relocatable() {
        bail!("-r and -z nosectionheader may not be used together");
    }
    if state.common.mode.lld() && state.elf_link.z.no_section_headers {
        state.common.args.strip_all = true;
        state.diagnostics.args.gdb_index = false;
    }
    // The kept records would name symbols the stripped table no longer has.
    if state.common.mode.lld()
        && state.optimization.args.emit_relocs
        && state.common.args.strip_all
        && !state.common.mode.relocatable()
    {
        bail!("--strip-all and --emit-relocs may not be used together");
    }
    if state.common.mode.relocatable()
        && (state.common.mode.pie() || state.common.mode.shared())
        && bald_args_native::is_elf_lld(&state, pe_gnu)
        && bald_args_native::has_link_inputs(&state)
        && let Err(error) = bald_args_native::elf_output::resolve(&state, pe_gnu)
    {
        RejectedElfInputs::mode_error(rejected, state, pe_gnu);
        return Err(error);
    }
    if pe_gnu && !state.common.mode.lld() && !state.pe.lld_link {
        bald_args_native::elf_output::check_gnu_filtees(&state).map_err(bald_error::invalid_invocation)?;
        if state.optimization.args.big_endian == Some(true) {
            warn("could not find any targets that match endianness requirement");
        }
    }
    let left_shared_mode = state.common.mode.saw_shared() && !state.common.mode.shared();
    let plain_first = if pe_gnu || state.pe.lld_link {
        let stripped = state.common.args.strip_debug || state.common.args.strip_all;
        !state.pe.lld_link && state.pe.pdb.is_none() && !stripped
    } else {
        cfg!(unix) && !state.macho.ld64_syntax
    };
    let patchable = incremental.patchable.filter(|_| !pe_gnu);
    let hints = bald_args_incremental::Hints { plain_first, patchable, ..incremental };
    bald_args_incremental::finish(&mut state, hints);
    let FinalizedOptions { build_id, separate_debug_file, time_trace } = finalize_state(diagnostics, &mut state)?;
    state.finish_map_file();
    // GNU lang_end adds an undefined entry except for -r and implicit -shared entries.
    let elf_gnu = !state.common.mode.lld() && !pe_gnu && !state.pe.lld_link && !state.macho.ld64_syntax;
    // Without ENTRY, a replacing script looks up `start` without adding an undefined symbol.
    let fallback_entry = (state.script.script_sections.as_ref()).is_some_and(|sc| sc.insert().is_none());
    let entry_listed = state.common.args.entry.requested() || !state.common.mode.shared() && !fallback_entry;
    if elf_gnu
        && entry_listed
        && !state.common.mode.relocatable()
        && !(state.common.args.entry.explicit()
            && bald_args_elf_formats::gnu_entry_address(state.common.args.entry.text()).is_some())
    {
        let name = state.common.args.entry.as_bytes().to_vec();
        if !name.is_empty() && !state.elf_dynamic.args.undefined.iter().any(|known| known.as_bytes() == name) {
            state.elf_dynamic.args.undefined.push(name.into());
        }
    }
    let no_standard_libraries = state.common.information.no_standard_libraries;
    let standard_library_dirs = !no_standard_libraries && !state.common.mode.lld() && !pe_gnu;
    let output_kind = bald_args_native::elf_output::resolve(&state, pe_gnu)?;
    let ParseState {
        relink_ignored_args,
        input,
        common,
        elf_layout,
        elf_link,
        elf_dynamic,
        diagnostics,
        macho,
        script,
        mut pe,
        mut optimization,
        input_stack: _,
        pe_size_errors: _,
        last_wins: _,
        pe_entry: _,
        coff_limit_error: _,
    } = state;
    optimization.opt_level = Some(macho.optimize);
    let InputState { inputs, lib_dirs, as_needed, link_static, groups, lld_options, .. } = input;

    let no_section_headers = elf_link.z.no_section_headers;
    let allow_multiple_def = elf_link.z.multiple_definitions.allowed();
    // LLD's MinGW driver passes it on as -force:multiple, which warns.
    pe.force_multiple |= allow_multiple_def && matches!(driver, bald_args_pe_gnu::ParserDriver::Mingw);
    let lld = common.mode.lld();
    let aux_hash = common.aux_hash;
    let common = bald_args_common::CommonArgs {
        inputs,
        lib_dirs,
        output_name: common.args.output.clone(),
        strip_all: common.args.strip_all || no_section_headers,
        icf: common.icf.mode(),
        threads: common.threads.workers(),
        time_trace,
        shared: common.mode.shared(),
        relocatable: common.mode.relocatable(),
        allow_multiple_def,
        ..common.args
    };
    let (plugins, llvm_options) = ((elf_link.args.plugin.as_deref(), &elf_link.args.plugins[..]), &common.llvm_options);
    let plugin_opts = &elf_link.args.plugin_opts;
    bald_args_pe_compat::mingw_lto(plugins, pe_gnu, plugin_opts, llvm_options, (&mut pe, warn))?;
    pe.excluded_libraries = elf_dynamic.args.exclude_libs.clone();
    pe.no_call_graph_profile_sort = !optimization.args.call_graph_profile_sort.enabled();
    pe.call_graph_order = optimization.args.call_graph_order.clone();
    pe.call_graph_order_file = optimization.args.call_graph_order_file;
    let mut elf = build_elf_args(
        ElfBuildStates { lld, build_id, elf_layout, elf_link, elf_dynamic, diagnostics, script, optimization },
        (output_kind, left_shared_mode),
        separate_debug_file,
        aux_hash,
        (standard_library_dirs, no_standard_libraries),
        link_static,
        as_needed,
    )?;
    bald_args_ordering_fragment::apply(&mut elf)?;
    elf.linking.lld_bracket_error = groups.lld_error();
    elf.linking.lld_options = lld_options;
    if elf.linking.in_implib.is_some() && !elf.linking.cmse_implib {
        bail!("--in-implib may not be used without --cmse-implib");
    }
    if elf.linking.cmse_implib || !elf.linking.ld_lld {
        elf.linking.out_implib = pe.out_implib.clone();
    }
    Ok(Args { driver, relink_ignored_args, common, macho, pe, elf })
}

// Wrapped command definitions use the same persistent provenance as scripts.
fn promote_wrapped_definitions(
    sections: &mut Option<bald_script_sections::Sections>,
    values: &mut Vec<(String, u64)>,
    aliases: &mut Vec<(String, String)>,
    wrap: &[String],
) -> bool {
    if wrap.is_empty() || (values.is_empty() && aliases.is_empty()) {
        return false;
    }
    let wrapped: std::collections::HashSet<_> = wrap.iter().map(String::as_str).collect();
    let affected = |name: &str| {
        wrapped.contains(name)
            || name.strip_prefix("__wrap_").is_some_and(|n| wrapped.contains(n))
            || name.strip_prefix("__real_").is_some_and(|n| wrapped.contains(n))
    };
    let mut assignments = Vec::new();
    let mut append = |name: String, expr| {
        assignments.push(bald_script_expr::Assign {
            wrapped_name: None,
            id: bald_script_expr::AssignId::from_u32(0),
            name: name.into(),
            expr: bald_script_expr::Expr::CommandLine(Box::new(expr)),
            provide: false,
            hidden: false,
            overlay_boundary: false,
        });
    };
    values.retain_mut(|(name, value)| {
        if !affected(name) {
            return true;
        }
        append(std::mem::take(name), bald_script_expr::Expr::Num(*value));
        false
    });
    aliases.retain_mut(|(name, target)| {
        if !affected(name) {
            return true;
        }
        append(std::mem::take(name), bald_script_expr::Expr::Sym(std::mem::take(target).into()));
        false
    });
    bald_args_defsym_order::append_assignments(sections, assignments)
}
