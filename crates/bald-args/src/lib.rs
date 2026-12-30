mod info;
mod steps;

use anyhow::{Result, bail};
use bald_args_diagnostics::Diagnostics;
use bald_args_elf::SectionOrder;
use bald_args_native::information::{LinkParse, short_version};
use bald_args_native::rejected::RejectedElfInputs;
use bald_args_parse_macho::dylib_versions::Target;
use bald_args_pe_options::slash;
use bald_args_spelling::{names_ld_bfd, names_lld_link_or_ld64};
use bald_args_state::{ParseState, PrintRequest};
use bald_args_types::Args;
use bald_args_values::print_text;
use bald_driver_options::{Driver, scan};
use bald_error::ResultExt as _;
use bald_error_core::ErrorKind;
use bald_input_format::InputFormat;
use std::ops::ControlFlow;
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
            args.macho.lld = selected.lld_macho() && !bald_args_spelling::program::names_apple_ld(program);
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

fn finish_parse<'arg>(
    diagnostics: &Diagnostics,
    state: ParseState<'arg>,
    driver: bald_args_pe_gnu::ParserDriver,
    incremental: bald_args_incremental::Hints,
    rejected: Option<&mut Option<RejectedElfInputs<'arg>>>,
) -> Result<Args<'arg>> {
    let elf = !driver.is_pe() && !state.pe.lld_link && !state.macho.ld64_syntax;
    let gnu = elf && driver.grammar() == Driver::Gnu;
    let steps = &mut steps::Steps { diagnostics, driver, incremental, rejected };
    let grammar = bald_args_finish::Grammar { gnu, elf, pe: driver.is_pe() };
    let bald_args_finish::Finished { relink_ignored_args, common, macho, pe, elf } =
        bald_args_finish::finish(state, grammar, steps)?;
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
