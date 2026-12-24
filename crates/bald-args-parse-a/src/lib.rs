mod driver;
mod elf;
mod reporting;
pub mod unresolved_action;
use anyhow::{Result, bail};
use bald_args_common::{Input, InputKind};
use bald_args_elf::SectionOrder;
use bald_args_macho::MachoArgs;
use bald_args_script::{load_dynamic_list, load_version_script};
use bald_args_state::{
    CommonState, DiagnosticsState, ElfDynamicState, ElfLayoutState, ElfLinkState, InputState, OptimizationState,
    ParseAction, SavedInputState,
};
use bald_args_values::{
    apply_section_start, check_input_format, parse_compress_rule, parse_orphan_handling, parse_section_address,
    parse_u64, parse_unresolved,
};
use std::path::PathBuf;
pub struct State<'state, 'arg> {
    pub input: &'state mut InputState<'arg>,
    pub input_stack: &'state mut Vec<SavedInputState>,
    pub formats: &'state mut Vec<(usize, bool)>,
    pub common: &'state mut CommonState<'arg>,
    pub elf_layout: &'state mut ElfLayoutState,
    pub elf_link: &'state mut ElfLinkState,
    pub elf_dynamic: &'state mut ElfDynamicState,
    pub diagnostics: &'state mut DiagnosticsState,
    pub macho: &'state mut MachoArgs,
    pub optimization: &'state mut OptimizationState,
    pub dylib_versions: &'state mut bald_args_parse_macho::dylib_versions::DylibVersions<'arg>,
    pub pe_gnu: bool,
}

/// The native driver takes every format's options, but mold and gold, whose
/// names also select it, link only ELF and refuse Mach-O's.
fn takes_macho_options(common: &CommonState<'_>, macho: &MachoArgs) -> bool {
    macho.ld64_syntax || common.cross_driver_options && !common.gold_or_mold
}

pub fn handle<'arg, I: Iterator<Item = &'arg str>>(
    diagnostics: &bald_args_diagnostics::Diagnostics,
    arg: &str,
    argv: &mut bald_args_spelling::JoinedValues<'_, 'arg, I>,
    mut state: State<'_, 'arg>,
) -> Result<ParseAction> {
    if matches!(arg, "--help-all" | "--help-hidden") {
        return Ok(ParseAction::Print(bald_args_state::PrintRequest::DetailedHelp));
    }
    // Parse ld64 options before the generic prefixes that could also claim them.
    if takes_macho_options(state.common, state.macho)
        && (state.dylib_versions.take_option(arg, argv)
            || bald_args_parse_macho::handle(
                arg,
                argv,
                bald_args_parse_macho::State {
                    common: &mut *state.common,
                    elf_link: &mut *state.elf_link,
                    macho: &mut *state.macho,
                },
            )?)
    {
        return Ok(ParseAction::Handled);
    }
    if unresolved_action::apply(state.common, state.elf_link, diagnostics, state.macho.ld64_syntax, arg) {
        return Ok(ParseAction::Handled);
    }
    let action = driver::handle(arg, argv, &mut state)?;
    if !matches!(action, ParseAction::Unrecognized) {
        return Ok(action);
    }
    if elf::handle(
        arg,
        argv,
        elf::State {
            common: &mut *state.common,
            lib_dirs: &state.input.lib_dirs,
            diagnostics: &mut *state.diagnostics,
            elf_dynamic: &mut *state.elf_dynamic,
            elf_layout: &mut *state.elf_layout,
            elf_link: &mut *state.elf_link,
            pe_gnu: state.pe_gnu,
        },
    )? {
        return Ok(ParseAction::Handled);
    }
    Ok(
        if reporting::handle(
            diagnostics,
            arg,
            argv,
            reporting::State {
                input: &mut *state.input,
                common: &mut *state.common,
                diagnostics: &mut *state.diagnostics,
                elf_layout: &mut *state.elf_layout,
            },
        )? {
            ParseAction::Handled
        } else {
            ParseAction::Unrecognized
        },
    )
}
