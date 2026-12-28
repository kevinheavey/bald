mod compat;
mod core;
mod layout;
pub mod native;
use anyhow::{Result, bail};
use bald_args_macho::MachoArgs;
use bald_args_package_metadata::parse_package_metadata;
use bald_args_pe::PeArgs;
use bald_args_script::read_symbol_list;
use bald_args_state::{
    CommonState, DiagnosticsState, ElfDynamicState, ElfLayoutState, ElfLinkState, InputState, OptimizationState,
    ParseAction,
};
use bald_args_values::{apply_section_start, parse_hash_style, parse_unresolved, push_defsym};
pub struct State<'state, 'arg> {
    pub input: &'state mut InputState<'arg>,
    pub common: &'state mut CommonState<'arg>,
    pub diagnostics: &'state mut DiagnosticsState,
    pub elf_dynamic: &'state mut ElfDynamicState,
    pub elf_layout: &'state mut ElfLayoutState,
    pub elf_link: &'state mut ElfLinkState,
    pub macho: &'state mut MachoArgs,
    pub optimization: &'state mut OptimizationState,
    pub gnu_pe_i386: Option<bool>,
    pub pe: &'state mut PeArgs,
    pub pe_size_errors: &'state mut bald_args_state::pe_sizes::SizeErrors,
}
pub fn handle<'arg, I: Iterator<Item = &'arg str>>(
    diagnostics: &bald_args_diagnostics::Diagnostics,
    (arg, spelling): (&str, &str),
    argv: &mut I,
    mut state: State<'_, 'arg>,
) -> Result<ParseAction> {
    let action = core::handle(diagnostics, arg, argv, &mut state)?;
    if !matches!(action, ParseAction::Unrecognized) {
        return Ok(action);
    }
    if compat::handle(arg, argv, state.input, state.common.mode.lld())? {
        return Ok(ParseAction::Handled);
    }
    if layout::handle(diagnostics, arg, argv, &mut state)? {
        return Ok(ParseAction::Handled);
    }
    let lld = state.common.mode.lld() || state.pe.lld_link;
    Ok(if bald_args_parse_pe::handle((arg, spelling), argv, lld, state.gnu_pe_i386, state.pe, state.pe_size_errors)? {
        ParseAction::Handled
    } else {
        ParseAction::Unrecognized
    })
}
