use bald_args_plain::link_mode::{Route, apply, route};
use bald_args_state::ParseState;

pub fn dispatch(s: &mut ParseState<'_>, flag: &str) -> Result<bool, &'static str> {
    let Some(Route::Switch(mode, result)) = route(
        &mut s.common.mode,
        flag,
        &mut std::iter::empty(),
        s.common.llvm_grammar,
        s.macho.ld64_syntax,
        s.macho.output_option.is_some(),
    ) else {
        return Ok(false);
    };
    apply(false, &mut s.input, &mut s.common, &mut s.elf_layout, &mut s.elf_link, &mut s.macho, mode, result)?;
    Ok(true)
}
