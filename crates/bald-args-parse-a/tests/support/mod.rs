use bald_args_parse_a::{
    State,
    link_mode::{Route, apply, route},
};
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
    apply(
        &mut State {
            input: &mut s.input,
            formats: &mut s.script.input_format_events,
            common: &mut s.common,
            elf_layout: &mut s.elf_layout,
            elf_link: &mut s.elf_link,
            elf_dynamic: &mut s.elf_dynamic,
            diagnostics: &mut s.diagnostics,
            macho: &mut s.macho,
            dylib_versions: &mut Default::default(),
            pe_gnu: false,
        },
        mode,
        result,
    )?;
    Ok(true)
}
