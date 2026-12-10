use bald_args_parse_a::{State, link_mode::apply};
use bald_args_state::ParseState;

pub fn dispatch(s: &mut ParseState<'_>, flag: &str) -> Result<bool, &'static str> {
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
        flag,
    )
}
