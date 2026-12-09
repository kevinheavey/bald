use bald_args_state::ParseState;
use bald_native_argv::PathOption;

pub fn handle<'arg, I: Iterator<Item = &'arg str>>(
    state: &mut ParseState<'_>,
    arg: &str,
    words: &mut bald_args_spelling::JoinedValues<'_, 'arg, I>,
) -> anyhow::Result<bool> {
    if state.input.push_transported_file(arg)? {
        return Ok(true);
    }
    let native = &mut state.input.native_argv;
    let (kind, value) = if let Some(kind) = PathOption::separate(arg) {
        let Some(word) = words.next() else { return Ok(false) };
        let Some(value) = native.separate_path_value(word).map_err(anyhow::Error::msg)? else {
            words.prepend(word);
            return Ok(false);
        };
        (kind, value)
    } else if let Some(option) = native.path_option(arg).map_err(anyhow::Error::msg)? {
        option
    } else {
        return Ok(false);
    };
    match kind {
        PathOption::Rpath => state.common.rpath.push(value),
        PathOption::OsoPrefix => state.macho.oso_prefix = Some(value),
        PathOption::RpathLink => state.elf_dynamic.rpath_link.push(value),
        PathOption::DefaultLibrary => state.pe.directives.push(format!("/defaultlib:{value}")),
    }
    Ok(true)
}
