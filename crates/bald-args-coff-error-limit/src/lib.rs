//! lld-link's `/errorlimit:`, which also sets the diagnostic limit while
//! later options are still being read.
use anyhow::Result;
use bald_args_diagnostics::Diagnostics;
use bald_args_state::ParseState;

pub fn operand(arg: &str) -> Option<&str> {
    let name = arg.strip_prefix(['/', '-'])?;
    let name = name.strip_prefix('?').unwrap_or(name);
    let key = "errorlimit:";
    name.get(..key.len()).filter(|head| head.eq_ignore_ascii_case(key)).map(|_| &name[key.len()..])
}

pub fn handle(arg: &str, coff: bool, state: &mut ParseState<'_>, diagnostics: &Diagnostics) -> bool {
    let Some(text) = operand(arg) else { return false };
    let slash = arg.starts_with('/') || arg.starts_with("-?");
    if !(slash || coff || state.pe.lld_link) {
        return false;
    }
    let limit = bald_args_spelling::numbers::coff_error_limit(text);
    state.coff_limit_error = limit.is_none().then(|| arg.into());
    state.diagnostics.args.error_limit = limit.unwrap_or(20);
    diagnostics.set_error_limit(state.diagnostics.args.error_limit);
    state.pe.lld_link |= slash;
    true
}

pub fn invalid(arg: &str, later: Result<()>) -> anyhow::Error {
    let (key, text) = arg.split_once(':').expect("joined COFF error limit");
    match later {
        Ok(()) => anyhow::anyhow!("{key}: number expected, but got {text}"),
        Err(error) => anyhow::anyhow!("{key}: number expected, but got {text}\n{error}"),
    }
}
