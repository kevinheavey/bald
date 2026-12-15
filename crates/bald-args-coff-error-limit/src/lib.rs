//! lld-link's `/errorlimit:`, which also sets the diagnostic limit while
//! later options are still being read.
use anyhow::Result;
use bald_args_diagnostics::Diagnostics;
use bald_args_state::{CoffLimit, ParseState};

pub fn handle(arg: &str, coff: bool, state: &mut ParseState<'_>, diagnostics: &Diagnostics) -> bool {
    let Some(operand) = CoffLimit::parse(arg) else { return false };
    let slash = arg.starts_with('/') || arg.starts_with("-?");
    if !(slash || coff || state.pe.lld_link) {
        return false;
    }
    let limit = bald_args_spelling::numbers::coff_error_limit(operand.parts().1);
    state.coff_limit_error = limit.is_none().then(|| operand.into_owned());
    state.diagnostics.args.error_limit = limit.unwrap_or(20);
    diagnostics.set_error_limit(state.diagnostics.args.error_limit);
    state.pe.lld_link |= slash;
    true
}

pub fn invalid(operand: &CoffLimit<impl AsRef<str>>, later: Result<()>) -> anyhow::Error {
    let (key, text) = operand.parts();
    match later {
        Ok(()) => anyhow::anyhow!("{key}: number expected, but got {text}"),
        Err(error) => anyhow::anyhow!("{key}: number expected, but got {text}\n{error}"),
    }
}

#[test]
fn deferred_limit_preserves_spelling_and_later_error() {
    let operand = CoffLimit::parse("-?ERRorLimit:bad:42").unwrap().into_owned();
    let error = invalid(&operand, Err(anyhow::anyhow!("later")));
    assert_eq!(error.to_string(), "-?ERRorLimit: number expected, but got bad:42\nlater");
    assert_eq!(CoffLimit::parse("/errorlimit:").unwrap().parts(), ("/errorlimit", ""));
    assert!(CoffLimit::parse("/errorlimit").is_none());
}
