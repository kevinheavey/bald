//! lld-link's `/errorlimit:`, which also sets the diagnostic limit while
//! later options are still being read.
use anyhow::Result;
use bald_args_diagnostics::Diagnostics;
use bald_args_state::{CoffLimit, ParseState};

struct Setting<'a> {
    limit: usize,
    pending: Option<CoffLimit<&'a str>>,
    lld_link: bool,
}

fn setting(arg: &str, coff: bool, lld_link: bool) -> Option<Setting<'_>> {
    let operand = CoffLimit::parse(arg)?;
    let slash = arg.starts_with('/') || arg.starts_with("-?");
    if !(slash || coff || lld_link) {
        return None;
    }
    let limit = bald_args_spelling::numbers::coff_error_limit(operand.parts().1);
    Some(Setting {
        limit: limit.unwrap_or(20),
        pending: limit.is_none().then_some(operand),
        lld_link: lld_link || slash,
    })
}

/// A COFF information request validates only the last visible limit.
/// Apply the same numeric rules as the parser without changing live diagnostics.
pub fn pending_for_reply(last: Option<&str>) -> Option<CoffLimit<&str>> {
    setting(last?, true, false)?.pending
}

pub fn handle(arg: &str, coff: bool, state: &mut ParseState<'_>, diagnostics: &Diagnostics) -> bool {
    let Some(update) = setting(arg, coff, state.pe.lld_link) else { return false };
    state.coff_limit_error = update.pending.map(CoffLimit::into_owned);
    state.diagnostics.args.error_limit = update.limit;
    diagnostics.set_error_limit(update.limit);
    state.pe.lld_link = update.lld_link;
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

#[cfg(test)]
mod tests {
    use super::{CoffLimit, Diagnostics, ParseState, handle, setting};

    #[test]
    fn decimal_bounds_and_original_spelling() {
        for (text, expected) in [
            ("-2147483648", Some(i32::MIN as usize)),
            ("-2147483649", None),
            ("2147483647", Some(i32::MAX as usize)),
            ("2147483648", None),
            ("-9223372036854775808", None),
            ("9223372036854775808", None),
            ("18446744073709551616", None),
            ("-1", Some(usize::MAX)),
            ("-0", Some(0)),
            ("009", Some(9)),
            ("+1", None),
            ("0x20", None),
            ("1:2", None),
            (" 1", None),
            ("", None),
            ("é", None),
        ] {
            let word = format!("-?ERRorLimit:{text}");
            let update = setting(&word, false, false).unwrap();
            assert!(update.lld_link);
            assert_eq!(update.limit, expected.unwrap_or(20));
            assert_eq!(
                update.pending.as_ref().map(CoffLimit::parts),
                expected.is_none().then_some(("-?ERRorLimit", text))
            );
        }
        for word in ["-errorlimitÅ:4", "/errorlimit", "/??errorlimit:1", "--errorlimit:1", "errorlimit:2"] {
            assert!(setting(word, true, true).is_none());
        }
    }

    #[test]
    fn only_claimed_words_update_the_live_and_deferred_limits() {
        let diagnostics = Diagnostics::default();
        let mut state = ParseState::default();
        assert!(!handle("-errorlimit:1", false, &mut state, &diagnostics));
        assert!(handle("-errorlimit:1", true, &mut state, &diagnostics));
        assert!(!state.pe.lld_link);
        assert_eq!(diagnostics.error_limit(), 1);
        assert!(handle("/?ERrorLimit:bad:2", false, &mut state, &diagnostics));
        assert!(state.pe.lld_link);
        assert_eq!(diagnostics.error_limit(), 20);
        assert!(!handle("/errorlimit", false, &mut state, &diagnostics));
        assert_eq!(state.coff_limit_error.as_ref().unwrap().parts(), ("/?ERrorLimit", "bad:2"));
        assert!(handle("-errorlimit:0", false, &mut state, &diagnostics));
        assert!(state.coff_limit_error.is_none());
        assert_eq!(state.diagnostics.args.error_limit, 0);
        assert_eq!(diagnostics.error_limit(), 0);
    }
}
