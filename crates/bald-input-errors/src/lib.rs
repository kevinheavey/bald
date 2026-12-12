//! Reporting every input a link could not read before failing.

use anyhow::Result;
use bald_error_core::ErrorKind;
use bald_input_expansion_group::RawGroup;
use bald_input_load::InputContext;

/// GNU ld (PR 4437) and lld name every missing or unreadable input before
/// failing: report all but the last failure here, and return that one.
#[cold]
#[inline(never)]
pub fn report(input_context: &InputContext<'_>, groups: Vec<Result<RawGroup<'_>>>) -> anyhow::Error {
    if input_context.lld() {
        use bald_args_diagnostics::input_errors::{self, Terminal};
        let fallback;
        let diagnostics = match input_context.diagnostics {
            Some(diagnostics) => diagnostics,
            None => {
                fallback = bald_args_diagnostics::Diagnostics::default();
                &fallback
            }
        };
        let terminal = input_errors::finish(groups.into_iter(), diagnostics.error_limit(), |error| {
            diagnostics.input_error(format_args!("{error:#}"));
        });
        return match terminal.expect("at least two input errors") {
            Terminal::Error(error) => error,
            Terminal::LimitAfter(last) => {
                let category = bald_error::categorize(ErrorKind::InvalidInput, last).kind();
                bald_error::message(category, input_errors::LIMIT_REACHED).into_anyhow()
            }
        };
    }
    let mut errors: Vec<anyhow::Error> = groups.into_iter().filter_map(Result::err).collect();
    let last = errors.pop().expect("at least two input errors");
    for error in errors {
        match input_context.diagnostics {
            Some(diagnostics) => diagnostics.recovered_error(format_args!("{error:#}")),
            None => eprintln!("bald: error: {error:#}"),
        }
    }
    last
}
