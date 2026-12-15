//! Reporting every input a link could not read before failing.

use anyhow::Result;
use bald_error_core::ErrorKind;
use bald_input_expansion_group::RawGroup;
use bald_input_load::InputContext;

/// GNU ld (PR 4437) and lld name every missing or unreadable input before
/// failing: report all but the last failure here, and return that one.
#[cold]
#[inline(never)]
pub fn report<'link>(
    input_context: &InputContext<'_>,
    first: anyhow::Error,
    remaining: impl Iterator<Item = Result<RawGroup<'link>>>,
) -> anyhow::Error {
    let errors = remaining.filter_map(Result::err);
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
        let terminal = input_errors::finish_errors(first, errors, diagnostics.error_limit(), |error| {
            diagnostics.input_error(format_args!("{error:#}"));
        });
        return match terminal {
            Terminal::Error(error) => error,
            Terminal::LimitAfter(last) => {
                let category = bald_error::categorize(ErrorKind::InvalidInput, last).kind();
                bald_error::message(category, input_errors::LIMIT_REACHED).into_anyhow()
            }
        };
    }
    errors.fold(first, |error, next| {
        match input_context.diagnostics {
            Some(diagnostics) => diagnostics.recovered_error(format_args!("{error:#}")),
            None => eprintln!("bald: error: {error:#}"),
        }
        next
    })
}
