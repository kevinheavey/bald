//! Decide which input failures are printed immediately and which one terminates an ELF LLD link.

pub const LIMIT_REACHED: &str = "too many errors emitted, stopping now (use --error-limit=0 to see all errors)";

pub enum Terminal<E> {
    Error(E),
    /// The last reported error supplies the failure category for the truncation notice.
    LimitAfter(E),
}

/// Expansion may run in parallel. Its results arrive here in argument order.
/// A finite limit gets a notice only once another actual error has been observed.
pub fn finish<T, E>(
    groups: impl Iterator<Item = Result<T, E>>,
    limit: usize,
    mut report: impl FnMut(&E),
) -> Option<Terminal<E>> {
    let mut pending = None;
    let mut remaining = limit;
    for group in groups {
        let Err(next) = group else { continue };
        if let Some(last) = pending.replace(next) {
            report(&last);
            if remaining == 1 {
                return Some(Terminal::LimitAfter(last));
            }
            remaining = remaining.saturating_sub(1);
        }
    }
    pending.map(Terminal::Error)
}

/// LLD reports option value errors before reading inputs. A conflicting
/// output mode is diagnosed only if reading the inputs succeeded.
pub enum OptionError<E> {
    BeforeInputs(E),
    AfterInputs(E),
}

pub fn finish_rejected<E>(
    option: OptionError<E>,
    mut inputs: impl Iterator<Item = Result<(), E>>,
    donors: impl Iterator<Item = (usize, Result<(), E>)>,
    limit: usize,
    report: impl FnMut(&E),
) -> Terminal<E> {
    // Donor positions count preceding ordinary inputs. Ties retain argv order.
    let mut donors = donors.peekable();
    let mut position = 0;
    let ordered = std::iter::from_fn(move || {
        if donors.peek().is_some_and(|(at, _)| *at <= position) {
            return donors.next().map(|(_, result)| result);
        }
        if let Some(input) = inputs.next() {
            position += 1;
            return Some(input);
        }
        donors.next().map(|(_, result)| result)
    });
    match option {
        OptionError::BeforeInputs(error) => {
            finish(std::iter::once(Err(error)).chain(ordered), limit, report).expect("option value error")
        }
        OptionError::AfterInputs(error) => finish(ordered, limit, report).unwrap_or(Terminal::Error(error)),
    }
}
