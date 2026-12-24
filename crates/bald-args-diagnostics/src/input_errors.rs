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
    report: impl FnMut(&E),
) -> Option<Terminal<E>> {
    let mut errors = groups.filter_map(|group| group.err());
    Some(finish_errors(errors.next()?, errors, limit, report))
}

/// Fail if anything did, reporting each of `errors` up to `--error-limit`:
/// the last is returned, and the others are printed.
pub fn fail_on_all(errors: Vec<anyhow::Error>, diagnostics: &crate::Diagnostics) -> anyhow::Result<()> {
    let errors = errors.into_iter().map(Err::<(), _>);
    match finish(errors, diagnostics.error_limit(), |error| diagnostics.input_error(format_args!("{error:#}"))) {
        None => Ok(()),
        Some(Terminal::Error(error)) => Err(error),
        Some(Terminal::LimitAfter(_)) => anyhow::bail!(LIMIT_REACHED),
    }
}

/// With the first failure in hand there is always a terminal diagnostic.
pub fn finish_errors<E>(
    mut pending: E,
    errors: impl Iterator<Item = E>,
    mut remaining: usize,
    mut report: impl FnMut(&E),
) -> Terminal<E> {
    for next in errors {
        report(&pending);
        if remaining == 1 {
            return Terminal::LimitAfter(pending);
        }
        remaining = remaining.saturating_sub(1);
        pending = next;
    }
    Terminal::Error(pending)
}

/// LLD reports option value errors before reading inputs. A conflicting
/// output mode is diagnosed only if reading the inputs succeeded.
pub enum OptionError<E> {
    BeforeInputs(E),
    AfterInputs(E),
}

pub fn finish_rejected<E>(
    option: OptionError<E>,
    inputs: impl Iterator<Item = Result<(), E>>,
    donors: impl Iterator<Item = (usize, Result<(), E>)>,
    limit: usize,
    report: impl FnMut(&E),
) -> Terminal<E> {
    let ordered = Ordered { inputs, donors: donors.peekable(), position: 0 };
    match option {
        OptionError::BeforeInputs(error) => {
            finish_errors(error, ordered.filter_map(|result| result.err()), limit, report)
        }
        OptionError::AfterInputs(error) => finish(ordered, limit, report).unwrap_or(Terminal::Error(error)),
    }
}

/// Ordinary inputs and donors in argv order. Donor positions count the
/// ordinary inputs before them.
struct Ordered<I, D: Iterator> {
    inputs: I,
    donors: std::iter::Peekable<D>,
    position: usize,
}

impl<E, I: Iterator<Item = Result<(), E>>, D: Iterator<Item = (usize, Result<(), E>)>> Iterator for Ordered<I, D> {
    type Item = Result<(), E>;

    fn next(&mut self) -> Option<Self::Item> {
        let due = match self.donors.peek() {
            Some((at, _)) => *at <= self.position,
            None => false,
        };
        if !due && let Some(input) = self.inputs.next() {
            self.position += 1;
            return Some(input);
        }
        let (_, result) = self.donors.next()?;
        Some(result)
    }
}
