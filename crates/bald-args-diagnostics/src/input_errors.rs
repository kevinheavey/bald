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
    let mut errors = groups.filter_map(Result::err);
    let mut pending = errors.next()?;
    let mut remaining = limit;
    for next in errors {
        report(&pending);
        if remaining == 1 {
            return Some(Terminal::LimitAfter(pending));
        }
        remaining = remaining.saturating_sub(1);
        pending = next;
    }
    Some(Terminal::Error(pending))
}
