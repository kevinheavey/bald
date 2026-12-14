/// Preserve the original admission/error order, including state-only edits.
#[inline(always)]
pub(super) fn initial<'a>(
    enabled: bool,
    has_inputs: bool,
    empty: &'a Session,
    load: impl FnOnce() -> &'a Result<Session, String>,
) -> Result<&'a Session, String> {
    if enabled && has_inputs { load().as_ref().map_err(Clone::clone) } else { Ok(empty) }
}

/// Archive replay can admit owners after an initially empty change set.
#[inline(always)]
pub(super) fn replayed<'a>(
    enabled: bool,
    named: usize,
    initial: &'a Session,
    load: impl FnOnce() -> &'a Result<Session, String>,
) -> Result<&'a Session, String> {
    if enabled && named == 0 { load().as_ref().map_err(Clone::clone) } else { Ok(initial) }
}

#[inline(always)]
pub(super) fn finish(loaded: Option<Result<Session, String>>, empty: Session) -> Result<Option<Update>, String> {
    Ok(loaded.transpose()?.unwrap_or(empty).finish())
}
