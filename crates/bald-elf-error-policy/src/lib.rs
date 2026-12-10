use bald_args_diagnostics::Diagnostics;
#[cold]
#[inline(never)]
pub fn report(diagnostics: Option<&Diagnostics>, lld: bool, error: anyhow::Error) -> anyhow::Result<()> {
    let Some(diagnostics) = diagnostics else {
        return Err(error);
    };
    if lld {
        diagnostics.warn(format_args!("{error}"));
    } else {
        diagnostics.recovered_error(format_args!("{error} (--noinhibit-exec: writing the output anyway)"));
    }
    Ok(())
}

/// A filter or auxiliary object needs a shared output. GNU stops at the first
/// option kind, while LLD reports both in a fixed order up to its error limit.
#[inline]
pub fn check_filtees(
    shared: bool,
    filters: &[String],
    auxiliary: &[String],
    lld_error_limit: Option<usize>,
) -> Result<(), &'static str> {
    if shared {
        return Ok(());
    }
    match (!filters.is_empty(), !auxiliary.is_empty(), lld_error_limit) {
        (false, false, _) => Ok(()),
        (true, true, Some(1)) => Err(concat!(
            "-F may not be used without -shared\n",
            "too many errors emitted, stopping now (use --error-limit=0 to see all errors)"
        )),
        (true, true, Some(_)) => Err("-F may not be used without -shared\n-f may not be used without -shared"),
        (true, _, _) => Err("-F may not be used without -shared"),
        (false, true, _) => Err("-f may not be used without -shared"),
    }
}
