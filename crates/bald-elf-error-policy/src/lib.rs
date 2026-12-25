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
        // Lines that follow the message say where the error is.
        let text = error.to_string();
        let (message, places) = text.split_at(text.find('\n').unwrap_or(text.len()));
        diagnostics.recovered_error(format_args!("{message} (--noinhibit-exec: writing the output anyway){places}"));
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

/// LLD reports every input requiring an executable stack, up to its error limit.
#[cold]
pub fn report_executable_stacks(
    names: impl Iterator<Item = String>,
    diagnostics: &Diagnostics,
    keep_output: bool,
) -> anyhow::Result<()> {
    if keep_output && diagnostics.silenced() {
        return Ok(());
    }
    let messages = names.map(|name| format!("{name}: requires an executable stack, but -z execstack is not specified"));
    let messages = messages.collect();
    if !keep_output {
        anyhow::bail!("{}", diagnostics.apply_error_limit(messages).join("\n\n"));
    }
    let messages = if diagnostics.warnings_are_errors() { diagnostics.apply_error_limit(messages) } else { messages };
    for message in messages {
        diagnostics.warn(format_args!("{message}"));
    }
    Ok(())
}
