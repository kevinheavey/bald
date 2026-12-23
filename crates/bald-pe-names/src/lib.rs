pub mod chains;
pub mod names;
pub mod prefixes;

/// GNU PE diagnostics strip i386's platform prefix before demangling.
pub fn diagnostic_symbol(name: &[u8], i386: bool, demangle: bool) -> std::borrow::Cow<'_, str> {
    if !demangle {
        return String::from_utf8_lossy(name);
    }
    let abi = if i386 { name.strip_prefix(b"_").unwrap_or(name) } else { name };
    bald_demangle::gnu(abi).map(std::borrow::Cow::Owned).unwrap_or_else(|| String::from_utf8_lossy(name))
}

/// Format a failed PE symbol lookup with guidance for import address symbols.
#[cold]
pub fn undefined_symbol(name: &[u8], source: Option<&str>, i386: bool, demangle: bool) -> String {
    use std::fmt::Write as _;

    let mut message = format!("undefined symbol `{}`", diagnostic_symbol(name, i386, demangle));
    if let Some(source) = source {
        let _ = write!(message, " referenced by {source}");
    }
    if name.starts_with(b"__imp_") {
        message.push_str("\nhelp: link the import library for the DLL that provides this symbol");
    }
    message
}
