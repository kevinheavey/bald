//! Classify the output at a previously verified whole-string copy.
//! The caller supplies its identity and checks the live section elsewhere.

#[derive(Debug, PartialEq, Eq)]
pub enum Span {
    CheckLive,
    Inactive(usize),
    Corrupt,
}

/// A complete live prefix takes precedence. Only a strictly shorter
/// whole previous section may be consumed as inactive. Never advance on
/// a partial match or a zero-length witness.
pub fn classify(old: &[u8], current: &[u8], bytes: &[u8]) -> Span {
    if old.is_empty() || current.len() <= old.len() || bytes.starts_with(current) {
        Span::CheckLive
    } else if bytes.starts_with(old) {
        Span::Inactive(old.len())
    } else {
        Span::Corrupt
    }
}
