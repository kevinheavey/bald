//! Exact diagnostic payloads, used only while reporting a failed operation.
use crate::{Error, ErrorKind, categorize_anyhow};
use bald_error_core::peek;
use std::fmt;

#[derive(Debug)]
struct RawMessage {
    text: Vec<u8>,
    /// See [`settled_layout`].
    settled: bool,
}
impl fmt::Display for RawMessage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&String::from_utf8_lossy(&self.text))
    }
}
impl std::error::Error for RawMessage {}

/// Construct a diagnostic without decoding a user-supplied message operand.
#[cold]
pub fn message_bytes(kind: ErrorKind, prefix: &str, message: &[u8]) -> Error {
    raw_message(kind, prefix, message, false)
}

#[cold]
fn raw_message(kind: ErrorKind, prefix: &str, message: &[u8], settled: bool) -> Error {
    let text = [prefix.as_bytes(), message].concat();
    categorize_anyhow(kind, anyhow::Error::new(RawMessage { text, settled }))
}

/// The refusal of a layout that is otherwise complete: a failed `ASSERT`,
/// overlapping sections, a full `MEMORY` region. GNU ld carries on past these
/// and writes its dependency rule before failing, unlike after an error that
/// stops the layout.
#[cold]
pub fn settled_layout(prefix: &str, message: &[u8]) -> anyhow::Error {
    raw_message(ErrorKind::InvalidInvocation, prefix, message, true).into_anyhow()
}

/// Whether `error` came from [`settled_layout`].
#[cold]
pub fn refused_settled_layout(error: &Error) -> bool {
    peek(error).and_then(raw_in).is_some_and(|raw| raw.settled)
}

fn raw_in(source: &anyhow::Error) -> Option<&RawMessage> {
    source.chain().find_map(|cause| {
        if let Some(raw) = cause.downcast_ref::<RawMessage>() {
            Some(raw)
        } else if let Some(inner) = peek(cause) {
            raw_in(inner)
        } else if let Some(diagnostic) = cause.downcast_ref::<crate::Diagnostic>() {
            diagnostic.source.as_ref().and_then(raw_in)
        } else {
            None
        }
    })
}

fn render(error: &(dyn std::error::Error + 'static), bytes: &mut Vec<u8>) {
    if let Some(raw) = error.downcast_ref::<RawMessage>() {
        bytes.extend_from_slice(&raw.text);
    } else if let Some(inner) = peek(error) {
        render(inner.as_ref(), bytes);
    } else if let Some(diagnostic) = error.downcast_ref::<crate::Diagnostic>() {
        if let Some(source) = &diagnostic.source {
            render(source.as_ref(), bytes);
        } else {
            bytes.extend_from_slice(diagnostic.message.as_bytes());
        }
    } else {
        bytes.extend_from_slice(error.to_string().as_bytes());
        if let Some(source) = error.source() {
            bytes.extend_from_slice(b": ");
            render(source, bytes);
        }
    }
}

/// Exact CLI text for byte diagnostics, preserving ordinary context text.
/// Other errors keep the existing formatting path without allocating.
pub fn display_bytes(error: &Error) -> Option<Vec<u8>> {
    let error: &(dyn std::error::Error + 'static) = error;
    let inner = peek(error)?;
    raw_in(inner)?;
    let mut bytes = Vec::new();
    render(inner.as_ref(), &mut bytes);
    Some(bytes)
}
