//! Transport for words that will pass through response expansion before parsing.
use std::ffi::OsString;
use std::path::PathBuf;

pub fn arguments(words: Vec<OsString>) -> (Vec<String>, bool) {
    super::text_with(words, tokens)
}

pub fn tokens(words: Vec<OsString>) -> Vec<String> {
    super::transport_words(words, true)
}

// NUL cannot occur in an OS argument. This prefix exists only in the
// unexpanded in-memory stream. Its suffix is the ordinary literal file token.
const PREFIX: &str = "@\0";

pub(super) fn reference(bytes: &[u8]) -> String {
    let mut word = String::from(PREFIX);
    word.push_str(&super::encode(super::FILE, bytes));
    word
}

/// Return the native response filename and the token to retain if opening it fails.
pub fn native_reference(word: &str) -> Result<Option<(PathBuf, &str)>, String> {
    let Some(literal) = word.strip_prefix(PREFIX) else { return Ok(None) };
    let payload = literal
        .strip_prefix(super::FILE)
        .and_then(|hex| hex.strip_prefix("40"))
        .ok_or("invalid native response reference")?;
    Ok(Some((super::native_path(super::payload_bytes(payload)?)?, literal)))
}
