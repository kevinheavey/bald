use crate::{Error, Error::Unsupported, Files};
use std::ffi::OsString;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::Arc;

// Common subset of GNU and LLVM POSIX syntax. Avoid ambiguous escapes,
// empty operands, unterminated strings and embedded NULs.
fn words(bytes: &[u8]) -> Result<Vec<String>, Error> {
    let text = std::str::from_utf8(bytes).map_err(|_| Unsupported("expected a UTF-8 response file".into()))?;
    let mut chars = text.strip_prefix('\u{feff}').unwrap_or(text).chars();
    let mut words = Vec::new();
    let mut current = String::new();
    let mut quote = None;
    let mut started = false;
    while let Some(c) = chars.next() {
        match c {
            ' ' | '\t' | '\r' | '\n' if quote.is_none() => {
                if started {
                    words.push(std::mem::take(&mut current));
                    started = false;
                }
                continue;
            }
            '\'' | '"' if quote.is_none() => quote = Some(c),
            _ if quote == Some(c) => quote = None,
            '\\' => match (quote, chars.next()) {
                (None, Some(c @ (' ' | '\t' | '"' | '\'' | '\\'))) | (Some('"'), Some(c @ ('"' | '\\'))) => {
                    current.push(c)
                }
                _ => return Err(Unsupported("ambiguous response file escape".into())),
            },
            _ if c.is_control() => return Err(Unsupported("control character in response file".into())),
            _ => current.push(c),
        }
        started = true;
    }
    if quote.is_some() {
        return Err(Unsupported("unterminated quote in response file".into()));
    }
    if started {
        words.push(current);
    }
    Ok(words)
}

pub(crate) fn expand(
    cwd: &Path,
    args: &[OsString],
    responses: &mut Vec<(PathBuf, Arc<[u8]>)>,
    files: &mut Files<impl FnMut(&Path) -> io::Result<Vec<u8>>>,
) -> Result<Vec<String>, Error> {
    // Limit both recursion and repeated expansion of a small input DAG.
    let mut budget = 8 * 1024 * 1024_usize;
    let mut result = Vec::new();
    let mut pending = Vec::new();
    for arg in args.iter().rev() {
        let word = arg.to_str().ok_or_else(|| Unsupported("non-UTF-8 linker argument".into()))?;
        pending.push((0, word.to_owned()));
    }
    while let Some((depth, word)) = pending.pop() {
        if word.is_empty() || word.contains('\0') {
            return Err(Unsupported("empty argument or embedded NUL".into()));
        }
        let Some(filename) = word.strip_prefix('@') else {
            result.push(word);
            continue;
        };
        if filename.starts_with('@') || matches!(filename, "" | "-") || depth >= 16 {
            return Err(Unsupported(format!("invalid or excessively nested response file {word}")));
        }
        // Every @ name, including one read from a subdirectory, is resolved
        // against the linker's working directory.
        let path = cwd.join(filename);
        let bytes = files.require(&path)?;
        budget = budget
            .checked_sub(bytes.len() + 1)
            .ok_or_else(|| Unsupported("response expansion exceeds 8 MiB".into()))?;
        let nested = words(&bytes)?;
        responses.push((path, bytes));
        pending.extend(nested.into_iter().rev().map(|arg| (depth + 1, arg)));
    }
    Ok(result)
}
