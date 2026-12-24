//! Bounded response-file expansion relative to the recorded linker directory.
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::sync::Arc;

// Common subset of GNU and LLVM POSIX syntax. Avoid ambiguous escapes,
// empty operands, unterminated strings and embedded NULs.
fn words(bytes: &[u8]) -> Result<Vec<String>, String> {
    let text = std::str::from_utf8(bytes).map_err(|_| "expected a UTF-8 response file")?;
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
                _ => return Err("ambiguous response file escape".into()),
            },
            _ if c.is_control() => return Err("control character in response file".into()),
            _ => current.push(c),
        }
        started = true;
    }
    if quote.is_some() {
        return Err("unterminated quote in response file".into());
    }
    if started {
        words.push(current);
    }
    Ok(words)
}

pub(crate) fn expand<E: From<String>>(
    cwd: &Path,
    args: &[OsString],
    responses: &mut Vec<(PathBuf, Arc<[u8]>)>,
    mut require: impl FnMut(&Path) -> Result<Arc<[u8]>, E>,
) -> Result<Vec<String>, E> {
    // Limit both recursion and repeated expansion of a small input DAG.
    let mut budget = 8 * 1024 * 1024_usize;
    let mut result = Vec::new();
    let mut pending = Vec::new();
    for arg in args.iter().rev() {
        let word = arg.to_str().ok_or_else(|| String::from("non-UTF-8 linker argument"))?;
        pending.push((0, word.to_owned()));
    }
    while let Some((depth, word)) = pending.pop() {
        if word.is_empty() || word.contains('\0') {
            return Err(String::from("empty argument or embedded NUL").into());
        }
        let Some(filename) = word.strip_prefix('@') else {
            result.push(word);
            continue;
        };
        if filename.starts_with('@') || matches!(filename, "" | "-") || depth >= 16 {
            return Err(format!("invalid or excessively nested response file {word}").into());
        }
        // Every @ name, including one read from a subdirectory, is resolved
        // against the linker's working directory.
        let path = cwd.join(filename);
        let bytes = require(&path)?;
        budget = budget.checked_sub(bytes.len() + 1).ok_or_else(|| String::from("response expansion exceeds 8 MiB"))?;
        let nested = words(&bytes)?;
        responses.push((path, bytes));
        pending.extend(nested.into_iter().rev().map(|arg| (depth + 1, arg)));
    }
    Ok(result)
}

pub(crate) fn gnu_driver(argv: &[OsString]) -> Result<(bool, &[OsString]), String> {
    let Some((program, args)) = argv.split_first() else { return Err(String::from("missing driver")) };
    let name = Path::new(program).file_name().and_then(|v| v.to_str());
    let driver = match name {
        Some("bald" | "bald-elf") if args.first().is_some_and(|s| s == "--flavor") => {
            let driver = match args.get(1).and_then(|s| s.to_str()) {
                Some("ld.bfd") => true,
                Some("ld.lld") => false,
                _ => return Err(String::from("expected ELF driver after --flavor")),
            };
            return Ok((driver, &args[2..]));
        }
        Some("ld.bfd" | "x86_64-linux-gnu-ld.bfd") => true,
        Some("bald" | "bald-elf" | "ld" | "ld.lld" | "x86_64-linux-gnu-ld" | "x86_64-linux-gnu-ld.lld") => false,
        _ => return Err(format!("unknown linker personality {program:?}")),
    };
    Ok((driver, args))
}
