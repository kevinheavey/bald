//! The files a linker script given as an input names in `INPUT` and
//! `GROUP`, which the link reads as if they had been operands.

use std::io::{Read, Seek, SeekFrom};
use std::path::{Path, PathBuf};

/// Scripts larger than this are not read: a script naming its inputs is a
/// few lines, and the probe must not read a large input whole.
const MAX_SCRIPT: u64 = 1 << 20;

/// How deep scripts naming scripts are followed, which also ends a cycle.
const MAX_DEPTH: usize = 4;

/// The files `file` (at `path`, with first bytes `head`) names in its
/// `INPUT` and `GROUP` commands, `AS_NEEDED` lists included; `None` when
/// it does not look like a linker script. Libraries named by `-l` and
/// sysroot-relative `=` names are left out, as the probe reads no search
/// path. A relative name is looked up first in the script's directory and
/// then in the working directory, as LLD and GNU ld both find it there.
pub(crate) fn inputs(file: &mut (impl Read + Seek), head: &[u8], path: &Path, depth: usize) -> Option<Vec<PathBuf>> {
    // Objects and shared objects: binary heads hold a zero byte before
    // their last nonzero one, and a script never does (the zeros after it
    // are `head` past the end of a short file). Archives, thin ones
    // included, start `!<`.
    let head = &head[..head.iter().rposition(|&byte| byte != 0).map_or(0, |last| last + 1)];
    if depth >= MAX_DEPTH || head.contains(&0) || head.trim_ascii_start().is_empty() || head.starts_with(b"!<") {
        return None;
    }
    file.seek(SeekFrom::Start(0)).ok()?;
    let mut bytes = Vec::new();
    file.take(MAX_SCRIPT + 1).read_to_end(&mut bytes).ok()?;
    if bytes.len() as u64 > MAX_SCRIPT || bytes.contains(&0) {
        return None;
    }
    let directory = path.parent();
    let resolve = |name: &str| {
        let name = Path::new(name);
        let beside = directory.filter(|_| name.is_relative()).map(|directory| directory.join(name));
        beside.filter(|beside| beside.is_file()).unwrap_or_else(|| name.to_path_buf())
    };
    let tokens = tokens(&bytes);
    let mut files = Vec::new();
    let mut at = 0;
    while at < tokens.len() {
        let command = matches!(tokens[at], b"INPUT" | b"GROUP") && tokens.get(at + 1) == Some(&b"(".as_slice());
        at += 1;
        if !command {
            continue;
        }
        let mut open = 0usize;
        while let Some(&token) = tokens.get(at) {
            at += 1;
            match token {
                b"(" => open += 1,
                b")" if open <= 1 => break,
                b")" => open -= 1,
                b"," | b"AS_NEEDED" => {}
                _ => {
                    let name = token.strip_prefix(b"\"").and_then(|name| name.strip_suffix(b"\"")).unwrap_or(token);
                    let Ok(name) = std::str::from_utf8(name) else { continue };
                    if !(name.is_empty() || name.starts_with("-l") || name.starts_with('=')) {
                        files.push(resolve(name));
                    }
                }
            }
        }
    }
    Some(files)
}

/// The words, quoted names and punctuation of a script, comments skipped.
fn tokens(mut text: &[u8]) -> Vec<&[u8]> {
    const PUNCTUATION: &[u8] = b"(),;{}";
    let mut tokens = Vec::new();
    loop {
        text = text.trim_ascii_start();
        let Some(&first) = text.first() else { return tokens };
        let end = if text.starts_with(b"/*") {
            let end = memchr::memmem::find(&text[2..], b"*/").map_or(text.len(), |end| end + 4);
            text = &text[end..];
            continue;
        } else if first == b'#' {
            let end = memchr::memchr(b'\n', text).unwrap_or(text.len());
            text = &text[end..];
            continue;
        } else if first == b'"' {
            memchr::memchr(b'"', &text[1..]).map_or(text.len(), |end| end + 2)
        } else if PUNCTUATION.contains(&first) {
            1
        } else {
            text.iter().position(|byte| byte.is_ascii_whitespace() || PUNCTUATION.contains(byte)).unwrap_or(text.len())
        };
        tokens.push(&text[..end]);
        text = &text[end..];
    }
}
