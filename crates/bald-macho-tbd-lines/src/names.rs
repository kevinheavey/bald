//! Lists of names.

use crate::scan::{item, line_end, list};
use crate::{Keep, Lists};
use bald_macho_tbd_syntax::schema::SymbolKey;

/// Whether a list has `word`. Returns the start of the next line too.
pub(crate) fn has(text: &str, at: usize, word: &str) -> Option<(bool, usize)> {
    let bytes = text.as_bytes();
    let mut at = list(bytes, at)?;
    let mut found = false;
    loop {
        let piece = item(bytes, at)?;
        at = piece.next;
        if piece.start == piece.end {
            return Some((found, line_end(bytes, at)?));
        }
        found = found || &text[piece.start..piece.end] == word;
    }
}

/// Add the words of a list if they are `wanted`. Returns the start of the next line.
pub(crate) fn strings(text: &str, at: usize, wanted: bool, words: &mut Vec<String>) -> Option<usize> {
    let bytes = text.as_bytes();
    let mut at = list(bytes, at)?;
    loop {
        let piece = item(bytes, at)?;
        at = piece.next;
        if piece.start == piece.end {
            return line_end(bytes, at);
        }
        if wanted {
            words.push(text[piece.start..piece.end].to_owned());
        }
    }
}

/// Add the names of a list as they are.
pub(crate) fn symbols<K: Keep>(
    bytes: &[u8],
    at: usize,
    wanted: bool,
    keep: &K,
    lists: &mut Lists,
    kind: SymbolKey,
) -> Option<usize> {
    let mut at = list(bytes, at)?;
    loop {
        let piece = item(bytes, at)?;
        at = piece.next;
        if piece.start == piece.end {
            return line_end(bytes, at);
        }
        if wanted {
            symbol(&bytes[piece.start..piece.end], keep, lists, kind);
        }
    }
}

/// Add a name as it is.
pub(crate) fn symbol<K: Keep>(name: &[u8], keep: &K, lists: &mut Lists, kind: SymbolKey) {
    // Whether the library has weak names matters even if none is asked for.
    if matches!(kind, SymbolKey::Weak) {
        lists.weak_exports.push(name.to_vec());
    }
    if keep.keep(name) {
        if matches!(kind, SymbolKey::Tls) {
            lists.thread_local_exports.push(name.to_vec());
        }
        lists.exports.push(name.to_vec());
    }
}

/// Add the names that the Objective-C runtime has for those of a list.
pub(crate) fn runtime_names<K: Keep>(
    bytes: &[u8],
    at: usize,
    wanted: bool,
    keep: &K,
    exports: &mut Vec<Vec<u8>>,
    kind: SymbolKey,
    version: u32,
) -> Option<usize> {
    let mut at = list(bytes, at)?;
    let wanted = wanted && keep.runtime();
    loop {
        let piece = item(bytes, at)?;
        at = piece.next;
        if piece.start == piece.end {
            return line_end(bytes, at);
        }
        if wanted {
            // The first versions write the underscore of C names too.
            let start = if version <= 2 && bytes[piece.start] == b'_' { piece.start + 1 } else { piece.start };
            let name = &bytes[start..piece.end];
            match kind {
                SymbolKey::Classes => {
                    runtime_name(b"_OBJC_CLASS_$_", name, keep, exports);
                    runtime_name(b"_OBJC_METACLASS_$_", name, keep, exports);
                }
                SymbolKey::Eh => runtime_name(b"_OBJC_EHTYPE_$_", name, keep, exports),
                _ => runtime_name(b"_OBJC_IVAR_$_", name, keep, exports),
            }
        }
    }
}

/// Add a name of the Objective-C runtime.
pub(crate) fn runtime_name<K: Keep>(prefix: &[u8], name: &[u8], keep: &K, exports: &mut Vec<Vec<u8>>) {
    let mut whole = Vec::with_capacity(prefix.len() + name.len());
    whole.extend_from_slice(prefix);
    whole.extend_from_slice(name);
    if keep.keep(&whole) {
        exports.push(whole);
    }
}
