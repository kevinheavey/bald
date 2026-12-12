//! The export list rustc writes for a dylib or cdylib,
//! `{ global: NAME; ... local: *; };`, read in parallel without tokens.
//! Such a list can hold millions of names. Anything else, even a comment,
//! returns `None` and goes to the full parse, which gives the same result for
//! the shapes accepted here.
use bald_symbol_pattern::{
    Pattern,
    text::{Name, Segment, Text},
};
use std::mem::MaybeUninit;
use std::sync::Arc;

fn space(byte: u8) -> bool {
    matches!(byte, b' ' | b'\t' | b'\r' | b'\n')
}

/// A byte that continues a word in both grammars and keeps it literal.
fn name_byte(byte: u8) -> bool {
    byte.is_ascii() && !super::GNU_PATTERN_SPECIAL[byte as usize] && !matches!(byte, b'"' | b'*' | b'?' | b'\\' | b']')
}

/// Whether every byte of `name` is one mangled names use, each a
/// [`name_byte`]; checked without branches so that it vectorizes.
fn mangled(name: &[u8]) -> bool {
    name.iter().fold(true, |all, &byte| {
        let letter = (byte | 0x20).wrapping_sub(b'a') < 26;
        all & (letter | (byte.wrapping_sub(b'0') < 10) | (byte == b'_') | (byte == b'$') | (byte == b'.'))
    })
}

/// `b[at..]` after any whitespace.
fn skip(b: &[u8], mut at: usize) -> usize {
    while at < b.len() && space(b[at]) {
        at += 1;
    }
    at
}

/// After whitespace, `token` at `at`: the position after it.
fn expect(b: &[u8], at: usize, token: &[u8]) -> Option<usize> {
    let at = skip(b, at);
    b[at..].starts_with(token).then_some(at + token.len())
}

/// `work` over `items`, each on its own scoped thread but the first, which
/// the caller runs.
fn each_on_thread<I: Send, T: Send>(items: Vec<I>, work: impl Fn(I) -> T + Sync) -> Vec<Option<T>> {
    std::thread::scope(|scope| {
        let mut items = items.into_iter();
        let first = items.next();
        let others: Vec<_> = items.map(|item| scope.spawn(|| work(item))).collect();
        let first = first.map(&work);
        first.into_iter().map(Some).chain(others.into_iter().map(|thread| thread.join().ok())).collect()
    })
}

const RUN: usize = 256 << 10;
type Globals = Vec<Pattern>;
include!("export_list/runs.rs");

#[cfg(kani)]
mod proofs;

#[cfg(test)]
mod tests {
    #[test]
    fn mangled_bytes_are_name_bytes() {
        for byte in 0..=255u8 {
            if super::mangled(&[byte]) {
                assert!(super::name_byte(byte), "{byte:#x}");
                assert!(bald_symbol_pattern::Pattern::owned_is_exact(&[byte], false));
                assert!(bald_symbol_pattern::Pattern::owned_is_exact(&[byte], true));
            }
        }
    }
}
