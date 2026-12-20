//! The export list rustc writes for a dylib or cdylib,
//! `{ global: NAME; ... local: *; };`, read in parallel without tokens.
//! Such a list can hold millions of names. Anything else, even a comment,
//! returns `None` and goes to the full parse, which gives the same result for
//! the shapes accepted here.
use bald_symbol_pattern::{
    Pattern,
    text::{Name, Segment, Text},
};
use rayon::prelude::*;
use std::sync::{
    Arc,
    atomic::{AtomicBool, Ordering::Relaxed},
};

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

const RUN: usize = 256 << 10;
type Globals = Vec<Pattern>;

/// Read one exact name and advance past its semicolon.
fn next_name(b: &[u8], cursor: &mut usize, end: usize, lld: bool, segment: &Arc<Segment>) -> Option<Pattern> {
    let at = skip(&b[..end], *cursor);
    if at >= end {
        return None;
    }
    let semi = at + memchr::memchr(b';', &b[at..end])?;
    let mut stop = semi;
    while stop > at && space(b[stop - 1]) {
        stop -= 1;
    }
    let name = &b[at..stop];
    // GNU skips a leading digit as an invalid character.
    if name.first().is_none_or(u8::is_ascii_digit)
        || !(mangled(name) || name.iter().all(|&byte| name_byte(byte)) && Pattern::owned_is_exact(name, lld))
    {
        return None;
    }
    *cursor = semi + 1;
    Name::from_ascii(Text::shared(segment, at, name.len())).map(Pattern::Exact)
}

/// The global and local patterns of the export list `b` spells, if it has
/// exactly that shape.
///
/// # Safety
///
/// `b` must stay valid and unchanged while `keep` is alive.
pub unsafe fn parse(b: &[u8], keep: &Arc<dyn Send + Sync>, lld: bool) -> Option<(Globals, Vec<Pattern>)> {
    let mut start = expect(b, 0, b"{")?;
    start = expect(b, start, b"global")?;
    start = expect(b, start, b":")?;
    // The tail, read backwards: `}` `;` and, optionally, `local: *;` before them.
    let back = |end: &mut usize, token: &[u8]| {
        *end = start + b[start..*end].iter().rposition(|&byte| !space(byte)).map_or(0, |last| last + 1);
        let found = b[start..*end].ends_with(token);
        found.then(|| *end -= token.len())
    };
    let mut end = b.len();
    back(&mut end, b";")?;
    back(&mut end, b"}")?;
    let body_end = end;
    let local_any = [&b";"[..], b"*", b":", b"local"].iter().all(|token| back(&mut end, token).is_some())
        && (end == start || space(b[end - 1]));
    let mut end = if local_any { end } else { body_end };
    // `::` is two colons in GNU's grammar: no label may be followed by one.
    if b.get(start) == Some(&b':') {
        return None;
    }
    // Every run must end at a semicolon. Only the final run can have
    // trailing whitespace, which is also allowed before a local clause.
    while end > start && space(b[end - 1]) {
        end -= 1;
    }
    if end <= start || b[end - 1] != b';' {
        return None;
    }
    // A caller may already be initializing a shared value. A Rayon pool
    // cannot be entered from a blocking section.
    let parts = if rayon::in_blocking_section() {
        1
    } else {
        bald_execution::parallelism().min(16).min((end - start) / RUN).max(1)
    };
    // Cut after a semicolon near each even share: never inside a pair.
    let mut cuts = vec![start];
    for part in 1..parts {
        let at = start + (end - start) * part / parts;
        let cut = memchr::memchr(b';', &b[at..end]).map_or(end, |semi| at + semi + 1);
        if cut > *cuts.last()? && cut < end {
            cuts.push(cut);
        }
    }
    cuts.push(end);
    let runs: Vec<(usize, usize)> = cuts.windows(2).map(|pair| (pair[0], pair[1])).collect();
    // SAFETY: the caller keeps `b` alive with `keep`. Each run increments
    // its own segment's reference count.
    let segment = || unsafe { Segment::new(keep.clone(), b) };
    let count = |&(from, to): &(usize, usize)| memchr::memchr_iter(b';', &b[from..to]).count();
    let globals = if runs.len() == 1 {
        let segment = segment();
        let mut globals = Vec::with_capacity(count(&runs[0]));
        while start < end {
            globals.push(next_name(b, &mut start, end, lld, &segment)?);
        }
        globals
    } else {
        let pool = bald_execution::build(rayon::ThreadPoolBuilder::new().num_threads(runs.len())).ok()?;
        #[expect(clippy::disallowed_methods, reason = "root of the private export-list pool")]
        bald_par::Par::install(&pool, |par| {
            let counts: Vec<_> = par.iter(&runs).map(count).collect();
            let mut offsets = Vec::with_capacity(counts.len() + 1);
            offsets.push(0);
            for count in counts {
                offsets.push(offsets.last().unwrap() + count);
            }
            let failed = AtomicBool::new(false);
            let jobs = par.into_iter(runs).enumerate().map(|(i, (mut at, end))| {
                let segment = segment();
                let failed = &failed;
                (offsets[i]..offsets[i + 1]).map(move |_| {
                    // Keep the exact run length on failure. The entire output
                    // is dropped before falling back to the token parser.
                    next_name(b, &mut at, end, lld, &segment).unwrap_or_else(|| {
                        failed.store(true, Relaxed);
                        at = end;
                        Pattern::Any
                    })
                })
            });
            let globals = bald_parallel_write::runs::collect(jobs, |i| offsets[i]);
            (!failed.into_inner()).then_some(globals)
        })?
    };
    Some((globals, if local_any { vec![Pattern::Any] } else { Vec::new() }))
}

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
