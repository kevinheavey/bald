//! The export list rustc writes for a dylib or cdylib,
//! `{ global: NAME; ... local: *; };`, read in parallel without tokens.
//! Such a list can hold millions of names. Anything else, even a comment,
//! returns `None` and goes to the full parse, which gives the same result for
//! the shapes accepted here.
use bald_symbol_pattern::{
    Pattern,
    text::{Name, Segment, Text},
};
use rayon::iter::{
    ParallelIterator,
    plumbing::{Folder, Reducer, UnindexedConsumer},
};
use std::sync::Arc;

fn space(byte: u8) -> bool {
    matches!(byte, b' ' | b'\t' | b'\r' | b'\n')
}

/// A byte that continues a word in both grammars and keeps it literal.
fn name_byte(byte: u8) -> bool {
    byte.is_ascii() && !super::GNU_PATTERN_SPECIAL[byte as usize] && !matches!(byte, b'"' | b'*' | b'?' | b'\\' | b']')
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
#[inline(always)]
fn next_name(cursor: &mut usize, b: &[u8], semi: usize, lld: bool, segment: &Arc<Segment>) -> Option<Pattern> {
    let at = skip(b, *cursor);
    // A previous error moved the cursor to the end of the run.
    if at > semi {
        return None;
    }
    let mut stop = semi;
    while stop > at && space(b[stop - 1]) {
        stop -= 1;
    }
    let name = &b[at..stop];
    // GNU skips a leading digit as an invalid character.
    if name.first().is_none_or(u8::is_ascii_digit) {
        return None;
    }
    let exact = if let Some(exact) = Name::from_mangled(segment, at, name.len()) {
        exact
    } else if name.iter().all(|&byte| name_byte(byte)) && Pattern::owned_is_exact(name, lld) {
        Name::from_ascii(Text::shared(segment, at, name.len()))?
    } else {
        return None;
    };
    *cursor = semi + 1;
    Some(Pattern::Exact(exact))
}

/// The global and local patterns when the mapped script is an export list.
pub fn parse(script: &Segment, lld: bool) -> Option<(Globals, Vec<Pattern>)> {
    let b = script.bytes();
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
    // Use the caller alone inside an initializer or an embedded link.
    let workers = if rayon::in_blocking_section() || bald_execution::embedded() {
        1
    } else {
        bald_execution::parallelism().clamp(1, 16)
    };
    let parts = ((end - start) / RUN).clamp(1, workers);
    // Cut after a semicolon near each even share: never inside a pair.
    let mut runs = Vec::with_capacity(parts);
    let mut from = start;
    for part in 1..parts {
        let at = start + (end - start) / parts * part;
        if at < from {
            // The previous name spanned more than one share.
            continue;
        }
        let cut = at + memchr::memchr(b';', &b[at..end])? + 1;
        if cut == end {
            break;
        }
        runs.push(Run::new(from, cut));
        from = cut;
    }
    runs.push(Run::new(from, end));
    let count = |run: &mut Run| run.count = memchr::memchr_iter(b';', &b[run.start..run.end]).count();
    let (first, rest) = runs.split_first_mut()?;
    let globals = if rest.is_empty() {
        count(first);
        first.names(script, lld).collect()
    } else {
        bald_execution::threads::scope(|scope| {
            for run in rest {
                scope.spawn(move || count(run));
            }
            count(first);
        });
        Exports { script, lld, runs: &mut runs }.collect()
    };
    if runs.iter().any(|run| run.failed) {
        return None;
    }
    Some((globals, if local_any { vec![Pattern::Any] } else { Vec::new() }))
}

// A run always ends at a semicolon. The count also fixes how much of
// the caller's output vector belongs to this run.
struct Run {
    start: usize,
    end: usize,
    count: usize,
    failed: bool,
}

impl Run {
    fn new(start: usize, end: usize) -> Self {
        Self { start, end, count: 0, failed: false }
    }

    fn names(&mut self, script: &Segment, lld: bool) -> impl ExactSizeIterator<Item = Pattern> {
        let segment = Arc::new(script.clone());
        let b = &script.bytes()[..self.end];
        // Reuse a separator iterator while filling this run. Its offsets
        // are relative to the run, while names use offsets into the script.
        let start = self.start;
        let mut at = start;
        let mut ends = memchr::memchr_iter(b';', &b[start..]);
        // Inline into both collectors so each pattern can be built in place.
        (0..self.count).map(
            #[inline(always)]
            move |_| {
                // The consumer expects exactly one name per semicolon. On
                // error, pad this run and discard the whole vector at the join.
                ends.next().and_then(|semi| next_name(&mut at, b, start + semi, lld, &segment)).unwrap_or_else(|| {
                    self.failed = true;
                    at = self.end;
                    Pattern::Any
                })
            },
        )
    }
}

/// Collect directly into a single vector. Rayon's indexed consumer owns
/// the storage and drops initialized names on unwind. With at most 16 runs
/// we can drive it with scoped threads and let the caller fill the first
/// run, without building a pool for each script.
struct Exports<'a> {
    script: &'a Segment,
    lld: bool,
    runs: &'a mut [Run],
}

impl ParallelIterator for Exports<'_> {
    type Item = Pattern;

    fn opt_len(&self) -> Option<usize> {
        Some(self.runs.iter().map(|run| run.count).sum())
    }

    fn drive_unindexed<C: UnindexedConsumer<Pattern>>(self, mut consumer: C) -> C::Result {
        let mut left = self.opt_len().unwrap();
        let Self { script, lld, runs } = self;
        let fill = |run: &mut Run, part: C| part.into_folder().consume_iter(run.names(script, lld)).complete();
        let (first, rest) = runs.split_first_mut().expect("nonempty export list");
        bald_execution::threads::scope(|scope| {
            let mut jobs = Vec::with_capacity(rest.len());
            // Peel off the last run at each split, then join in input order.
            for run in rest.iter_mut().rev() {
                left -= run.count;
                let (prefix, part, reducer) = consumer.split_at(left);
                consumer = prefix;
                jobs.push((scope.spawn(move || fill(run, part)), reducer));
            }
            let mut result = fill(first, consumer);
            for (job, reducer) in jobs.into_iter().rev() {
                let right = job.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic));
                result = reducer.reduce(result, right);
            }
            result
        })
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn mangled_bytes_are_name_bytes() {
        let mut bytes = memmap2::MmapMut::map_anon(256).unwrap();
        for (slot, byte) in bytes.iter_mut().zip(0..=255u8) {
            *slot = byte;
        }
        let mapping = std::sync::Arc::new(bytes.make_read_only().unwrap());
        let segment = std::sync::Arc::new(super::Segment::new(mapping));
        for byte in 0..=255u8 {
            let mangled = super::Name::from_mangled(&segment, byte as usize, 1).is_some();
            assert_eq!(mangled, byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'$' | b'.'));
            if mangled {
                assert!(super::name_byte(byte), "{byte:#x}");
                assert!(bald_symbol_pattern::Pattern::owned_is_exact(&[byte], false));
                assert!(bald_symbol_pattern::Pattern::owned_is_exact(&[byte], true));
            }
        }
    }
}
