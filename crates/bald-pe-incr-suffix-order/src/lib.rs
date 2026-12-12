//! The suffix order of `$`-grouped sections, kept across re-placing patches.
//!
//! A full link places the sections of one namespace (a name's part before
//! its first `$`) in each output section in order of their suffixes, and a
//! program can rely on it: start and end markers in `$a`- and `$z`-style
//! sections bracket the entries between them. A patch that moves or adds
//! such a contribution must leave it after every lower suffix and before
//! every higher one, or the image differs from a full link's in a way the
//! program sees. The full link records where each object's sections of each
//! suffix lie (a run per suffix, a span per object); a patch sets aside the
//! spans of the objects it lays out again, checks each placement against
//! the rest, and declines one that would break the order.
//!
//! COMDAT code is left out: a patch moves functions freely (a jump keeps a
//! moved function's old address), and compilers give functions one suffix
//! per kind of code, not a table's. Sections a reflow keeps in order (TLS,
//! CRT tables, recorded registries) are the caller's to leave out.

use bald_cache_codec::{Cursor, write_blob, write_u64, write_usize};
use bald_coff_types::subsection::{Namespace, SubsectionName};
use bald_coff_types::{IMAGE_SCN_CNT_CODE, IMAGE_SCN_LNK_COMDAT, section_family::is_pdata};
use rustc_hash::FxHashMap;

/// An object's sections of one suffix: (object, start, end).
pub type Span = (u32, u64, u64);

/// One suffix of a namespace in an output section: where each object's
/// sections of it lie, as offsets.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Run {
    pub out: u32,
    pub namespace: Vec<u8>,
    pub suffix: Vec<u8>,
    /// (object, start, end), by object.
    pub spans: Vec<Span>,
    /// The first start and the last end of `spans`, if any.
    bounds: Option<(u64, u64)>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Runs(Vec<Run>);
impl Run {
    fn new(out: u32, name: SubsectionName<'_>, spans: Vec<Span>) -> Self {
        Self::from_parts(out, name.namespace().bytes(), name.suffix().bytes(), spans)
    }

    fn from_parts(out: u32, namespace: &[u8], suffix: &[u8], spans: Vec<Span>) -> Self {
        let mut run = Run { out, namespace: namespace.to_vec(), suffix: suffix.to_vec(), spans, bounds: None };
        run.bound();
        run
    }

    fn bound(&mut self) {
        self.bounds = self.spans.iter().fold(None, |bounds, &(_, start, end)| {
            Some(bounds.map_or((start, end), |(lo, hi): (u64, u64)| (lo.min(start), hi.max(end))))
        });
    }

    fn order(&self) -> (u32, &[u8], &[u8]) {
        (self.out, &self.namespace, &self.suffix)
    }
}

/// The namespace and suffix of a contribution whose order a patch keeps.
pub fn ordered(name: &[u8], characteristics: u32) -> Option<SubsectionName<'_>> {
    let parts = SubsectionName::parse(name)?;
    let comdat_code = characteristics & IMAGE_SCN_LNK_COMDAT != 0 && characteristics & IMAGE_SCN_CNT_CODE != 0;
    (!comdat_code && !is_pdata(name)).then_some(parts)
}

/// The full link's contributions, gathered by output section, name and
/// object.
#[derive(Default)]
pub struct Recorder<'a>(FxHashMap<(u32, &'a [u8]), Vec<Span>>);

impl<'a> Recorder<'a> {
    /// Note object `owner`'s contribution of `len` bytes at `off` in output
    /// `out`. An object's contributions come together.
    pub fn note(&mut self, owner: u32, out: u32, name: &'a [u8], characteristics: u32, off: u64, len: u64) {
        if ordered(name, characteristics).is_some() {
            widen(self.0.entry((out, name)).or_default(), owner, off, off + len);
        }
    }

    pub fn merge(mut self, other: Self) -> Self {
        for (key, spans) in other.0 {
            self.0.entry(key).or_default().extend(spans);
        }
        self
    }

    /// The runs, sorted. A namespace the full link did not lay out in
    /// suffix order (an order file, a script) gets none: no constraint.
    pub fn runs(self) -> Runs {
        let mut runs: Vec<Run> = (self.0.into_iter())
            .map(|((out, name), mut spans)| {
                spans.sort_unstable();
                let name = SubsectionName::parse(name).expect("only grouped names are recorded");
                Run::new(out, name, spans)
            })
            .collect();
        runs.sort_unstable_by(|a, b| a.order().cmp(&b.order()));
        let mut kept = Vec::with_capacity(runs.len());
        for group in runs.chunk_by(|a, b| (a.out, &a.namespace) == (b.out, &b.namespace)) {
            if group.windows(2).all(|pair| pair[0].bounds.zip(pair[1].bounds).is_none_or(|(a, b)| a.1 <= b.0)) {
                kept.extend_from_slice(group);
            }
        }
        Runs(kept)
    }
}

/// Add `[start, end)` to `owner`'s span in `spans`, sorted by owner.
fn widen(spans: &mut Vec<Span>, owner: u32, start: u64, end: u64) {
    match spans.binary_search_by_key(&owner, |s| s.0) {
        Ok(at) => {
            let span = &mut spans[at];
            span.1 = span.1.min(start);
            span.2 = span.2.max(end);
        }
        Err(at) => spans.insert(at, (owner, start, end)),
    }
}

/// Set aside the spans of the objects a patch lays out again.
pub fn begin(Runs(runs): &mut Runs, in_patch: impl Fn(u32) -> bool) {
    for run in runs {
        if run.spans.iter().any(|s| in_patch(s.0)) {
            run.spans.retain(|s| !in_patch(s.0));
            run.bound();
        }
    }
}

/// The runs of `namespace` in output `out`: where they start in `runs`,
/// and how many there are.
fn group(runs: &[Run], out: u32, namespace: Namespace<'_>) -> (usize, usize) {
    let namespace = namespace.bytes();
    let first = runs.partition_point(|r| (r.out, r.namespace.as_slice()) < (out, namespace));
    (first, runs[first..].iter().take_while(|r| r.out == out && r.namespace == namespace).count())
}

/// Whether `[start, end)` in output `out` is between the runs of the lower
/// and the higher suffixes of `namespace`.
fn between(runs: &[Run], out: u32, name: SubsectionName<'_>, start: u64, end: u64) -> bool {
    let namespace = name.namespace();
    let suffix = name.suffix().bytes();
    let (first, count) = group(runs, out, namespace);
    let group = &runs[first..first + count];
    let below = group.iter().filter(|r| r.suffix.as_slice() < suffix).filter_map(|r| r.bounds).map(|b| b.1).max();
    let above = group.iter().filter(|r| r.suffix.as_slice() > suffix).filter_map(|r| r.bounds).map(|b| b.0).min();
    below.is_none_or(|below| start >= below) && above.is_none_or(|above| end <= above)
}

/// Whether section `name` may take `[start, start + size)` in output `out`.
pub fn fits(Runs(runs): &Runs, out: u32, (name, characteristics): (&[u8], u32), start: u64, size: u64) -> bool {
    ordered(name, characteristics).is_none_or(|ordered| between(runs, out, ordered, start, start + size))
}

/// Check a patch's placement of object `owner`'s section `name` at
/// `[start, end)` in output `out` against the runs, and add it to its run.
pub fn place(
    Runs(runs): &mut Runs,
    owner: u32,
    out: u32,
    (name, characteristics): (&[u8], u32),
    start: u64,
    end: u64,
) -> Result<(), String> {
    let Some(parts) = ordered(name, characteristics) else {
        return Ok(());
    };
    let namespace = parts.namespace();
    let suffix = parts.suffix().bytes();
    if !between(runs, out, parts, start, end) {
        return Err(format!(
            "placing {} would break its suffix order among {}$ sections",
            String::from_utf8_lossy(name),
            String::from_utf8_lossy(namespace.bytes())
        ));
    }
    let (first, count) = group(runs, out, namespace);
    let group = &runs[first..first + count];
    let at = match group.iter().position(|r| r.suffix == suffix) {
        Some(at) => first + at,
        None => {
            let at = first + group.iter().take_while(|r| r.suffix.as_slice() < suffix).count();
            runs.insert(at, Run::new(out, parts, Vec::new()));
            at
        }
    };
    let run = &mut runs[at];
    widen(&mut run.spans, owner, start, end);
    run.bounds = Some(run.bounds.map_or((start, end), |(lo, hi)| (lo.min(start), hi.max(end))));
    Ok(())
}

pub fn put(out: &mut Vec<u8>, Runs(runs): &Runs) {
    write_usize(out, runs.len());
    for run in runs {
        write_usize(out, run.out as usize);
        write_blob(out, &run.namespace);
        write_blob(out, &run.suffix);
        write_usize(out, run.spans.len());
        for &(owner, start, end) in &run.spans {
            write_usize(out, owner as usize);
            write_u64(out, start);
            write_u64(out, end);
        }
    }
}

pub fn read(c: &mut Cursor<'_>) -> Option<Runs> {
    let mut runs = Vec::new();
    for _ in 0..c.count(4)? {
        let out = u32::try_from(c.num()?).ok()?;
        let (namespace, suffix) = (c.blob()?, c.blob()?);
        let mut spans = Vec::new();
        for _ in 0..c.count(3)? {
            let span = (u32::try_from(c.num()?).ok()?, c.word()?, c.word()?);
            if span.1 > span.2 || spans.last().is_some_and(|old: &Span| old.0 > span.0) {
                return None;
            }
            spans.push(span);
        }
        let run = Run::from_parts(out, namespace, suffix, spans);
        if runs.last().is_some_and(|old: &Run| old.order() > run.order()) {
            return None;
        }
        runs.push(run);
    }
    Some(Runs(runs))
}

#[cfg(test)]
mod tests {
    use super::{Recorder, begin, place, read};

    const DATA: u32 = 0x4000_0040;
    const COMDAT_CODE: u32 = 0x6000_1020;

    fn recorded() -> super::Runs {
        let mut recorder = Recorder::default();
        recorder.note(0, 1, b".data$ra", DATA, 0, 8);
        recorder.note(1, 1, b".data$rm", DATA, 8, 8);
        recorder.note(2, 1, b".data$rm", DATA, 16, 8);
        recorder.note(3, 1, b".data$rz", DATA, 24, 8);
        recorder.note(1, 1, b".text$mn", COMDAT_CODE, 64, 8);
        recorder.runs()
    }

    #[test]
    fn repeated_and_nested_suffixes_stay_in_the_same_table() {
        let mut recorder = Recorder::default();
        recorder.note(0, 1, b".reg$x$a", DATA, 0, 8);
        recorder.note(1, 1, b".reg$x$a", DATA, 8, 8);
        recorder.note(2, 1, b".reg$y", DATA, 32, 8);
        let mut runs = recorder.runs();
        assert_eq!(runs.0.len(), 2);
        assert_eq!(runs.0[0].spans.len(), 2);
        assert!(place(&mut runs, 3, 1, (b".reg$x$z", DATA), 40, 48).is_err());
        place(&mut runs, 3, 1, (b".reg$x$z", DATA), 16, 24).unwrap();
        assert!(super::ordered(b".pdata$x$y", DATA).is_none());
        assert!(super::ordered(b".reg$x", COMDAT_CODE).is_none());
    }

    #[test]
    fn a_placement_between_its_neighbours_joins_its_run() {
        let mut runs = recorded();
        assert_eq!(runs.0.len(), 3, "COMDAT code has no run");
        begin(&mut runs, |owner| owner == 2);
        place(&mut runs, 2, 1, (b".data$rm", DATA), 16, 24).unwrap();
        assert!(place(&mut runs, 2, 1, (b".data$rm", DATA), 40, 48).is_err(), "after the end marker");
        assert!(place(&mut runs, 2, 1, (b".data$rz", DATA), 40, 48).is_ok(), "the highest suffix may move past");
        assert!(place(&mut runs, 2, 1, (b".data$rb", DATA), 48, 56).is_err(), "a new suffix after a higher one");
        assert!(place(&mut runs, 2, 1, (b".text$mn", COMDAT_CODE), 0, 4).is_ok(), "COMDAT code moves freely");
        assert!(place(&mut runs, 2, 2, (b".data$rm", DATA), 0, 8).is_ok(), "another output section");
        let mut bytes = Vec::new();
        super::put(&mut bytes, &runs);
        assert_eq!(read(&mut bald_cache_codec::Cursor::new(&bytes)), Some(runs));
    }

    #[test]
    fn an_object_laid_out_again_leaves_its_old_places() {
        let mut runs = recorded();
        // Object 1's entry is renamed into a suffix after its old one, in
        // its old slot: only the other objects' sections constrain it.
        begin(&mut runs, |owner| owner == 1);
        assert!(place(&mut runs, 1, 1, (b".data$rn", DATA), 8, 16).is_err(), "object 2's $rm follows");
        begin(&mut runs, |owner| owner == 1 || owner == 2);
        place(&mut runs, 1, 1, (b".data$rn", DATA), 8, 16).unwrap();
    }

    #[test]
    fn a_namespace_the_full_link_did_not_order_is_unconstrained() {
        let mut recorder = Recorder::default();
        recorder.note(0, 1, b".data$b", DATA, 0, 8);
        recorder.note(1, 1, b".data$a", DATA, 8, 8);
        assert!(recorder.runs().0.is_empty());
    }
}

#[cfg(kani)]
mod proofs;
