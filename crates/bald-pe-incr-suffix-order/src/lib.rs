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
//! per kind of code, not a table's. Nor do MSVC's kinds of code that is not
//! COMDAT constrain each other: its CRT has funclets (`.text$x`) in every
//! program, which kept each function that outgrew its place from moving past
//! them. Any other suffix, a marker's, still does. Sections a reflow keeps in order (TLS,
//! CRT tables, recorded registries) are the caller's to leave out.

use bald_cache_codec::{Cursor, write_blob, write_u64, write_usize};
use bald_coff_types::subsection::{Namespace, SubsectionName};
use bald_coff_types::{IMAGE_SCN_CNT_CODE, IMAGE_SCN_LNK_COMDAT, section_family::is_pdata};
use rustc_hash::FxHashMap;
use std::collections::BTreeMap;
use std::ops::Bound::{Excluded, Unbounded};

/// An object's sections of one suffix: (object, start, end).
pub type Span = (u32, u64, u64);

/// One suffix of a namespace in an output section: where each object's
/// sections of it lie, as offsets.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Run {
    /// (object, start, end), by object: one at least.
    spans: Vec<Span>,
    /// The first start and the last end of `spans`.
    bounds: (u64, u64),
}

impl Run {
    /// Nothing, if there are no spans.
    fn new(spans: Vec<Span>) -> Option<Self> {
        let bounds = spans.iter().map(|&(_, start, end)| (start, end));
        let bounds = bounds.reduce(|(lo, hi), (start, end)| (lo.min(start), hi.max(end)))?;
        Some(Self { spans, bounds })
    }
}

/// The runs of a namespace in an output section, by suffix. They lie in that
/// order, but for those of `compiler_code` among themselves.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Group {
    out: u32,
    namespace: Vec<u8>,
    runs: BTreeMap<Vec<u8>, Run>,
}

/// Sorted by output section and namespace.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Runs(Vec<Group>);

/// The namespace and suffix of a contribution whose order a patch keeps.
pub fn ordered(name: &[u8], characteristics: u32) -> Option<SubsectionName<'_>> {
    let parts = SubsectionName::parse(name)?;
    let comdat_code = characteristics & IMAGE_SCN_LNK_COMDAT != 0 && characteristics & IMAGE_SCN_CNT_CODE != 0;
    (!comdat_code && !is_pdata(name)).then_some(parts)
}

// On 64-bit hosts the split fits in the padding beside the output index.
// Only the original spelling and output are needed to hash a contribution.
#[derive(Eq)]
struct Grouped<'a> {
    out: u32,
    dollar: u32,
    name: &'a [u8],
}

impl PartialEq for Grouped<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.out == other.out && self.name == other.name
    }
}

impl std::hash::Hash for Grouped<'_> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        (self.out, self.name).hash(state);
    }
}

impl<'a> Grouped<'a> {
    fn new(out: u32, name: &'a [u8], characteristics: u32) -> Option<Self> {
        let parts = ordered(name, characteristics)?;
        let dollar = u32::try_from(parts.namespace().bytes().len()).unwrap_or(u32::MAX);
        Some(Self { out, dollar, name })
    }

    /// The namespace and the suffix.
    fn split(&self) -> (&'a [u8], &'a [u8]) {
        // A COFF string table is limited to 32 bits. Preserve support for
        // larger caller-provided slices by resuming at the saturated offset.
        let mut at = self.dollar as usize;
        if self.dollar == u32::MAX {
            at += self.name[at..].iter().position(|&b| b == b'$').expect("grouped name");
        }
        (&self.name[..at], &self.name[at + 1..])
    }
}

/// The full link's contributions, gathered by output section, name and
/// object.
#[derive(Default)]
pub struct Recorder<'a>(FxHashMap<Grouped<'a>, Vec<Span>>);

impl<'a> Recorder<'a> {
    /// Note object `owner`'s contribution of `len` bytes at `off` in output
    /// `out`. An object's contributions come together.
    pub fn note(&mut self, owner: u32, out: u32, name: &'a [u8], characteristics: u32, off: u64, len: u64) {
        if let Some(grouped) = Grouped::new(out, name, characteristics) {
            widen(self.0.entry(grouped).or_default(), owner, off, off + len);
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
        let mut runs: Vec<_> = (self.0.into_iter())
            .filter_map(|(grouped, mut spans)| {
                spans.sort_unstable();
                let (namespace, suffix) = grouped.split();
                Some(((grouped.out, namespace, suffix), Run::new(spans)?))
            })
            .collect();
        runs.sort_unstable_by_key(|(order, _)| *order);
        let mut groups = Vec::new();
        for group in runs.chunk_by_mut(|(a, _), (b, _)| (a.0, a.1) == (b.0, b.1)) {
            if group.windows(2).all(|pair| pair[0].1.bounds.1 <= pair[1].1.bounds.0) {
                let (out, namespace, _) = group[0].0;
                let runs = group.iter_mut().map(|((_, _, suffix), run)| {
                    (suffix.to_vec(), Run { spans: std::mem::take(&mut run.spans), bounds: run.bounds })
                });
                groups.push(Group { out, namespace: namespace.to_vec(), runs: runs.collect() });
            }
        }
        Runs(groups)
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
pub fn begin(Runs(groups): &mut Runs, in_patch: impl Fn(u32) -> bool) {
    for group in groups {
        group.runs.retain(|_, run| {
            if !run.spans.iter().any(|s| in_patch(s.0)) {
                return true;
            }
            run.spans.retain(|s| !in_patch(s.0));
            let left = Run::new(std::mem::take(&mut run.spans));
            left.map(|left| *run = left).is_some()
        });
    }
}

#[cold]
fn order_error(name: &[u8], namespace: &[u8]) -> String {
    format!(
        "placing {} would break its suffix order among {}$ sections",
        String::from_utf8_lossy(name),
        String::from_utf8_lossy(namespace)
    )
}

/// Where the runs of `namespace` in output `out` are in `groups`, or go.
fn find(groups: &[Group], out: u32, namespace: Namespace<'_>) -> Result<usize, usize> {
    groups.binary_search_by(|g| (g.out, g.namespace.as_slice()).cmp(&(out, namespace.bytes())))
}

/// Whether `cl.exe` puts code of one kind in `.text$suffix`: functions,
/// exception funclets, and the initializers and destructors of statics.
fn compiler_code(namespace: &[u8], suffix: &[u8]) -> bool {
    let kind = suffix.split(|&b| b == b'$').next().unwrap_or_default();
    namespace == b".text" && matches!(kind, b"mn" | b"x" | b"di" | b"yd")
}

/// Whether `[start, end)` in output `out` is between the runs of the lower
/// and the higher suffixes of `namespace`.
fn between(groups: &[Group], out: u32, name: SubsectionName<'_>, start: u64, end: u64) -> bool {
    let namespace = name.namespace();
    let suffix = name.suffix().bytes();
    let Ok(at) = find(groups, out, namespace) else { return true };
    let runs = &groups[at].runs;
    let compiled = |suffix: &[u8]| compiler_code(namespace.bytes(), suffix);
    let free = compiled(suffix);
    // The nearest run that is not compiled code's lies past all beyond it.
    for (other, run) in runs.range::<[u8], _>((Unbounded, Excluded(suffix))).rev() {
        let passes = compiled(other);
        if !(free && passes) && start < run.bounds.1 {
            return false;
        }
        if !passes {
            break;
        }
    }
    for (other, run) in runs.range::<[u8], _>((Excluded(suffix), Unbounded)) {
        let passes = compiled(other);
        if !(free && passes) && end > run.bounds.0 {
            return false;
        }
        if !passes {
            break;
        }
    }
    true
}

/// Whether section `name` may take `[start, start + size)` in output `out`.
pub fn fits(Runs(groups): &Runs, out: u32, (name, characteristics): (&[u8], u32), start: u64, size: u64) -> bool {
    ordered(name, characteristics).is_none_or(|ordered| between(groups, out, ordered, start, start + size))
}

/// Check a patch's placement of object `owner`'s section `name` at
/// `[start, end)` in output `out` against the runs, and add it to its run.
pub fn place(
    Runs(groups): &mut Runs,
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
    if !between(groups, out, parts, start, end) {
        return Err(order_error(name, namespace.bytes()));
    }
    let at = find(groups, out, namespace).unwrap_or_else(|at| {
        groups.insert(at, Group { out, namespace: namespace.bytes().to_vec(), runs: BTreeMap::new() });
        at
    });
    let runs = &mut groups[at].runs;
    if let Some(run) = runs.get_mut(suffix) {
        widen(&mut run.spans, owner, start, end);
        run.bounds = (run.bounds.0.min(start), run.bounds.1.max(end));
    } else {
        runs.insert(suffix.to_vec(), Run { spans: vec![(owner, start, end)], bounds: (start, end) });
    }
    Ok(())
}

pub fn put(out: &mut Vec<u8>, Runs(groups): &Runs) {
    write_usize(out, groups.iter().map(|group| group.runs.len()).sum());
    for group in groups {
        for (suffix, run) in &group.runs {
            write_usize(out, group.out as usize);
            write_blob(out, &group.namespace);
            write_blob(out, suffix);
            write_usize(out, run.spans.len());
            for &(owner, start, end) in &run.spans {
                write_usize(out, owner as usize);
                write_u64(out, start);
                write_u64(out, end);
            }
        }
    }
}

pub fn read(c: &mut Cursor<'_>) -> Option<Runs> {
    let mut groups: Vec<Group> = Vec::new();
    // Those of the last group so far, for a map to be made of at once.
    let mut runs: Vec<(Vec<u8>, Run)> = Vec::new();
    for _ in 0..c.count::<4>()? {
        let out = u32::try_from(c.num()?).ok()?;
        let (namespace, suffix) = (c.blob()?, c.blob()?);
        let mut spans = Vec::new();
        for _ in 0..c.count::<3>()? {
            let span = (u32::try_from(c.num()?).ok()?, c.word()?, c.word()?);
            if span.1 > span.2 || spans.last().is_some_and(|old: &Span| old.0 > span.0) {
                return None;
            }
            spans.push(span);
        }
        match groups.last_mut() {
            Some(last) if (last.out, last.namespace.as_slice()) == (out, namespace) => {
                if runs.last().is_some_and(|(old, _)| old.as_slice() >= suffix) {
                    return None;
                }
            }
            Some(last) if (last.out, last.namespace.as_slice()) > (out, namespace) => return None,
            last => {
                if let Some(last) = last {
                    last.runs = std::mem::take(&mut runs).into_iter().collect();
                }
                groups.push(Group { out, namespace: namespace.to_vec(), runs: BTreeMap::new() });
            }
        }
        runs.extend(Run::new(spans).map(|run| (suffix.to_vec(), run)));
    }
    if let Some(last) = groups.last_mut() {
        last.runs = runs.into_iter().collect();
    }
    Some(Runs(groups))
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
    fn grouped_keys_preserve_spelling_hashes_and_empty_suffixes() {
        use std::hash::BuildHasher;
        let hasher = rustc_hash::FxBuildHasher;
        #[cfg(target_pointer_width = "64")]
        assert_eq!(size_of::<super::Grouped<'_>>(), size_of::<(u32, &[u8])>());
        for name in [b"".as_slice(), b".reg", b".pdata$x"] {
            assert!(super::Grouped::new(4, name, DATA).is_none());
        }
        for name in [b".reg$".as_slice(), b"$", b"$$a", b".reg$x$y"] {
            let key = super::Grouped::new(4, name, DATA).unwrap();
            assert_eq!(hasher.hash_one(&key), hasher.hash_one((4u32, name)));
            let parts = super::ordered(name, DATA).unwrap();
            assert_eq!(key.split(), (parts.namespace().bytes(), parts.suffix().bytes()));
        }
    }

    #[test]
    fn repeated_and_nested_suffixes_stay_in_the_same_table() {
        let mut recorder = Recorder::default();
        recorder.note(0, 1, b".reg$x$a", DATA, 0, 8);
        recorder.note(1, 1, b".reg$x$a", DATA, 8, 8);
        recorder.note(2, 1, b".reg$y", DATA, 32, 8);
        let mut runs = recorder.runs();
        assert_eq!(runs.0[0].runs.len(), 2);
        assert_eq!(runs.0[0].runs[b"x$a".as_slice()].spans.len(), 2);
        assert!(place(&mut runs, 3, 1, (b".reg$x$z", DATA), 40, 48).is_err());
        place(&mut runs, 3, 1, (b".reg$x$z", DATA), 16, 24).unwrap();
        assert!(super::ordered(b".pdata$x$y", DATA).is_none());
        assert!(super::ordered(b".reg$x", COMDAT_CODE).is_none());
    }

    #[test]
    fn long_nested_names_constrain_later_placements() {
        let namespace = [b'r'; 256];
        let name = |suffix: &[u8]| [namespace.as_slice(), b"$", suffix].concat();
        let (lower, upper) = (name(b"a$x"), name(b"z$x"));
        let mut recorder = Recorder::default();
        recorder.note(0, 1, &lower, DATA, 0, 8);
        recorder.note(1, 1, &upper, DATA, 32, 8);
        let mut runs = recorder.runs();

        let middle = name(b"m$x");
        assert!(place(&mut runs, 2, 1, (&middle, DATA), 40, 48).is_err());
        place(&mut runs, 2, 1, (&middle, DATA), 16, 24).unwrap();
        let later = name(b"n$x");
        assert!(place(&mut runs, 3, 1, (&later, DATA), 8, 16).is_err());
        place(&mut runs, 3, 1, (&later, DATA), 24, 32).unwrap();
    }

    #[test]
    fn a_placement_between_its_neighbours_joins_its_run() {
        let mut runs = recorded();
        assert_eq!((runs.0.len(), runs.0[0].runs.len()), (1, 3), "COMDAT code has no run");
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
    fn compiled_code_passes_other_compiled_code_but_no_marker() {
        const CODE: u32 = 0x6000_0020;
        let mut recorder = Recorder::default();
        recorder.note(0, 1, b".text$mn", CODE, 0, 8);
        recorder.note(1, 1, b".text$mn$00", CODE, 8, 8);
        recorder.note(1, 1, b".text$x", CODE, 16, 8);
        recorder.note(1, 1, b".text$yd", CODE, 24, 8);
        let mut runs = recorder.runs();
        begin(&mut runs, |owner| owner == 0);
        place(&mut runs, 0, 1, (b".text$mn", CODE), 64, 72).unwrap();
        assert!(place(&mut runs, 2, 1, (b".text$n", CODE), 72, 80).is_err(), "a marker keeps its order");

        let mut recorder = Recorder::default();
        recorder.note(0, 1, b".text$mn", CODE, 0, 8);
        recorder.note(1, 1, b".text$n", CODE, 8, 8);
        recorder.note(1, 1, b".text$x", CODE, 16, 8);
        let mut runs = recorder.runs();
        assert!(place(&mut runs, 0, 1, (b".text$mn", CODE), 64, 72).is_err(), "past a marker");
        assert!(place(&mut runs, 0, 1, (b".text$x", CODE), 4, 6).is_err(), "before a marker");
    }

    #[test]
    fn a_namespace_the_full_link_did_not_order_is_unconstrained() {
        let mut recorder = Recorder::default();
        recorder.note(0, 1, b".data$b", DATA, 0, 8);
        recorder.note(1, 1, b".data$a", DATA, 8, 8);
        assert!(recorder.runs().0.is_empty());
    }

    /// Every run of the namespace looked at for each placement.
    #[derive(Default)]
    struct Simple(Vec<(u32, &'static str, Vec<super::Span>)>);

    impl Simple {
        fn fits(&self, out: u32, name: &'static str, start: u64, end: u64) -> bool {
            let split = |name: &'static str| name.split_once('$').unwrap();
            let compiled = |(namespace, suffix): (&str, &str)| {
                namespace == ".text" && matches!(suffix.split('$').next(), Some("mn" | "x" | "di" | "yd"))
            };
            let (own, free) = (split(name), compiled(split(name)));
            self.0.iter().filter(|run| run.0 == out && split(run.1).0 == own.0).all(|run| {
                let other = split(run.1);
                free && compiled(other)
                    || run.2.iter().all(|&(_, from, to)| match other.1.cmp(own.1) {
                        std::cmp::Ordering::Less => to <= start,
                        std::cmp::Ordering::Equal => true,
                        std::cmp::Ordering::Greater => end <= from,
                    })
            })
        }

        fn note(&mut self, owner: u32, out: u32, name: &'static str, start: u64, end: u64) {
            match self.0.iter_mut().find(|run| (run.0, run.1) == (out, name)) {
                Some(run) => super::widen(&mut run.2, owner, start, end),
                None => self.0.push((out, name, vec![(owner, start, end)])),
            }
        }
    }

    #[test]
    fn placements_agree_with_a_look_at_every_run() {
        const CODE: u32 = 0x6000_0020;
        const NAMES: [&str; 16] = [
            ".text$",
            ".text$a",
            ".text$di",
            ".text$m",
            ".text$mn",
            ".text$mn$0",
            ".text$mn$1",
            ".text$n",
            ".text$w",
            ".text$x",
            ".text$x$a",
            ".text$y",
            ".text$yd",
            ".text$z",
            ".data$mn",
            ".data$x",
        ];
        let mut seed = 1u64;
        let mut random = |limit: u64| {
            seed = seed.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(0x1405_7b7e_f767_814f);
            (seed >> 33) % limit
        };
        let (mut fitted, mut refused) = (0, 0);
        for _ in 0..300 {
            // A full link in the order of the suffixes, with room between some.
            let (mut recorder, mut simple, mut at) = (Recorder::default(), Simple::default(), 100);
            for name in NAMES {
                for owner in 0..random(4) as u32 {
                    let len = random(3);
                    recorder.note(owner, 0, name.as_bytes(), CODE, at, len);
                    simple.note(owner, 0, name, at, at + len);
                    at += len + random(2) * random(40);
                }
            }
            let mut runs = recorder.runs();
            for _ in 0..4 {
                let changed = random(16) as u32;
                begin(&mut runs, |owner| changed >> owner & 1 != 0);
                simple.0.iter_mut().for_each(|run| run.2.retain(|span| changed >> span.0 & 1 == 0));
                for _ in 0..30 {
                    let (owner, out, name) = (random(4) as u32, u32::from(random(9) == 0), NAMES[random(16) as usize]);
                    let (start, len) = (random(at + 60), random(4));
                    let fits = simple.fits(out, name, start, start + len);
                    assert_eq!(super::fits(&runs, out, (name.as_bytes(), CODE), start, len), fits);
                    assert_eq!(place(&mut runs, owner, out, (name.as_bytes(), CODE), start, start + len).is_ok(), fits);
                    if fits {
                        simple.note(owner, out, name, start, start + len);
                    }
                    *if fits { &mut fitted } else { &mut refused } += 1;
                }
                let mut bytes = Vec::new();
                super::put(&mut bytes, &runs);
                runs = read(&mut bald_cache_codec::Cursor::new(&bytes)).unwrap();
            }
        }
        assert!(fitted > 5000 && refused > 5000, "{fitted} {refused}");
    }

    /// A suffix for each function, as MinGW GCC names them. A look at every one for each takes minutes.
    #[test]
    fn many_suffixes_are_laid_out_again() {
        let names: Vec<String> = (0..100_001).map(|i| format!(".data${i:06}")).collect();
        let mut recorder = Recorder::default();
        for (i, name) in names.iter().enumerate() {
            recorder.note(u32::from(i % 2 == 0), 0, name.as_bytes(), DATA, i as u64 * 8, 8);
        }
        let mut runs = recorder.runs();
        begin(&mut runs, |owner| owner == 0);
        for (i, name) in names.iter().enumerate().filter(|(i, _)| i % 2 != 0) {
            assert!(!super::fits(&runs, 0, (name.as_bytes(), DATA), i as u64 * 8 + 1, 8));
            place(&mut runs, 0, 0, (name.as_bytes(), DATA), i as u64 * 8, i as u64 * 8 + 8).unwrap();
        }
    }
}
