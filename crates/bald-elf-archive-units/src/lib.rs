use bald_input_cache_format::Loaded;
use rustc_hash::FxHashMap;

/// The cached keys of an archive's members, which rustc renames on every
/// rebuild: a member is its codegen unit.
pub struct RecordedKeys<'a, 'b> {
    loaded: &'b Loaded<'a>,
    archive: &'b str,
    units: bald_par::Once<FxHashMap<String, Option<String>>>,
}

impl<'a, 'b> RecordedKeys<'a, 'b> {
    pub fn new(loaded: &'b Loaded<'a>, archive: &'b str) -> Self {
        Self { loaded, archive, units: bald_par::Once::new() }
    }

    /// The cached key of member key `key` (`archive(member)`), if the cache
    /// recorded that member under this or an earlier session's name.
    pub fn get(&self, key: &str) -> Option<String> {
        if self.loaded.index.contains_key(key.as_bytes()) {
            return Some(key.to_owned());
        }
        let units = (self.units).get_or_init(|| recorded_units(self.loaded, self.archive));
        units.get(&*unit_key(key))?.clone()
    }
}

/// `key` (`archive(member)`) with its member's codegen unit name.
fn unit_key(key: &str) -> std::borrow::Cow<'_, str> {
    match key.strip_suffix(')') {
        Some(head) => match bald_rustc_unit_name::unit_name(head) {
            std::borrow::Cow::Owned(unit) => format!("{unit})").into(),
            std::borrow::Cow::Borrowed(_) => key.into(),
        },
        None => key.into(),
    }
}

/// The recorded member keys of `archive` by unit key; `None` where two
/// recorded members share a unit.
fn recorded_units(loaded: &Loaded<'_>, archive: &str) -> FxHashMap<String, Option<String>> {
    let mut units = FxHashMap::default();
    for key in loaded.index.keys() {
        let Some(key) = std::str::from_utf8(key)
            .ok()
            .filter(|key| key.strip_prefix(archive).is_some_and(|rest| rest.starts_with('(') && rest.ends_with(')')))
        else {
            continue;
        };
        units.entry(unit_key(key).into_owned()).and_modify(|seen| *seen = None).or_insert_with(|| Some(key.to_owned()));
    }
    units
}

/// Every archive's recorded member keys by unit key, grouped in one pass over
/// the cache's index: for looking up the members of many archives.
///
/// The pass only groups keys by archive. A Rust link records every member
/// of every library (81,000 for Bald's own debug build), and a rebuild looks
/// up the members of the few libraries it rebuilt: reading each key's unit
/// name and copying it took 20-40 ms a link. An archive's units are read
/// when it is first looked up.
pub struct AllRecordedKeys<'a, 'b> {
    loaded: &'b Loaded<'a>,
    groups: Groups<'b>,
}

/// Keys grouped by the archive their member keys name.
struct Groups<'b> {
    archives: FxHashMap<&'b [u8], Archive<'b>>,
    /// The keys that name no archive member, each with its place in the
    /// keys' order.
    others: Vec<(usize, &'b [u8])>,
}

/// An archive's recorded member keys, each with its place in the index's
/// order, and once looked up, its units.
struct Archive<'b> {
    keys: Vec<(usize, &'b [u8])>,
    units: bald_par::Once<FxHashMap<String, Option<String>>>,
}

impl Archive<'_> {
    fn units(&self) -> &FxHashMap<String, Option<String>> {
        self.units.get_or_init(|| {
            let mut units = FxHashMap::default();
            for key in self.keys.iter().filter_map(|(_, key)| std::str::from_utf8(key).ok()) {
                units
                    .entry(unit_key(key).into_owned())
                    .and_modify(|seen| *seen = None)
                    .or_insert_with(|| Some(key.to_owned()));
            }
            units
        })
    }
}

/// The archive of member key `archive(member)`: all before the last `(`.
fn archive_of(key: &[u8]) -> Option<&[u8]> {
    let head = key.strip_suffix(b")")?;
    Some(&head[..head.iter().rposition(|&byte| byte == b'(')?])
}

impl<'b> Groups<'b> {
    fn new(par: &bald_par::Par, keys: impl Iterator<Item = &'b [u8]>) -> Self {
        type Part<'b> = (FxHashMap<&'b [u8], Vec<(usize, &'b [u8])>>, Vec<(usize, &'b [u8])>);
        const PIECE: usize = 4096;
        let keys: Vec<&'b [u8]> = keys.collect();
        // Grouped a piece at a time, on every core of a link's pool (75,000
        // keys, in the index's own order, took one thread 7 ms), then merged
        // piece by piece: each archive's keys stay in order.
        let part = |(piece, keys): (usize, &[&'b [u8]])| -> Part<'b> {
            let (mut archives, mut others): Part<'b> = Default::default();
            for (order, &key) in (piece * PIECE..).zip(keys) {
                match archive_of(key) {
                    Some(archive) => archives.entry(archive).or_default().push((order, key)),
                    None => others.push((order, key)),
                }
            }
            (archives, others)
        };
        let parts: Vec<Part<'b>> = if rayon::current_thread_index().is_some() && keys.len() > PIECE {
            use rayon::prelude::{IndexedParallelIterator as _, ParallelIterator as _};
            par.chunks(&keys, PIECE).enumerate().map(part).collect()
        } else {
            keys.chunks(PIECE).enumerate().map(part).collect()
        };
        let mut archives: FxHashMap<&'b [u8], Archive<'b>> = FxHashMap::default();
        let mut others = Vec::new();
        for (grouped, other) in parts {
            for (archive, keys) in grouped {
                let new = || Archive { keys: Vec::new(), units: bald_par::Once::new() };
                archives.entry(archive).or_insert_with(new).keys.extend(keys);
            }
            others.extend(other);
        }
        Self { archives, others }
    }

    /// All keys beginning with `archive(`, in their original order.
    fn in_archive(&self, archive: &str) -> Vec<&'b str> {
        // A member key that begins so is one of `archive`'s, or of an
        // archive whose name begins so (its member's name holds a `(`).
        let prefix = format!("{archive}(");
        let named = |name: &[u8]| name == archive.as_bytes() || name.starts_with(prefix.as_bytes());
        let grouped = self.archives.iter().filter(|(name, _)| named(name)).flat_map(|(_, group)| &group.keys);
        let keys =
            grouped.chain(&self.others).filter_map(|&(order, key)| Some((order, std::str::from_utf8(key).ok()?)));
        let mut found: Vec<_> = keys.filter(|&(_, key)| key.starts_with(&prefix)).collect();
        found.sort_unstable_by_key(|&(order, _)| order);
        found.into_iter().map(|(_, key)| key).collect()
    }
}

impl<'a, 'b> AllRecordedKeys<'a, 'b> {
    pub fn new(loaded: &'b Loaded<'a>) -> Self {
        Self { loaded, groups: bald_par::temp_root(|par| Groups::new(par, loaded.index.keys().copied())) }
    }

    /// All keys beginning with `archive(`, in their original cache order.
    /// Keep ambiguous units and literal parentheses, as a full index scan does.
    pub fn in_archive(&self, archive: &str) -> Vec<&'b str> {
        self.groups.in_archive(archive)
    }

    /// As [`RecordedKeys::get`], for a member key `archive(member)`.
    pub fn get(&self, key: &str) -> Option<String> {
        if self.loaded.index.contains_key(key.as_bytes()) {
            return Some(key.to_owned());
        }
        let archive = archive_of(key.as_bytes())?;
        self.groups.archives.get(archive)?.units().get(&*unit_key(key))?.clone()
    }
}

#[test]
fn archive_prefix_queries_preserve_cache_order_and_literal_names() {
    let original = [
        "lib.a(z.o)",
        "lib.a(a.o)",
        "lib.a(a(extra).o)",
        "lib.a-extra(x.o)",
        "lib(a).a(z.o)",
        "lib.a(unterminated",
        "lib.a(a.o)",
        "lib.a",
    ];
    let groups = bald_test_support_par::par(|par| Groups::new(par, original.iter().map(|key| key.as_bytes())));
    let in_archive = |archive| groups.in_archive(archive);
    assert_eq!(in_archive("lib.a"), vec![original[0], original[1], original[2], original[5], original[6]]);
    assert_eq!(in_archive("lib(a).a"), vec![original[4]]);
    assert_eq!(in_archive("lib.a(a"), vec![original[2]]);
    assert_eq!(in_archive("lib"), vec![original[4]]);
    assert!(in_archive("absent.a").is_empty());
    // Units are read per archive: two archives' members of one unit name
    // are told apart, and a unit two members share tells neither.
    let rustc = [
        "a.rlib(c-1.unit.aaaaaaa.rcgu.o)",
        "b.rlib(c-1.unit.aaaaaaa.rcgu.o)",
        "b.rlib(c-1.two.aaaaaaa.rcgu.o)",
        "b.rlib(c-1.two.bbbbbbb.rcgu.o)",
    ];
    let groups = bald_test_support_par::par(|par| Groups::new(par, rustc.iter().map(|key| key.as_bytes())));
    let unit = |archive: &[u8], key: &str| groups.archives.get(archive)?.units().get(&*unit_key(key))?.clone();
    assert_eq!(unit(b"a.rlib", "a.rlib(c-1.unit.ccccccc.rcgu.o)").as_deref(), Some(rustc[0]));
    assert_eq!(unit(b"b.rlib", "b.rlib(c-1.unit.ccccccc.rcgu.o)").as_deref(), Some(rustc[1]));
    assert_eq!(unit(b"b.rlib", "b.rlib(c-1.two.ccccccc.rcgu.o)"), None);
}

#[test]
fn a_member_key_is_split_at_its_last_open_parenthesis() {
    assert_eq!(archive_of(b"lib.a(a.o)"), Some(&b"lib.a"[..]));
    assert_eq!(archive_of(b"lib(a).a(z.o)"), Some(&b"lib(a).a"[..]));
    assert_eq!(archive_of(b"lib.a(a(extra).o)"), Some(&b"lib.a(a"[..]));
    assert_eq!(archive_of(b"lib.a(unterminated"), None);
    assert_eq!(archive_of(b"lib.a"), None);
    // As `str::rsplit_once` splits a key that is text.
    for key in ["lib.a(a.o)", "lib(a).a(z.o)", "lib.a(a(extra).o)", "x(y)(z)"] {
        let text = key.strip_suffix(')').and_then(|k| k.rsplit_once('(')).map(|(archive, _)| archive.as_bytes());
        assert_eq!(archive_of(key.as_bytes()), text);
    }
}

#[test]
fn keys_grouped_on_several_cores_keep_their_order() {
    let keys: Vec<String> = (0..10_000).map(|i| format!("lib{}.a(m{i}.o)", i % 3)).collect();
    let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
    let groups = bald_test_support_par::install(&pool, |par| Groups::new(par, keys.iter().map(|key| key.as_bytes())));
    for archive in 0..3 {
        let expected: Vec<&str> = keys.iter().skip(archive).step_by(3).map(String::as_str).collect();
        assert_eq!(groups.in_archive(&format!("lib{archive}.a")), expected);
    }
}
