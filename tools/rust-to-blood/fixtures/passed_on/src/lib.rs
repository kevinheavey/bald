//! Structs of Bald with fields that have no Blood form. What passes them on is translated, and what
//! looks into them is refused.
use bald_input_archive_index::catalog::Catalog;
use bald_input_storage::LinkStorage;
use bald_layout_merge_types::{FragMap, MergeFrag, OutputSectionId};
use bald_output_reservation::Reservation;

#[derive(Default)]
struct Context<'a> {
    archives: Catalog<'a>,
    reservation: Reservation,
    paths: Vec<&'a str>,
}

impl<'a> Context<'a> {
    fn add(&mut self, path: &'a str) -> usize {
        self.paths.push(path);
        self.paths.len()
    }
}

fn longest(context: &Context) -> usize {
    context.paths.iter().map(|p| p.len()).max().unwrap_or(0)
}

fn rows_in(maps: &[FragMap]) -> usize {
    maps[..2].iter().map(|m| m.fragment_count()).sum()
}

fn row(in_off: u32, len: u32) -> MergeFrag {
    MergeFrag { in_off, out_off: in_off + 100, len, owned: true, shard: 0 }
}

fn bytes(maps: &[FragMap]) -> u32 {
    maps.iter().filter(|m| m.owns_fragments()).flat_map(|m| m.fragments()).map(|f| f.len).sum()
}

fn map<'link>(storage: &'link LinkStorage, rows: &'link [MergeFrag], at: u32) -> FragMap<'link> {
    FragMap::new(storage, OutputSectionId::from_u32(at), rows, false)
}

fn note(context: &Context<'static>) {
    context.archives.note_gnu("lib.a", b"", false);
}

fn looked_up(map: &FragMap, at: u64) -> Option<u64> {
    map.map_offset(at).ok()
}

use bald_par::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

static MADE: AtomicUsize = AtomicUsize::new(0);

/// Locks of what refers to something or must be closed.
pub struct Job<'a> {
    name: &'a str,
    seen: Mutex<Vec<&'a str>>,
    shards: [Mutex<Vec<&'a [u8]>>; 4],
    log: std::sync::Mutex<Option<std::fs::File>>,
    extra: Option<Box<Mutex<Vec<&'a str>>>>,
}

impl<'a> Job<'a> {
    fn new(name: &'a str) -> Self {
        Self {
            name,
            seen: Mutex::new(Vec::new()),
            shards: std::array::from_fn(|_| Mutex::new(Vec::new())),
            log: std::sync::Mutex::new(None),
            extra: None,
        }
    }
}

fn see(job: &Job<'static>) -> usize {
    job.seen.with(|seen| {
        seen.push("a");
        seen.len()
    })
}

fn parts(job: Job<'static>) -> usize {
    let Job { name, seen, .. } = job;
    name.len() + seen.into_inner().len()
}

fn begun(name: &'static str) -> Job<'static> {
    let mut job = Job::new(name);
    job.seen = Mutex::new(vec![name]);
    job
}

fn filled(name: &'static str) -> Job<'static> {
    Job { seen: Mutex::new(vec![name]), ..Job::new(name) }
}

fn borrowed<'a, 'b>(job: &'b Job<'a>) -> &'b Mutex<Vec<&'a str>> {
    &job.seen
}

#[derive(Debug, Default)]
struct Shown {
    names: std::sync::Mutex<Vec<&'static str>>,
}

fn shown(s: &Shown) -> String {
    format!("{s:?}")
}

/// Its `Default` and `new` do something, and so does its end.
struct Counted(#[allow(dead_code)] &'static str);

impl Counted {
    fn new() -> Self {
        MADE.fetch_add(1, Ordering::Relaxed);
        Self("")
    }
}

impl Default for Counted {
    fn default() -> Self {
        Self::new()
    }
}

struct Noticed<'a>(#[allow(dead_code)] Mutex<(Counted, Option<&'a str>)>);

fn noticed() -> Noticed<'static> {
    Noticed(Mutex::new((Counted::new(), None)))
}

fn noticed_default() -> Noticed<'static> {
    Noticed(Default::default())
}

fn tail<'a>(job: &Job<'a>) -> &'a str {
    &job.name[1..]
}

/// What a table is made of, and its slots.
#[derive(Clone, Copy)]
struct Slots<'link>(Kind<'link>);

#[derive(Clone, Copy)]
enum Kind<'link> {
    Wide(&'link [u32]),
    Compact { fine: &'link [u16], coarse: &'link [u32] },
}

impl Slots<'_> {
    fn start(&self, at: usize) -> Option<u32> {
        match self.0 {
            Kind::Wide(slots) => slots.get(at).copied(),
            Kind::Compact { fine, coarse } => Some(coarse[at / 2] + u32::from(*fine.get(at)?)),
        }
    }
}

/// A table that is made by the first look, with memory of the storage.
struct Table<'link> {
    rows: &'link [u32],
    compact: bool,
    slots: bald_parallel_write::SeededOnce<&'link LinkStorage, Slots<'link>>,
}

impl<'link> Table<'link> {
    fn new(storage: &'link LinkStorage, rows: &'link [u32], compact: bool) -> Self {
        Self { rows, compact, slots: bald_parallel_write::SeededOnce::new(storage) }
    }

    fn slots(&self) -> Slots<'link> {
        if let Some(slots) = self.slots.get() { slots } else { self.build() }
    }

    fn build(&self) -> Slots<'link> {
        self.slots.get_or_init(|storage| {
            if self.compact {
                let coarse: Vec<u32> = self.rows.iter().step_by(2).copied().collect();
                let fine: Vec<u16> = self.rows.iter().enumerate().map(|(i, r)| (r - coarse[i / 2]) as u16).collect();
                let fine = storage.retain(fine).as_slice();
                let coarse = storage.retain(coarse).as_slice();
                return Slots(Kind::Compact { fine, coarse });
            }
            let doubled: Vec<u32> = self.rows.iter().map(|r| r * 2).collect();
            Slots(Kind::Wide(storage.retain(doubled).as_slice()))
        })
    }

    fn at(&self, i: usize) -> Option<u32> {
        self.slots().start(i)
    }
}

/// A value made by the first caller to need it.
struct Deferred<'a, T> {
    value: bald_par::Once<T>,
    from: &'a [u32],
}

impl<'a, T: Copy + Send + Sync + From<&'a [u32]>> Deferred<'a, T> {
    fn get(&self) -> T {
        *self.value.get_or_init(|| T::from(self.from))
    }
}

#[derive(Clone, Copy)]
struct Half<'a>(&'a [u32], u32);

impl<'a> From<&'a [u32]> for Half<'a> {
    fn from(all: &'a [u32]) -> Self {
        Self(&all[..all.len() / 2], all.len() as u32)
    }
}

struct Late<'a> {
    half: Option<Deferred<'a, Half<'a>>>,
}

impl<'a> Late<'a> {
    fn half(&self) -> Option<Half<'a>> {
        self.half.as_ref().map(Deferred::get)
    }

    fn sum(&self) -> u32 {
        self.half().map_or(0, |half| half.0.iter().sum::<u32>() + half.1)
    }
}

/// The seed is a number, which Blood's cell would have to keep.
struct Counter(bald_parallel_write::SeededOnce<u32, u32>);

fn counted(c: &Counter) -> u32 {
    c.0.get_or_init(|seed| seed + 1)
}

/// Keys that a cell can't hold, because they have a cell too.
struct Keys<'a> {
    names: Vec<&'a str>,
    units: bald_par::Once<Vec<String>>,
}

#[derive(Default)]
struct Link<'a> {
    keys: bald_par::Once<Keys<'a>>,
    size: usize,
}

fn double(link: &Link) -> usize {
    link.size * 2
}

/// Refers to the cell of another, and may refer to a lock.
#[derive(Clone, Copy)]
struct Part<'a, 'l> {
    keys: &'a bald_par::Once<Keys<'l>>,
    notes: Option<&'a bald_par::Mutex<Vec<&'l str>>>,
    from: usize,
}

impl<'a, 'l> Part<'a, 'l> {
    fn of(link: &'a Link<'l>, from: usize) -> Self {
        Self { keys: &link.keys, notes: None, from }
    }

    fn rest(self, link: &Link) -> usize {
        link.size - self.from
    }

    fn is_made(&self) -> bool {
        self.keys.get().is_some()
    }

    fn is_noted(&self) -> bool {
        self.notes.is_some()
    }
}

fn first_name<'a>(link: &Link<'a>, name: &'a str) -> &'a str {
    link.keys.get_or_init(|| Keys { names: vec![name], units: bald_par::Once::new() }).names[0]
}

fn made(name: &'static str) -> Link<'static> {
    let keys = bald_par::Once::from(Keys { names: vec![name], units: bald_par::Once::new() });
    Link { keys, size: 1 }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_context() {
        let mut context = Context::default();
        assert_eq!((context.add("a.o"), context.add("long.o")), (1, 2));
        assert_eq!(longest(&context), 6);
        let Context { archives, reservation, paths } = context;
        drop((archives, reservation));
        assert_eq!(paths, ["a.o", "long.o"]);
    }

    #[test]
    fn maps() {
        let storage = LinkStorage::new();
        let (first, second) = ([row(0, 4), row(4, 3)], [row(0, 9)]);
        let maps = [map(&storage, &first, 1), map(&storage, &second, 2), map(&storage, &first, 3).duplicate(&storage)];
        assert_eq!(rows_in(&maps), 3);
        assert_eq!(maps.iter().filter(|m| m.owns_fragments()).count(), 3);
        assert_eq!(maps[2].fragment_count(), 2);
        assert_eq!(maps[1].first_fragment().unwrap().out_off, 100);
        assert_eq!(maps[2].outsec, OutputSectionId::from_u32(3));
    }

    #[test]
    fn looks_into_them() {
        note(&Context::default());
        let storage = LinkStorage::new();
        let rows = [row(0, 4)];
        assert_eq!(bytes(&[map(&storage, &rows, 1)]), 4);
        assert_eq!(looked_up(&map(&storage, &rows, 1), 2), Some(102));
    }

    #[test]
    fn locks() {
        let jobs = [Job::new("first"), Job::new("second")];
        assert_eq!(jobs.iter().map(tail).collect::<Vec<_>>(), ["irst", "econd"]);
        let job = jobs.into_iter().last().unwrap();
        assert_eq!(tail(&job), "econd");
    }

    #[test]
    fn looks_into_a_lock() {
        assert_eq!(see(&Job::new("a")), 1);
        assert_eq!(parts(Job::new("abc")), 3);
        assert_eq!(parts(begun("abc")), 4);
        assert_eq!(parts(filled("abc")), 4);
        assert_eq!(borrowed(&begun("abc")).with(|seen| seen.len()), 1);
        assert!(shown(&Shown::default()).contains("[]"));
        let _made = (noticed(), noticed_default());
        assert_eq!(MADE.load(Ordering::Relaxed), 2);
    }

    #[test]
    fn tables() {
        let storage = LinkStorage::new();
        let rows = [10, 11, 30, 34, 50];
        let (wide, compact) = (Table::new(&storage, &rows, false), Table::new(&storage, &rows, true));
        for _ in 0..2 {
            assert_eq!((wide.at(1), wide.at(4), wide.at(5)), (Some(22), Some(100), None));
            assert_eq!((0..6).map(|i| compact.at(i)).collect::<Vec<_>>(), [
                Some(10),
                Some(11),
                Some(30),
                Some(34),
                Some(50),
                None
            ]);
        }
        let [a, b] = [&wide, &compact].map(|t| t.slots());
        assert_eq!((a.start(0), b.start(0)), (Some(20), Some(10)));
    }

    #[test]
    fn deferred() {
        let items = [1, 2, 3, 4];
        let late = Late { half: Some(Deferred { value: bald_par::Once::new(), from: &items }) };
        assert_eq!((late.sum(), late.sum()), (7, 7));
        assert_eq!(late.half().unwrap().0, [1, 2]);
        assert_eq!(Late { half: None }.sum(), 0);
    }

    #[test]
    fn a_link() {
        assert_eq!(double(&Link { size: 4, ..Default::default() }), 8);
        assert_eq!(double(&Link { size: 3, keys: bald_par::Once::new() }), 6);
    }

    #[test]
    fn a_part() {
        let link = Link { size: 4, ..Default::default() };
        let part = Part::of(&link, 1);
        assert_eq!((part.rest(&link), Part { from: 2, ..part }.rest(&link)), (3, 2));
        assert_eq!(Part { keys: &link.keys, notes: None, from: 0 }.rest(&link), 4);
    }

    #[test]
    fn looks_through_a_part() {
        let link = Link::default();
        let part = Part::of(&link, 1);
        assert_eq!((part.is_made(), part.is_noted()), (false, false));
    }

    #[test]
    fn a_seed_of_its_own() {
        assert_eq!(counted(&Counter(bald_parallel_write::SeededOnce::new(4))), 5);
    }

    #[test]
    fn fills_a_cell() {
        assert_eq!(first_name(&Link::default(), "a"), "a");
    }

    #[test]
    fn a_filled_cell() {
        assert_eq!(double(&made("a")), 2);
    }
}
