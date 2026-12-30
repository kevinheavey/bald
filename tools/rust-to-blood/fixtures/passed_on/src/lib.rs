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
}
