//! Values with a `Drop` implementation, and options, lists and enums of what must be dropped.
use std::cell::Cell;
use std::fs::File;

/// Writes down a number. The cell has the whole list in one.
pub fn tell(told: &Cell<u64>, n: u32) {
    told.set(told.get().wrapping_mul(1009).wrapping_add(n as u64 + 1));
}

/// Writes down its name when it goes.
pub struct Note<'a> {
    name: u32,
    told: &'a Cell<u64>,
}

impl<'a> Note<'a> {
    pub fn new(name: u32, told: &'a Cell<u64>) -> Self {
        Self { name, told }
    }

    pub fn rename(mut self, name: u32) -> Self {
        self.name = name;
        self
    }

    pub fn name(&self) -> u32 {
        self.name
    }
}

impl Drop for Note<'_> {
    fn drop(&mut self) {
        tell(self.told, self.name);
    }
}

/// Its own code runs before that of its fields, which go in this order.
pub struct Pair<'a> {
    first: Note<'a>,
    count: usize,
    second: Option<Note<'a>>,
}

impl Drop for Pair<'_> {
    fn drop(&mut self) {
        self.first.name += 100;
        tell(self.first.told, self.count as u32);
    }
}

pub enum Kind<'a> {
    One(Note<'a>),
    Two { count: u32, first: Note<'a>, second: Note<'a> },
    Neither,
}

/// No code of its own: its fields go in this order.
pub struct Holder<'a> {
    kind: Kind<'a>,
    list: Vec<Note<'a>>,
    size: u32,
}

pub fn made(fail: bool, told: &Cell<u64>) -> Result<Note<'_>, String> {
    let note = Note::new(1, told);
    let other = Note::new(2, told);
    if fail {
        return Err(format!("no {}", other.name()));
    }
    Ok(note)
}

pub fn passed_on(fail: bool, told: &Cell<u64>) -> Result<u32, String> {
    let _first = Note::new(3, told);
    let note = made(fail, told)?.rename(4);
    let size = note.name();
    drop(note);
    tell(told, 50);
    Ok(size)
}

/// Moves it on one way out, and keeps it on the others.
pub fn early<'a>(how: u32, note: Note<'a>, told: &'a Cell<u64>) -> Option<Note<'a>> {
    let inner = Note::new(20, told);
    if how == 0 {
        return Some(note);
    }
    for i in 0..3 {
        let turn = Note::new(30 + i, told);
        if how == 1 && i == 1 {
            return Some(turn);
        }
        if how == 2 && i == 1 {
            break;
        }
        if how == 3 {
            continue;
        }
        tell(told, i);
    }
    if how == 4 {
        drop(inner);
        tell(told, 9);
        return Some(note.rename(5));
    }
    None
}

pub fn unpacked(holder: Holder<'_>) -> u32 {
    let Holder { kind, list, size } = holder;
    let told = match kind {
        Kind::One(note) => note.name(),
        Kind::Two { count, first, second: other } => count + first.name() + other.name(),
        Kind::Neither => 0,
    };
    for note in &list {
        tell(note.told, 70);
    }
    told + size
}

pub fn chosen(note: Option<Note<'_>>) -> u32 {
    let Some(note) = note else { return 0 };
    tell(note.told, 80);
    note.name()
}

/// Nothing uses it, and it goes when the function ends.
pub fn unused(_note: Note<'_>, (_first, count): (Note<'_>, u32), told: &Cell<u64>) -> u32 {
    tell(told, 60);
    count
}

pub fn nested(note: Result<Note<'_>, u32>, told: &Cell<u64>) -> Result<u32, u32> {
    let sum = note.and_then(|note| {
        tell(told, 61);
        if note.name() > 5 { Err(note.name()) } else { Ok(note.rename(6)) }
    });
    tell(told, 62);
    let sum = sum.map(|note| note.name() + 1)?;
    tell(told, 63);
    Ok(sum)
}

/// Takes from the end until one has this name.
pub fn until(mut list: Vec<Note<'_>>, name: u32, told: &Cell<u64>) -> Option<u32> {
    while let Some(note) = list.pop() {
        if note.name() == name {
            return Some(note.name() + 1);
        }
        tell(told, 64);
    }
    None
}

/// The loop is left with the value, or goes on without it.
pub fn looped(told: &Cell<u64>) -> u32 {
    let last = loop {
        let note = Note::new(40, told);
        if note.name() == 40 {
            break note;
        }
    };
    tell(told, 65);
    let picked = match last.name() {
        40 => {
            let extra = Note::new(41, told);
            extra
        }
        _ => Note::new(42, told),
    };
    picked.name()
}

/// Whether a file is open, by its number.
pub struct Slot {
    file: Option<File>,
    opened: u32,
}

impl Slot {
    pub fn open(&mut self, path: &std::path::Path) -> std::io::Result<()> {
        self.file = Some(File::open(path)?);
        self.opened += 1;
        Ok(())
    }

    pub fn take(&mut self) -> Option<File> {
        self.file.take()
    }
}

pub fn both(path: &std::path::Path) -> std::io::Result<(File, u64)> {
    let file = File::open(path)?;
    let size = file.metadata()?.len();
    Ok((file, size))
}

/// Counts what is alive.
pub struct Alive<'a>(&'a Cell<i32>);

impl<'a> Alive<'a> {
    pub fn new(count: &'a Cell<i32>) -> Self {
        count.set(count.get() + 1);
        Self(count)
    }
}

impl Drop for Alive<'_> {
    fn drop(&mut self) {
        self.0.set(self.0.get() - 1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn code(list: &[u32]) -> u64 {
        let told = Cell::new(0);
        for &n in list {
            tell(&told, n);
        }
        told.get()
    }

    /// What the notes made in these statements write down.
    macro_rules! told {
        (|$told:ident| $($body:tt)*) => {{
            let list = Cell::new(0);
            {
                let $told = &list;
                $($body)*
            }
            list.get()
        }};
    }

    #[test]
    fn variables_go_in_the_other_order() {
        let seen = told!(|told| {
            let _a = Note::new(1, told);
            let _b = Note::new(2, told);
            {
                let _c = Note::new(3, told);
                tell(told, 10);
            }
            let _ = Note::new(4, told);
            tell(told, 11);
        });
        assert_eq!(seen, code(&[10, 3, 4, 11, 2, 1]));
    }

    #[test]
    fn errors_and_moves() {
        assert_eq!(told!(|t| assert_eq!(passed_on(false, t).unwrap(), 4)), code(&[2, 4, 50, 3]));
        assert_eq!(told!(|t| assert_eq!(passed_on(true, t).unwrap_err(), "no 2")), code(&[2, 1, 3]));
    }

    #[test]
    fn each_way_out() {
        let way = |how| {
            told!(|told| {
                let got = early(how, Note::new(1, told), told);
                tell(told, 99);
                drop(got);
            })
        };
        assert_eq!(way(0), code(&[20, 99, 1]));
        assert_eq!(way(1), code(&[0, 30, 20, 1, 99, 31]));
        assert_eq!(way(2), code(&[0, 30, 31, 20, 1, 99]));
        assert_eq!(way(3), code(&[30, 31, 32, 20, 1, 99]));
        assert_eq!(way(4), code(&[0, 30, 1, 31, 2, 32, 20, 9, 99, 5]));
        assert_eq!(way(5), code(&[0, 30, 1, 31, 2, 32, 20, 1, 99]));
    }

    #[test]
    fn own_code_runs_before_the_fields() {
        let seen = told!(|told| {
            let pair = Pair { first: Note::new(1, told), count: 7, second: Some(Note::new(2, told)) };
            assert_eq!(pair.second.as_ref().unwrap().name(), 2);
            let _empty = Pair { first: Note::new(3, told), count: 8, second: None };
        });
        assert_eq!(seen, code(&[8, 103, 7, 101, 2]));
    }

    #[test]
    fn enums_and_lists() {
        let seen = told!(|told| {
            let two = Kind::Two { count: 5, first: Note::new(1, told), second: Note::new(2, told) };
            let _kept = Holder { kind: two, list: vec![Note::new(3, told), Note::new(4, told)], size: 0 };
            let _none = Holder { kind: Kind::Neither, list: Vec::new(), size: 0 };
            let one = Holder { kind: Kind::One(Note::new(6, told)), list: vec![Note::new(7, told)], size: 1 };
            assert_eq!(unpacked(one), 7);
        });
        assert_eq!(seen, code(&[6, 70, 7, 1, 2, 3, 4]));
        let seen = told!(|told| {
            let two = Kind::Two { count: 5, first: Note::new(1, told), second: Note::new(2, told) };
            assert_eq!(unpacked(Holder { kind: two, list: Vec::new(), size: 0 }), 8);
        });
        assert_eq!(seen, code(&[2, 1]));
    }

    #[test]
    fn options_are_taken_and_replaced() {
        let seen = told!(|told| {
            assert_eq!(chosen(None), 0);
            assert_eq!(chosen(Some(Note::new(1, told))), 1);
            let mut held = Some(Note::new(2, told));
            held = Some(Note::new(3, told));
            tell(told, 90);
            let out = held.take();
            tell(told, 91);
            held = None;
            if let Some(note) = out {
                tell(told, note.name() + 10);
            }
            tell(told, 92);
            assert!(held.is_none());
        });
        assert_eq!(seen, code(&[80, 1, 2, 90, 91, 13, 3, 92]));
    }

    #[test]
    fn parameters_and_closures() {
        let seen = told!(|told| {
            assert_eq!(unused(Note::new(1, told), (Note::new(2, told), 3), told), 3);
            let (kept, _) = (Note::new(4, told), Note::new(5, told));
            tell(told, kept.name() + 20);
            let old = Note::new(7, told);
            let (_, more) = (old, 8);
            tell(told, more);
        });
        assert_eq!(seen, code(&[60, 2, 1, 5, 24, 7, 8, 4]));
        let seen = told!(|told| {
            let pair = (Note::new(1, told), Note::new(2, told));
            let _between = Note::new(3, told);
            let (_, second) = pair;
            tell(told, second.name() + 70);
        });
        assert_eq!(seen, code(&[72, 2, 3, 1]));
        let way = |note: u32| {
            told!(|told| {
                let given = if note == 0 { Err(3) } else { Ok(Note::new(note, told)) };
                let got = nested(given, told);
                tell(told, got.unwrap_or_else(|e| e + 100));
            })
        };
        assert_eq!(way(0), code(&[62, 103]));
        assert_eq!(way(1), code(&[61, 62, 6, 63, 7]));
        assert_eq!(way(9), code(&[61, 9, 62, 109]));
    }

    #[test]
    fn loops_with_values() {
        let seen = told!(|told| {
            let list = vec![Note::new(1, told), Note::new(2, told), Note::new(3, told)];
            let found = until(list, 2, told);
            tell(told, 66);
            assert_eq!(found, Some(3));
            assert!(until(vec![Note::new(4, told)], 5, told).is_none());
        });
        assert_eq!(seen, code(&[64, 3, 2, 1, 66, 64, 4]));
        assert_eq!(told!(|told| assert_eq!(looped(told), 41)), code(&[65, 41, 40]));
        let seen = told!(|told| {
            if Note::new(1, told).name() == 1 && Note::new(2, told).name() == 2 {
                tell(told, 67);
            }
            tell(told, Note::new(3, told).name() + Note::new(4, told).name());
            let name = Note::new(5, told).rename(6).name();
            tell(told, name);
            match Note::new(8, told).name() {
                8 => tell(told, 68),
                _ => tell(told, 69),
            }
            let nested = Some(Some(Note::new(9, told)));
            let flat = nested.flatten();
            tell(told, 70);
            drop(flat);
        });
        assert_eq!(seen, code(&[1, 2, 67, 7, 4, 3, 6, 6, 68, 8, 70, 9]));
    }

    #[test]
    fn a_count_of_what_is_alive() {
        let count = Cell::new(0);
        let mut list = Vec::new();
        for i in 0..4 {
            list.push(Alive::new(&count));
            assert_eq!(count.get(), i + 1);
        }
        drop(list);
        assert_eq!(count.get(), 0);
    }

    #[test]
    fn files_in_options_and_tuples() {
        let d = tempfile::tempdir().unwrap();
        let p = d.path().join("f");
        std::fs::write(&p, "abc").unwrap();
        let mut slot = Slot { file: None, opened: 0 };
        assert!(slot.open(&d.path().join("none")).is_err());
        slot.open(&p).unwrap();
        slot.open(&p).unwrap();
        assert_eq!((slot.opened, slot.file.is_some()), (2, true));
        slot.take().unwrap().lock().unwrap();
        assert!(slot.take().is_none());
        // It would wait here if the file were still open.
        let (file, size) = both(&p).unwrap();
        file.lock().unwrap();
        assert_eq!(size, 3);
        drop(file);
        let (_, size) = both(&p).unwrap();
        assert_eq!(size, 3);
        File::open(&p).unwrap().lock().unwrap();
    }
}

struct Heads {
    short: [u8; 2],
    long: [u8; 5],
}
static HEADS: Heads = Heads { short: *b".a", long: *b".long" };
#[derive(Clone, Copy)]
enum Head {
    Short,
    Long,
    Other,
}
/// Its items lie in another static.
static NAMES: [&[u8]; 3] = [&HEADS.short, &HEADS.long, b".other"];
impl Head {
    fn name(self) -> &'static [u8] {
        NAMES[self as usize]
    }
}
fn starts(name: &[u8], with: &[u8]) -> bool {
    name.starts_with(with)
}
fn head(name: &[u8]) -> Option<Head> {
    match name.get(1) {
        Some(b'a') if starts(name, &HEADS.short) => Some(Head::Short),
        Some(b'l') if starts(name, &HEADS.long) => Some(Head::Long),
        Some(b'o') => Some(Head::Other),
        _ => None,
    }
}
fn sooner(name: &[u8], long: bool) -> Option<&[u8]> {
    if name.is_empty() {
        return Some(if long { b"none" } else { b"no" });
    }
    let rest = name.strip_prefix(b"x")?;
    Some(rest)
}
#[test]
fn items_in_another_static() {
    let name = |x: &[u8]| head(x).map(Head::name).map(<[u8]>::to_vec);
    assert_eq!(name(b".abc"), Some(b".a".to_vec()));
    assert_eq!(name(b".longer"), Some(b".long".to_vec()));
    assert_eq!((name(b".o"), name(b".lon"), name(b"")), (Some(b".other".to_vec()), None, None));
    assert_eq!((sooner(b"", true), sooner(b"", false)), (Some(&b"none"[..]), Some(&b"no"[..])));
    assert_eq!((sooner(b"xy", true), sooner(b"y", true)), (Some(&b"y"[..]), None));
}

/// A list by an index that may leave the function.
struct OwnRows {
    items: Vec<String>,
    taken: std::cell::Cell<u32>,
}
impl std::ops::Deref for OwnRows {
    type Target = Vec<String>;
    fn deref(&self) -> &Vec<String> {
        self.taken.set(self.taken.get() + 1);
        &self.items
    }
}
struct RowTable {
    rows: OwnRows,
    names: Vec<u32>,
}
impl RowTable {
    fn at(&self, name: u32) -> Option<usize> {
        self.names.iter().position(|&n| n == name)
    }
    fn row(&self, name: u32) -> Option<&String> {
        Some(&self.rows[self.at(name)?])
    }
    fn size(&self, name: u32) -> Option<usize> {
        Some(self.rows[self.at(name)?].len())
    }
}
#[test]
fn an_index_that_may_leave() {
    let rows = OwnRows { items: vec!["a".to_owned(), "bcd".to_owned()], taken: Default::default() };
    let table = RowTable { rows, names: vec![7, 9] };
    assert_eq!((table.row(9).is_some_and(|r| r == "bcd"), table.row(1).is_none()), (true, true));
    assert_eq!((table.size(7), table.size(9), table.size(2)), (Some(1), Some(3), None));
    assert_eq!(table.rows.taken.get(), 5);
}
