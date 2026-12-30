//! A `&mut` to what a value owns in one of its variants.
use std::borrow::Cow;

#[derive(Clone, Debug, PartialEq)]
struct Item {
    key: u8,
    size: u32,
}

#[derive(Clone, Debug, PartialEq)]
enum Table<'a> {
    File { bytes: &'a [u8], start: u32 },
    Changed(Vec<Item>),
}

/// Items that are read from bytes until one is changed.
#[derive(Clone, Debug)]
struct Items<'a> {
    table: Table<'a>,
    sum: Option<u32>,
}

impl<'a> Items<'a> {
    fn new(bytes: &'a [u8], start: u32) -> Self {
        Self { table: Table::File { bytes, start }, sum: None }
    }
    fn len(&self) -> usize {
        match &self.table {
            Table::File { bytes, .. } => bytes.len(),
            Table::Changed(items) => items.len(),
        }
    }
    fn at(&self, i: usize) -> Item {
        match &self.table {
            Table::File { bytes, start } => Item { key: bytes[i], size: *start + i as u32 },
            Table::Changed(items) => items[i].clone(),
        }
    }
    fn iter(&self) -> impl Iterator<Item = Item> + '_ {
        (0..self.len()).map(|i| self.at(i))
    }
    fn change(&mut self) -> &mut Vec<Item> {
        self.sum = None;
        if let Table::File { .. } = &self.table {
            self.table = Table::Changed(self.iter().collect());
        }
        match &mut self.table {
            Table::Changed(items) => items,
            Table::File { .. } => unreachable!("read above"),
        }
    }
    fn total(&self) -> u32 {
        self.iter().map(|item| item.size).sum()
    }
}

struct Object<'a> {
    name: &'a str,
    items: Items<'a>,
}

fn grow(object: &mut Object<'_>, by: u32) -> bool {
    if object.name.is_empty() {
        return false;
    }
    for i in 0..object.items.len() {
        object.items.change()[i].size += by;
    }
    object.items.change().push(Item { key: 9, size: by });
    true
}

#[test]
fn items_are_read_once_they_change() {
    let bytes = [5, 6, 7];
    let mut items = Items::new(&bytes, 10);
    assert_eq!((items.len(), items.total()), (3, 33));
    let before = items.clone();
    items.sum = Some(33);
    items.change()[1].size = 1;
    assert_eq!((items.at(1), items.sum), (Item { key: 6, size: 1 }, None));
    let last = items.change().pop().unwrap();
    assert_eq!((last.size, items.len(), items.total()), (12, 2, 11));
    let item = &mut items.change()[0];
    item.key = 1;
    item.size *= 2;
    assert_eq!((items.at(0), items.total()), (Item { key: 1, size: 20 }, 21));
    assert_eq!((before.len(), before.at(0).size), (3, 10));
}

#[test]
fn items_in_an_object() {
    let bytes = [1, 2];
    let mut object = Object { name: "a", items: Items::new(&bytes, 3) };
    assert!(grow(&mut object, 4));
    assert_eq!((object.items.total(), object.items.len()), (3 + 4 + 4 + 4 + 4, 3));
    object.name = "";
    assert!(!grow(&mut object, 4));
    let mut objects = vec![object, Object { name: "b", items: Items::new(&bytes, 0) }];
    for object in &mut objects {
        grow(object, 1);
    }
    let sums: Vec<_> = objects.iter().map(|o| o.items.total()).collect();
    assert_eq!(sums, [19, 4]);
}

#[test]
fn in_a_list() {
    let bytes = [1, 2];
    let mut objects = vec![Items::new(&bytes, 3), Items::new(&bytes, 0)];
    objects[0].change()[0].size = 50;
    for items in objects.iter_mut() {
        items.change()[1].size += 6;
        items.change().push(Item { key: 0, size: 1 });
    }
    assert_eq!((objects[0].total(), objects[1].total()), (61, 8));
}

/// Blood takes no part out of an enum with references that is itself in a list.
#[test]
fn enums_in_a_list() {
    let mut tables = vec![Table::File { bytes: &[], start: 0 }, Table::Changed(Vec::new())];
    changed(&mut tables[1]).push(Item { key: 1, size: 2 });
    assert_eq!(changed(&mut tables[1]).len(), 1);
}

fn changed<'s>(table: &'s mut Table<'_>) -> &'s mut Vec<Item> {
    match table {
        Table::Changed(items) => items,
        _ => unreachable!(),
    }
}

enum Kept {
    Bytes(Vec<u8>),
    Count { of: u64 },
}

fn bytes(kept: &mut Kept) -> &mut Vec<u8> {
    match kept {
        Kept::Count { .. } => panic!("a count"),
        Kept::Bytes(bytes) => bytes,
    }
}

#[test]
fn parts_in_a_list() {
    let mut all = vec![Kept::Count { of: 3 }, Kept::Bytes(vec![1])];
    for i in 0..3 {
        bytes(&mut all[1]).push(i);
    }
    let last = bytes(&mut all[1]).pop();
    assert_eq!((last, bytes(&mut all[1]).len()), (Some(2), 3));
    assert!(matches!(all[0], Kept::Count { of: 3 }));
}

#[test]
#[should_panic(expected = "a count")]
fn another_part() {
    bytes(&mut Kept::Count { of: 1 }).push(1);
}

/// Headers, of which most are never changed.
#[derive(Clone, Debug)]
struct Headers<'a>(Cow<'a, [u32]>);

impl<'a> Headers<'a> {
    fn as_read(&self) -> bool {
        matches!(self.0, Cow::Borrowed(_))
    }
    fn push(&mut self, header: u32) {
        self.0.to_mut().push(header);
    }
}
impl std::ops::Deref for Headers<'_> {
    type Target = [u32];
    fn deref(&self) -> &[u32] {
        &self.0
    }
}
impl std::ops::DerefMut for Headers<'_> {
    fn deref_mut(&mut self) -> &mut [u32] {
        self.0.to_mut()
    }
}

#[test]
fn headers_that_are_borrowed_first() {
    let file = [1, 2, 3];
    let mut headers = Headers(Cow::Borrowed(&file));
    let copy = headers.clone();
    assert!(headers.as_read());
    headers.push(4);
    assert!(!headers.as_read() && copy.as_read());
    headers[0] = 7;
    headers[1] += 5;
    for header in headers.iter_mut() {
        *header *= 2;
    }
    assert_eq!((headers.len(), &headers[..], &copy[..]), (4, &[14, 14, 6, 8][..], &[1, 2, 3][..]));
    let mut empty = Headers(Cow::Borrowed(&[]));
    assert!(empty.as_read());
    empty.0.to_mut().clear();
    assert!(!empty.as_read() && empty.is_empty());
    assert_eq!(file, [1, 2, 3]);
}

type Pair<'a> = (Cow<'a, [u8]>, Option<Cow<'a, [u8]>>);

#[test]
fn views_of_parts() {
    let pairs: Vec<Pair> = vec![
        (Cow::Borrowed(b"ab"), None),
        (Cow::Owned(vec![1]), Some(Cow::Owned(vec![2, 3]))),
        (Cow::Borrowed(b""), None),
    ];
    let views: Vec<_> = pairs.iter().map(|(name, value)| (name.as_ref(), value.as_deref())).collect();
    assert_eq!(views, [(b"ab".as_slice(), None), (&[1], Some([2, 3].as_slice())), (b"", None)]);
    let whole = |text: &str| text.split('=').nth(1).unwrap_or("0").parse::<u32>().ok();
    assert_eq!((whole("a=12"), whole("a"), whole("a=b")), (Some(12), Some(0), None));
}

struct Parts<'a> {
    name: String,
    data: &'a [u8],
    marks: Marks<'a>,
    count: usize,
}

struct Read<'a> {
    bytes: Vec<&'a [u8]>,
    marks: Marks<'a>,
    name: String,
}

struct Marks<'a>(Cow<'a, [u16]>);

fn add(marks: &mut Marks<'_>, of: u16, data: &[u8]) -> Result<(), String> {
    if data.is_empty() {
        return Err(format!("nothing at {of}"));
    }
    marks.0.to_mut().push(of + u16::from(data[0]));
    Ok(())
}

impl<'a> Parts<'a> {
    fn new(name: &str, data: &'a [u8], marks: &'a [u16]) -> Option<Self> {
        (!data.is_empty()).then(|| Parts {
            name: name.into(),
            data,
            marks: Marks(Cow::Borrowed(marks)),
            count: marks.len(),
        })
    }

    /// The pieces, for which `marks` changes.
    fn cut(&mut self) -> Result<(Vec<&'a [u8]>, usize), String> {
        let Self { ref name, data, count, .. } = *self;
        let mut bytes = Vec::new();
        for at in 0..count {
            let mark = self.marks.0[at];
            if usize::from(mark) > data.len() {
                return Err(format!("{name}: {mark} is outside"));
            }
            add(&mut self.marks, mark, &data[usize::from(mark)..])?;
            bytes.push(&data[usize::from(mark)..]);
        }
        Ok((bytes, name.len()))
    }

    fn finish(self, (bytes, size): (Vec<&'a [u8]>, usize)) -> Result<Read<'a>, String> {
        let Self { name, data, marks, .. } = self;
        if size + data.len() > 10 {
            return Err(name);
        }
        Ok(Read { bytes, marks, name })
    }

    fn read(name: &str, data: &'a [u8], marks: &'a [u16]) -> Result<Read<'a>, String> {
        let mut parts = Parts::new(name, data, marks).ok_or("empty")?;
        let cut = parts.cut()?;
        parts.finish(cut)
    }
}

#[test]
fn views_of_other_fields() {
    let data = [1, 2, 3];
    let read = Parts::read("ab", &data, &[2, 0]).unwrap();
    assert_eq!(
        (read.bytes, &read.marks.0[..], read.name),
        (vec![&[3][..], &[1, 2, 3]], &[2, 0, 5, 1][..], "ab".into())
    );
    let bad = |name: &str, marks: &[u16]| Parts::read(name, &data, marks).err();
    assert_eq!(bad("n", &[1, 7]), Some("n: 7 is outside".into()));
    assert_eq!(bad("n", &[3]), Some("nothing at 3".into()));
    assert_eq!(bad("a long name", &[]), Some("a long name".into()));
    assert_eq!(Parts::read("n", &[], &[]).err(), Some("empty".into()));
}

struct Header {
    name: [u8; 4],
}

struct Named<'a> {
    headers: NamedHeaders<'a>,
    long: Vec<u32>,
    drops: Vec<u8>,
    data: &'a [u8],
}

struct NamedHeaders<'a>(Cow<'a, [Header]>);

impl Clone for Header {
    fn clone(&self) -> Self {
        Header { name: self.name }
    }
}

impl std::ops::Deref for NamedHeaders<'_> {
    type Target = [Header];
    fn deref(&self) -> &[Header] {
        &self.0
    }
}

fn trimmed(name: &[u8; 4]) -> &[u8] {
    &name[..name.iter().position(|&b| b == 0).unwrap_or(4)]
}

impl Named<'_> {
    fn name_at(&self, index: usize) -> &[u8] {
        let name = &self.headers[index].name;
        if name[0] != b'/' { trimmed(name) } else { self.long_name(index) }
    }

    fn long_name(&self, index: usize) -> &[u8] {
        &self.data[index..]
    }

    fn first(&self, name: &[u8]) -> Option<usize> {
        for &at in &self.long {
            let header = &self.headers[at as usize];
            let found = || if header.name[0] == b'/' { self.long_name(at as usize) } else { trimmed(&header.name) };
            if found() == name {
                return Some(at as usize);
            }
        }
        None
    }

    fn drop_long(&mut self) {
        for &index in &self.long {
            self.drops[index as usize] = 1;
        }
    }
}

#[test]
fn names_in_an_object() {
    let headers = NamedHeaders(Cow::Owned(vec![Header { name: *b"ab\0\0" }, Header { name: *b"/1\0\0" }]));
    let mut object = Named { headers, long: vec![1], drops: vec![0; 2], data: b"xyz" };
    object.drop_long();
    assert_eq!((object.name_at(0), object.name_at(1)), (&b"ab"[..], &b"yz"[..]));
    assert_eq!(object.drops, [0, 1]);
    assert_eq!((object.first(b"yz"), object.first(b"q")), (Some(1), None));
}

#[derive(Default)]
struct Sections<'a> {
    own: &'a [u8],
    given: &'a [u8],
    count: usize,
}

impl<'a> Sections<'a> {
    fn observe(&mut self, name: &[u8], data: impl FnOnce() -> &'a [u8]) -> Result<(), String> {
        let stream = match name {
            b"own" => &mut self.own,
            b"given" => &mut self.given,
            _ => return Ok(()),
        };
        if !stream.is_empty() {
            return Err(format!("{} before", stream.len()));
        }
        *stream = data();
        self.count += 1;
        Ok(())
    }
}

#[test]
fn one_of_two_views() {
    let data = [1, 2, 3];
    let mut sections = Sections::default();
    assert_eq!(sections.observe(b"given", || &data[1..]), Ok(()));
    assert_eq!(sections.observe(b"other", || unreachable!()), Ok(()));
    assert_eq!(sections.observe(b"given", || &data), Err("2 before".into()));
    assert_eq!((sections.own.len(), sections.given, sections.count), (0, &data[1..], 1));
    assert!(sections.observe(b"own", || &data).is_ok());
    assert_eq!((sections.own, sections.given, sections.count), (&data[..], &data[1..], 2));
}

impl NamedHeaders<'_> {
    fn add(&mut self, name: [u8; 4], from: usize) {
        self.0.to_mut().push(Header { name });
        self.0.to_mut().drain(1..from);
    }
}

#[test]
fn arguments_that_look_into_what_is_lent() {
    let mut headers = NamedHeaders(Cow::Owned(vec![Header { name: *b"ab.." }, Header { name: *b"cd.." }]));
    headers.add(headers[0].name, headers.len());
    let names: Vec<_> = headers.iter().map(|h| h.name).collect();
    assert_eq!(names, [*b"ab..", *b"ab.."]);
}

fn after(text: &str) -> usize {
    text.len()
}

struct Names<'a> {
    first: &'a [u8],
    last: &'a [u8],
}

fn names(data: &[u8], kind: u8) -> Names<'_> {
    let last = match kind {
        0 => &b""[..],
        1 => data,
        _ => &data[1..],
    };
    Names { first: data, last }
}

struct Collector(Vec<u8>);

impl Collector {
    fn finish(self) -> Box<[u8]> {
        self.0.into()
    }
}

#[test]
fn values_that_are_lent_at_once() {
    assert_eq!((after(None.unwrap_or("abc")), after(Some("d").unwrap_or("abc"))), (3, 1));
    let data = [4, 5, 6];
    let all = [names(&data, 0), names(&data, 1), names(&data, 2)];
    assert_eq!(all.iter().map(|n| n.last.len() * 10 + n.first.len()).sum::<usize>(), 59);
    let collector = Collector(vec![7, 8]);
    assert_eq!(collector.finish()[..], [7, 8]);
}

#[test]
fn text_that_is_borrowed_first() {
    let mut name: Cow<str> = Cow::Borrowed("ab");
    name.to_mut().push('c');
    name.to_mut().push_str("de");
    assert_eq!(name, "abcde");
    assert!(matches!(name, Cow::Owned(_)));
}

/// Which texts are there twice, by what they say and not by who owns them.
#[test]
fn cows_as_keys() {
    let mut names: Vec<Cow<'_, str>> =
        vec!["a".into(), "b".into(), String::from("a").into(), Cow::Owned("c".into()), "c".into(), "a".into()];
    let mut seen = std::collections::HashMap::with_capacity(names.len());
    let mut twice = Vec::new();
    for (at, name) in names.iter().enumerate() {
        if let Some(first) = seen.insert(name.clone(), at) {
            twice.extend([first, at]);
        }
    }
    assert_eq!(twice, [0, 2, 3, 4, 2, 5]);
    assert_eq!((seen.len(), seen[&Cow::Borrowed("c")], seen.contains_key("d")), (3, 4, false));
    for at in twice {
        names[at] = "".into();
    }
    assert_eq!(names, ["", "b", "", "", "", ""]);
}
