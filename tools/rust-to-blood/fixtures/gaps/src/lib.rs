//! Guards with statements, nested patterns, and small functions of `std`.
use std::cell::Cell;
use std::cmp::Ordering::{Equal, Greater, Less};
use std::ffi::CStr;
use std::num::{NonZeroU64, Wrapping};

// Guards

fn word(value: &str) -> Option<u32> {
    let switch = ["on", "off"];
    Some(match value {
        value if value.is_empty() => return None,
        value if value == "0" => 0,
        value if switch.iter().any(|word| value.eq_ignore_ascii_case(word)) => return None,
        value if value.len() > 3 && value.bytes().all(|b| b.is_ascii_digit()) => 1,
        value => value.len() as u32 + 10,
    })
}

fn length(rest: &[u8]) -> usize {
    let digits = |from: usize| rest[from..].iter().take_while(|c| c.is_ascii_digit()).count();
    match rest {
        [b'_', b'0'..=b'9', ..] => 2,
        [b'_', b'_', ..] if rest.get(2 + digits(2)) == Some(&b'_') => 3 + digits(2),
        _ if digits(0) == rest.len() => rest.len(),
        _ => 0,
    }
}

fn present(value: Option<Vec<u8>>) -> Result<Option<Vec<u8>>, Vec<u8>> {
    match value {
        Some(value) if value.is_empty() => Err(value),
        value => Ok(value),
    }
}

fn sorted(value: Result<Vec<u8>, String>, log: &mut Vec<u8>) -> Vec<u8> {
    match value {
        Ok(mut v) if v.iter().any(|&b| b == 7) => {
            v.push(1);
            v
        }
        Ok(v)
            if {
                log.push(v.len() as u8);
                v.len() > 2
            } =>
        {
            v
        }
        Err(text) if text.chars().all(|c| c == 'x') => text.into_bytes(),
        Ok(_) => vec![],
        Err(_) => vec![0],
    }
}

#[test]
fn guards_run_in_order() {
    let words = ["", "0", "ON", "1234", "123a", "12"].map(word);
    assert_eq!(words, [None, Some(0), None, Some(1), Some(14), Some(12)]);
    let lengths = [&b"_1"[..], b"__12_x", b"__12", b"345", b"", b"_"].map(length);
    assert_eq!(lengths, [2, 5, 0, 3, 0, 0]);
    let mut seen = Vec::new();
    let mut n = 0;
    for x in [1u32, 5, 9, 12] {
        // A guard is run only if the pattern fits and no arm before it did.
        n += match x {
            1..=5
                if [x, 3].iter().all(|&y| {
                    seen.push(y);
                    y < 4
                }) =>
            {
                1
            }
            y @ 5..=9
                if {
                    seen.push(y + 100);
                    y > 5
                } =>
            {
                if y == 9 {
                    continue;
                }
                y
            }
            12 => break,
            _ => 1000,
        };
    }
    assert_eq!(n, 1001);
    assert_eq!(seen, [1, 3, 5, 105, 109]);
}

#[test]
fn guards_leave_the_value_whole() {
    assert_eq!(present(Some(vec![])), Err(vec![]));
    assert_eq!(present(Some(vec![3])), Ok(Some(vec![3])));
    assert_eq!(present(None), Ok(None));
    let mut log = Vec::new();
    assert_eq!(sorted(Ok(vec![7]), &mut log), [7, 1]);
    assert_eq!(sorted(Ok(vec![1, 2, 3]), &mut log), [1, 2, 3]);
    assert_eq!(sorted(Ok(vec![1]), &mut log), []);
    assert_eq!(sorted(Err("xx".to_owned()), &mut log), b"xx");
    assert_eq!(sorted(Err("xy".to_owned()), &mut log), [0]);
    assert_eq!(log, [3, 1]);
    let target = Some(Ok::<Vec<u8>, u8>(Vec::new()));
    assert!(matches!(target, Some(Ok(bytes)) if bytes.is_empty()));
}

#[test]
fn an_arm_can_change_what_was_matched() {
    let mut x = 5u32;
    let old = match x {
        n @ 1..=9 if [n].iter().all(|&m| m == 5) => {
            x = 20;
            n
        }
        _ => 0,
    };
    assert_eq!((old, x), (5, 20));
}

// Nested patterns on a lookup

fn add(levels: &mut Vec<Option<Vec<u32>>>, id: u32, last: bool) -> u32 {
    if last && let Some(Some(params)) = levels.last_mut() {
        params.push(id);
        return 1;
    }
    if let Some(Some(params)) = levels.first_mut() {
        params.push(id);
        params.push(id);
    } else {
        return 3;
    }
    2
}

#[test]
fn patterns_look_into_a_lookup() {
    let mut levels = vec![];
    assert_eq!(add(&mut levels, 1, true), 3);
    levels.push(Some(vec![]));
    levels.push(None);
    assert_eq!(add(&mut levels, 1, true), 2);
    levels.push(Some(vec![9]));
    assert_eq!(add(&mut levels, 4, true), 1);
    assert_eq!(levels, [Some(vec![1, 1]), None, Some(vec![9, 4])]);
}

struct Chain {
    links: Vec<Vec<u32>>,
    last: Option<Vec<u32>>,
}

fn link(chain: &mut Chain, x: u32) -> usize {
    // The condition takes statements, and the body changes what it found.
    let n = if chain.links.iter().any(|l| l.contains(&x))
        && let Some(last) = &mut chain.last
    {
        last.push(x);
        last.len()
    } else {
        0
    };
    if [x].iter().all(|&y| y > 5)
        && let Some(last) = chain.last.as_mut()
    {
        last.push(0);
    }
    n
}

#[test]
fn what_a_condition_found_stays_in_place() {
    let mut chain = Chain { links: vec![vec![1, 7]], last: None };
    assert_eq!(link(&mut chain, 1), 0);
    chain.last = Some(vec![]);
    assert_eq!((link(&mut chain, 1), link(&mut chain, 2), link(&mut chain, 7)), (1, 0, 2));
    assert_eq!(chain.last, Some(vec![1, 7, 0]));
}

// `continue` in a loop over an `Option`

#[test]
fn an_option_is_a_loop_of_one_turn() {
    let mut out = Vec::new();
    for x in [Some(3u32), None, Some(4)] {
        for y in x {
            if y == 3 {
                continue;
            }
            for z in 0..3 {
                if z == 1 {
                    continue;
                }
                out.push(y * 10 + z);
            }
            out.push(99);
        }
    }
    assert_eq!(out, [40, 42, 99]);
    let picked: Vec<u32> =
        Some(6u32).into_iter().flat_map(|n| (0..n).filter(|k| k % 2 == 0)).chain(Some(1)).filter(|&k| k != 2).collect();
    assert_eq!(picked, [0, 4, 1]);
}

// Derived methods as values, and `==`

#[derive(Clone, Debug, Default, PartialEq, PartialOrd, Eq, Ord)]
struct Room {
    size: u32,
    name: String,
}

#[derive(Debug, PartialEq, Eq)]
struct Refused {
    value: Vec<u8>,
    expected: &'static str,
}

fn check(n: u32) -> Result<Option<Room>, Refused> {
    match n {
        0 => Ok(None),
        1 => Ok(Some(Room { size: 1, name: "one".into() })),
        _ => Err(Refused { value: vec![n as u8], expected: "0 or 1" }),
    }
}

#[test]
fn derived_methods_are_values() {
    let mut rooms = Vec::new();
    rooms.resize_with(2, Room::default);
    rooms[1].size = 4;
    let copies: Vec<Room> = rooms.iter().map(Room::clone).collect();
    assert_eq!(copies, rooms);
    assert!(rooms.iter().zip(&copies).all(|(a, b)| Room::eq(a, b)));
}

/// Neither its copy nor its comparison is by part.
#[derive(Debug)]
pub struct Loose(u32);

impl Clone for Loose {
    fn clone(&self) -> Self {
        Loose(self.0 + 100)
    }
}

impl PartialEq for Loose {
    fn eq(&self, other: &Self) -> bool {
        self.0 % 10 == other.0 % 10
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Holder {
    loose: Loose,
    many: Vec<Loose>,
}

fn holds(n: u32) -> Result<Holder, Loose> {
    if n > 9 { Err(Loose(n)) } else { Ok(Holder { loose: Loose(n), many: vec![Loose(n)] }) }
}

/// Blood would copy `Loose` by part.
pub fn copies(list: &[Holder]) -> Vec<Holder> {
    list.iter().map(Holder::clone).collect()
}

#[test]
fn a_copy_calls_the_methods_inside() {
    let list = [holds(3).unwrap(), holds(5).unwrap()];
    let shown = |list: &[Holder]| list.iter().map(|h| (h.loose.0, h.many[0].0)).collect::<Vec<_>>();
    let made = copies(&list);
    let one = Loose(3).clone().0;
    let two = Loose(5).clone().0;
    assert_eq!(shown(&made), [(one, one), (two, two)]);
    assert_eq!(shown(&list), [(3, 3), (5, 5)]);
}

#[test]
fn methods_written_by_hand_are_used_inside_of_derived_ones() {
    let list = [Holder { loose: Loose(1), many: vec![Loose(2)] }];
    let loose: Vec<Loose> = list.iter().map(|h| &h.loose).map(Clone::clone).collect();
    assert_eq!(loose[0].0, 101);
    assert!(list.iter().zip(&[Holder { loose: Loose(11), many: vec![Loose(12)] }]).all(|(a, b)| Holder::eq(a, b)));
    assert!(!list.iter().zip(&[Holder { loose: Loose(11), many: vec![Loose(13)] }]).any(|(a, b)| Holder::eq(a, b)));
    assert_eq!(holds(3), Ok(Holder { loose: Loose(13), many: vec![Loose(23)] }));
    assert_ne!(holds(3), Ok(Holder { loose: Loose(13), many: vec![Loose(4)] }));
    assert_eq!(holds(12), Err(Loose(32)));
}

#[test]
fn results_compare_by_part() {
    assert_eq!(check(0), Ok(None));
    assert_eq!(check(1), Ok(Some(Room { size: 1, name: "one".into() })));
    assert_ne!(check(1), Ok(Some(Room::default())));
    assert_eq!(check(3), Err(Refused { value: vec![3], expected: "0 or 1" }));
    assert_ne!(check(3), Err(Refused { value: vec![3], expected: "0" }));
    assert_ne!(check(3), Ok(None));
    assert_ne!(check(0), check(2));
}

#[test]
fn defaults_stand_in() {
    let on = [Some(true), None].map(Option::unwrap_or_default);
    assert_eq!(on, [true, false]);
    let texts: Vec<String> = vec![Some("a".to_owned()), None].into_iter().map(Option::unwrap_or_default).collect();
    assert_eq!(texts, ["a", ""]);
    let good: Vec<u32> = ["1", "x", "3"].iter().map(|s| s.parse::<u32>()).filter_map(Result::ok).collect();
    assert_eq!(good, [1, 3]);
    let cells: Vec<u8> = vec![Cell::new(3u8)].into_iter().map(Cell::into_inner).collect();
    assert_eq!(cells, [3]);
}

// Text

fn option(arg: &str) -> Option<&str> {
    arg.strip_prefix(['/', '-'])?.strip_prefix('?')
}

#[test]
fn patterns_at_the_ends_of_text() {
    assert_eq!(option("/?x"), Some("x"));
    assert_eq!(option("-?"), Some(""));
    assert_eq!(option("?-"), None);
    assert_eq!(option(""), None);
    assert_eq!("éa".strip_prefix(|c: char| !c.is_ascii()), Some("a"));
    assert_eq!("aé".strip_suffix(|c: char| !c.is_ascii()), Some("a"));
    assert_eq!("a\u{1F600}".strip_suffix(['b', '\u{1F600}']), Some("a"));
    assert_eq!("".strip_suffix(['b']), None);
    assert!("n=".ends_with(['=', ':']) && !"=n".ends_with(['=', ':']) && !"".ends_with(['=']));
    assert!("né".ends_with(|c: char| c == 'é'));
}

#[test]
fn text_splits_only_between_chars() {
    let s = "aéb";
    let parts: Vec<_> = (0..6).map(|at| s.split_at_checked(at)).collect();
    assert_eq!(parts, [Some(("", "aéb")), Some(("a", "éb")), None, Some(("aé", "b")), Some(("aéb", "")), None]);
    assert_eq!([1, 2].split_at_checked(2), Some((&[1, 2][..], &[][..])));
    assert_eq!([1, 2].split_at_checked(3), None);
}

#[test]
fn capitals() {
    assert_eq!("aé-z".to_ascii_uppercase(), "Aé-Z");
    assert_eq!("AÉ-Z".to_ascii_lowercase(), "aÉ-z");
    // Two sums over every char, so that each row of the table counts.
    let (mut count, mut sum) = (0u64, 0u64);
    for c in ('\0'..='\u{D7FF}').chain('\u{E000}'..='\u{10FFFF}') {
        c.to_uppercase().enumerate().for_each(|(i, d)| {
            count += 1;
            sum = sum.wrapping_mul(31).wrapping_add(u64::from(u32::from(d)) + i as u64);
        });
    }
    assert_eq!((count, sum), (1112183, 41371230672908502));
    let first = ['ß', 'é', '9', 'ŉ'].map(|c| c.to_uppercase().next().unwrap_or(c));
    assert_eq!(first, ['S', 'É', '9', 'ʼ']);
    let mut both = 'ß'.to_uppercase();
    assert_eq!((both.next(), both.next(), both.next()), (Some('S'), Some('S'), None));
    assert_eq!('ß'.to_uppercase().collect::<String>(), "SS");
}

/// A range that includes the surrogates. The translator refuses this function.
pub fn every_char() -> usize {
    let mut n = 0;
    for c in '\0'..=char::MAX {
        n += c.len_utf8();
    }
    n
}

#[test]
fn spaces_at_the_end() {
    assert_eq!(b" a \t\r\n\x0C ".trim_ascii_end(), b" a");
    // Not a space in Rust.
    assert_eq!(b"a\x0B".trim_ascii_end(), b"a\x0B");
    assert_eq!(b" \n".trim_ascii_end(), b"");
}

#[derive(Debug)]
struct Shown {
    a: Vec<i8>,
    b: Option<(u16, bool)>,
}

#[test]
fn hex_reaches_the_parts() {
    assert_eq!(format!("{:x?}", [35u32, 18]), "[23, 12]");
    let x = Shown { a: vec![-1, 16], b: Some((255, true)) };
    assert_eq!(
        format!("{x:x?} {x:X?} {x:?}"),
        "Shown { a: [ff, 10], b: Some((ff, true)) } Shown { a: [FF, 10], b: Some((FF, true)) } Shown { a: [-1, 16], b: Some((255, true)) }"
    );
    let (words, none): (_, &[u8]) = (vec![0xab_u32, 0x12_3456], &[]);
    assert_eq!(format!("{words:08x?} {none:02x?} {:3?}!", &words[..1]), "[000000ab, 00123456] [] [171]!");
    assert_eq!(format!("{:02X?} {:<4?}!", [10u8, 200], [-1i64, 5]), "[0A, C8] [-1  , 5   ]!");
    assert_eq!(format!("{:#x?}", [10u8]), "[\n    0xa,\n]");
    assert_eq!(format!("{:x?}", ("a10", u128::MAX)), "(\"a10\", ffffffffffffffffffffffffffffffff)");
}

#[test]
fn texts_of_errors() {
    assert_eq!(
        std::str::from_utf8(b"a\xffb").unwrap_err().to_string(),
        "invalid utf-8 sequence of 1 bytes from index 1"
    );
    assert_eq!(std::str::from_utf8(b"a\xc3").unwrap_err().to_string(), "incomplete utf-8 byte sequence from index 1");
    assert_eq!(std::str::from_utf8(b"ab\xff").unwrap_err().valid_up_to(), 2);
    let few: Result<[u8; 4], _> = [1u8, 2][..].try_into();
    assert_eq!(few.unwrap_err().to_string(), "could not convert slice to array");
}

#[derive(Debug, PartialEq)]
struct Unknown {
    word: String,
    expected: &'static str,
}

/// The result keeps `expected`, and never a part of `words`.
fn meaning<T: Copy>(word: &str, words: &[(&str, T)], expected: &'static str) -> Result<T, Unknown> {
    match words.iter().find(|&&(w, _)| w == word) {
        Some(&(_, m)) => Ok(m),
        None => Err(Unknown { word: word[..word.len().min(2)].to_owned(), expected }),
    }
}

fn switch(word: &str) -> Result<bool, Unknown> {
    meaning(word, &[("off", false), ("on", true)], "on or off")
}

fn level(word: &str) -> Result<u8, Unknown> {
    let words = [("low", 1), ("high", 2)];
    meaning(word, &words, "a level")
}

#[test]
fn a_list_in_a_function_is_only_read() {
    assert_eq!((switch("on"), switch("off"), level("high")), (Ok(true), Ok(false), Ok(2)));
    assert_eq!(switch("offer"), Err(Unknown { word: "of".into(), expected: "on or off" }));
    assert_eq!(level("x"), Err(Unknown { word: "x".into(), expected: "a level" }));
}

fn text(bytes: Vec<u8>) -> Option<String> {
    String::from_utf8(bytes).ok()
}

fn digits(rest: &str, kind: u8) -> Option<u32> {
    Some(match kind {
        // The guard can leave the function.
        1 if rest.chars().next()? == 'x' => 1,
        1 => 2,
        _ => 3,
    })
}

struct Input<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Input<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        let taken = self.bytes.get(self.at..self.at + n).ok_or("short")?;
        self.at += n;
        Ok(taken)
    }
    fn word(&mut self, n: usize) -> Result<&'a str, String> {
        Ok(std::str::from_utf8(self.take(n)?).map_err(|e| e.to_string())?)
    }
    fn owned(&mut self, n: usize) -> Result<String, String> {
        Ok(self.word(n)?.to_owned())
    }
    fn first(&mut self) -> Result<&'a str, String> {
        let word = self.word(2)?;
        if word == "--" { self.word(1) } else { Ok(word) }
    }
}

fn nested(x: u32) -> Option<Option<u32>> {
    if x == 0 { None } else { Some(x.checked_sub(2)) }
}

fn both(x: u32) -> Option<u32> {
    let y = nested(x)??;
    Some(y + 1)
}

#[test]
fn a_view_of_checked_text_leaves_its_function() {
    let mut input = Input { bytes: b"abc\xFF--xyz", at: 0 };
    assert_eq!(
        (input.owned(3), input.first()),
        (Ok("abc".into()), Err("invalid utf-8 sequence of 1 bytes from index 0".into()))
    );
    input.at = 4;
    let mut words = Vec::new();
    while let Ok(word) = input.first() {
        words.push(word.to_owned());
    }
    assert_eq!(words, ["x", "yz"]);
    assert_eq!([0, 1, 2, 5].map(both), [None, None, Some(1), Some(4)]);
}

fn named(value: &str) -> Result<u32, &'static str> {
    for part in value.split(',') {
        match part.to_ascii_lowercase().as_str() {
            "one" => return Ok(1),
            "two" => return Ok(2),
            "" => continue,
            _ => return Err("unknown"),
        }
    }
    Ok(0)
}

#[test]
fn small_letters_are_a_new_text() {
    assert_eq!([named(",TWO"), named(""), named(",x")], [Ok(2), Ok(0), Err("unknown")]);
}

#[test]
fn a_guard_can_return() {
    assert_eq!([digits("", 1), digits("x", 1), digits("y", 1), digits("", 2)], [None, Some(1), Some(2), Some(3)]);
    assert_eq!((text(vec![65]), text(vec![0xFF])), (Some("A".to_owned()), None));
}

struct Rows {
    cells: Vec<Cell<u32>>,
}

impl std::ops::Index<usize> for Rows {
    type Output = [Cell<u32>];
    fn index(&self, row: usize) -> &[Cell<u32>] {
        &self.cells[row * 2..][..2]
    }
}

fn bump(cell: &Cell<u32>) -> u32 {
    cell.set(cell.get() + 1);
    cell.get()
}

#[test]
fn a_returned_row_is_lent() {
    let rows = Rows { cells: vec![Cell::new(1), Cell::new(2), Cell::new(3), Cell::new(4)] };
    assert_eq!((bump(&rows[1][0]), bump(&rows[1][0]), bump(&rows[0][1])), (4, 5, 3));
}

fn room(n: Option<u32>) -> Result<u32, String> {
    let n = n.ok_or("no room")?;
    if n > 9 {
        Err("too much")?
    }
    Ok(n)
}

#[test]
fn text_errors_become_strings() {
    assert_eq!(room(Some(1)), Ok(1));
    assert_eq!(room(None), Err("no room".to_owned()));
    assert_eq!(room(Some(10)), Err("too much".to_owned()));
}

// Numbers

#[test]
fn wide_division_rounds_up() {
    let big = u128::from(u64::MAX);
    assert_eq!((big * 3).div_ceil(big), 3);
    assert_eq!((big * 3 + 1).div_ceil(big), 4);
    assert_eq!(0u128.div_ceil(7), 0);
    assert_eq!(u128::MAX.div_ceil(2), 1 << 127);
}

fn within(range: std::ops::RangeInclusive<u64>, x: u64) -> bool {
    range.contains(&x)
}

#[test]
fn ranges_know_what_they_hold() {
    assert!(within(1..=3, 1) && within(1..=3, 3) && !within(1..=3, 4) && !within(3..=1, 2));
    let mut used = 1..=2u8;
    assert_eq!((used.next(), used.next()), (Some(1), Some(2)));
    // A range that iteration has used up holds nothing.
    assert!(!used.contains(&2));
}

fn total(xs: &[(u32, u32)]) -> u32 {
    xs.iter().map(|x| x.0 * x.1).sum()
}

#[test]
fn one_value_is_a_list() {
    let mut x = (3, 4);
    assert_eq!(total(std::slice::from_ref(&x)), 12);
    x.0 = 5;
    assert_eq!(total(std::slice::from_ref(&x)), 20);
}

#[test]
fn both_values_are_made() {
    let mut made = Vec::new();
    let mut make = |x: u32| {
        made.push(x);
        x
    };
    let (a, b) = (make(1), make(2));
    assert_eq!(std::hint::select_unpredictable(a > b, a, b), 2);
    let items = [1u8, 2, 3];
    assert_eq!(std::hint::select_unpredictable(items.len() == 3, &items[1..], &items[..1]), [2, 3]);
    assert_eq!(made, [1, 2]);
}

#[test]
fn least_nonzero() {
    assert_eq!(NonZeroU64::new(0).unwrap_or(NonZeroU64::MIN).get(), 1);
}

#[test]
fn text_ends_at_a_nul() {
    assert_eq!(CStr::from_bytes_until_nul(b"ab\0c\0").map_or(&b""[..], CStr::to_bytes), b"ab");
    let bytes = &b"abc"[..];
    assert_eq!(CStr::from_bytes_until_nul(bytes).map_or(bytes, CStr::to_bytes), b"abc");
}

#[derive(Clone, Copy)]
pub enum Part {
    Empty,
    Held { size: u32 },
}

/// The translator refuses this function: an arm sees nothing that its guard binds.
pub fn held_last(parts: [Part; 2]) -> u32 {
    let [_, Part::Held { size }] = parts else { return 0 };
    size
}

fn signed(digit: u8, sign: u8) -> usize {
    let bytes = [if sign == 1 { b'-' } else { b'+' }, b'0' + digit];
    std::str::from_utf8(if sign == 0 { &bytes[1..] } else { &bytes }).unwrap().len()
}

#[test]
fn arrays_and_literals_take_the_wanted_type() {
    assert_eq!((signed(3, 0), signed(3, 1)), (1, 2));
    for slot in 0..2 {
        let mut words = vec!["value"; 2];
        words[slot] = "-arch";
        assert_eq!(words.concat().len(), 10);
    }
}

fn stem(name: Option<&std::ffi::OsStr>) -> Option<&str> {
    let name = std::path::Path::new(name?).file_name()?.to_str()?;
    Some(match name.len().checked_sub(4) {
        Some(at) if name.get(at..).is_some_and(|end| end.eq_ignore_ascii_case(".exe")) => &name[..at],
        _ => name,
    })
}

fn chosen<T>(count: usize, read: impl Fn(usize) -> Option<T>) -> Option<T> {
    let mut last = None;
    for at in 0..count {
        let Some(found) = read(at) else { continue };
        last = Some(found);
    }
    last
}

fn last_long<'a>(words: &[&'a str], least: usize) -> Option<&'a str> {
    let read = |at: usize| Some(words[at]).filter(|word: &&str| word.len() >= least);
    chosen(words.len(), read)
}

#[test]
fn views_of_copies_leave_a_function() {
    for (path, want) in [("/bin/ld.EXE", Some("ld")), ("ld.lld", Some("ld.lld")), ("..", None)] {
        assert_eq!(stem(Some(std::ffi::OsStr::new(path))), want);
    }
    assert_eq!(stem(None), None);
    assert_eq!(last_long(&["one", "three", "four", "six"], 4), Some("four"));
    assert_eq!(last_long(&["one"], 4), None);
}

fn long(text: Option<&str>) -> bool {
    text.is_some_and(|text| text.len() > 3)
}

#[test]
fn a_kept_text_is_lent() {
    for (n, want) in [(2, false), (5, true)] {
        let made = Some(n).filter(|n| n % 2 < 2).map(|n| "x".repeat(n));
        assert_eq!(long(made.as_deref()), want);
        assert_eq!(made.as_deref().map(str::len), Some(n));
    }
    assert!(!long(None::<String>.as_deref()));
}

#[test]
fn arrays_in_arms_outlive_them() {
    let none: [&str; 0] = [];
    for (n, want) in [(0, 0), (1, 2), (2, 1)] {
        let first: &[&str] = if n == 1 { &["-m", "i386pep"] } else { &none };
        let second: &[&str] = match n {
            1 => &["a", "b"],
            2 => &["c"],
            _ => &none,
        };
        let third = if n == 1 { &["-m", "i386pep"][..] } else { &[] };
        assert_eq!(first, third);
        assert_eq!((first.len(), second.len()), (if n == 1 { 2 } else { 0 }, want));
        let all: Vec<&str> = first.iter().chain(second).copied().collect();
        assert_eq!(all.len(), first.len() + want);
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
struct RowId(u32);

impl RowId {
    fn index(self) -> usize {
        self.0 as usize
    }
}

#[derive(Clone, PartialEq, Debug)]
struct Row {
    name: String,
    size: u64,
}

impl std::ops::Index<RowId> for [Row] {
    type Output = Row;
    fn index(&self, id: RowId) -> &Row {
        &self[id.index()]
    }
}
impl std::ops::IndexMut<RowId> for [Row] {
    fn index_mut(&mut self, id: RowId) -> &mut Row {
        &mut self[id.index()]
    }
}
impl std::ops::Index<RowId> for Vec<Row> {
    type Output = Row;
    fn index(&self, id: RowId) -> &Row {
        &self[id.index()]
    }
}
impl std::ops::IndexMut<RowId> for Vec<Row> {
    fn index_mut(&mut self, id: RowId) -> &mut Row {
        &mut self[id.index()]
    }
}

struct Table {
    rows: Vec<Row>,
    asked: std::cell::Cell<u32>,
}

/// Not only a name for a part: it counts, and has a row for what is outside.
impl std::ops::Index<RowId> for Table {
    type Output = Row;
    fn index(&self, id: RowId) -> &Row {
        self.asked.set(self.asked.get() + 1);
        let last = self.rows.len() - 1;
        &self.rows[id.index().min(last)]
    }
}

/// The same for a type that Blood indexes itself.
impl std::ops::Index<RowId> for [u16] {
    type Output = u16;
    fn index(&self, id: RowId) -> &u16 {
        let back = self.len() - 1 - id.index();
        &self[back]
    }
}

fn rows() -> Vec<Row> {
    ["a", "b", "c"].iter().zip(1..).map(|(n, size)| Row { name: n.to_string(), size }).collect()
}

fn sizes(rows: &[Row], ids: &[RowId]) -> u64 {
    ids.iter().map(|&id| rows[id].size).sum()
}

fn grow(rows: &mut [Row], id: RowId) -> &mut u64 {
    let row = &mut rows[id];
    row.name.push('+');
    &mut row.size
}

#[test]
fn an_index_written_by_hand() {
    let mut list = rows();
    let mut next = 0;
    let mut id = || {
        next += 1;
        RowId(next)
    };
    list[id()].size += 10;
    list[id()].size *= 2;
    assert_eq!(next, 2);
    assert_eq!(list.iter().map(|r| r.size).collect::<Vec<_>>(), [1, 12, 6]);
    *grow(&mut list, RowId(0)) += 5;
    assert_eq!((list[RowId(0)].name.as_str(), sizes(&list, &[RowId(0), RowId(2)])), ("a+", 12));
    let row = &list[RowId(1)];
    assert_eq!((row.name.len(), row.size), (1, 12));
    list[RowId(2)] = Row { name: "z".into(), size: 0 };
    assert_eq!(list[2], Row { name: "z".into(), size: 0 });
    let table = Table { rows: list, asked: Default::default() };
    assert_eq!((table[RowId(9)].name.as_str(), table[RowId(0)].size, table.asked.get()), ("z", 6, 2));
    let words = [1u16, 2, 3];
    assert_eq!((words[..][RowId(0)], words[..][RowId(2)], words[0]), (3, 1, 1));
}

#[test]
#[should_panic(expected = "index out of bounds: the len is 3 but the index is 3")]
fn an_index_written_by_hand_is_checked() {
    let list = rows();
    assert_eq!(list[RowId(3)].size, 0);
}

struct Books {
    pages: std::collections::HashMap<Box<[u8]>, Row>,
    sold: std::collections::HashMap<u32, u64>,
}

impl Books {
    fn row(&mut self, name: &[u8]) -> &mut Row {
        self.pages.get_mut(name).unwrap()
    }

    fn sell(&mut self, id: u32) -> Option<u64> {
        let sold = self.sold.get_mut(&id)?;
        *sold += 1;
        Some(*sold)
    }
}

#[test]
fn a_value_in_a_map_is_changed_in_place() {
    let mut books = Books { pages: Default::default(), sold: Default::default() };
    for row in rows() {
        books.sold.insert(row.size as u32, 0);
        books.pages.insert(row.name.as_bytes().into(), row);
    }
    let name = b"b".to_vec();
    *books.pages.get_mut(name.as_slice()).unwrap() = Row { name: "new".into(), size: 7 };
    books.row(b"b").size += 1;
    books.row(b"a").name.push('!');
    assert_eq!((books.sell(2), books.sell(2), books.sell(9)), (Some(1), Some(2), None));
    for id in [1, 2, 9] {
        if let Some(sold) = books.sold.get_mut(&id) {
            *sold += 10;
        } else {
            books.sold.insert(id, 100);
        }
    }
    assert_eq!([1, 2, 3, 9].map(|id| books.sold[&id]), [10, 12, 0, 100]);
    let Some(row) = books.pages.get_mut(&b"c"[..]) else { panic!("no c") };
    row.size *= 5;
    let page = |name: &[u8]| (books.pages[name].name.as_str(), books.pages[name].size);
    assert_eq!((page(b"a"), page(b"b"), page(b"c")), (("a!", 1), ("new", 8), ("c", 15)));
}

#[test]
#[should_panic(expected = "called `Option::unwrap()` on a `None` value")]
fn a_value_that_a_map_does_not_have() {
    let mut books = Books { pages: Default::default(), sold: Default::default() };
    books.row(b"b").size += 1;
}

/// Blood's trees lend no value to change: it is taken out and put back.
fn sell_in_order(sold: &mut std::collections::BTreeMap<u32, u64>, id: u32) {
    *sold.get_mut(&id).unwrap() += 1;
}

#[test]
fn a_value_in_a_tree() {
    let mut sold = std::collections::BTreeMap::from([(1, 1)]);
    sell_in_order(&mut sold, 1);
    assert_eq!(sold[&1], 2);
}

/// The table's values may be views.
#[test]
fn a_reference_in_a_map() {
    let words = ["one".to_string(), "two".to_string()];
    let mut map = std::collections::HashMap::from([(1u8, words[0].as_str())]);
    *map.get_mut(&1).unwrap() = &words[1];
    assert_eq!(map[&1], "two");
}

fn moved(range: std::ops::Range<usize>, to: usize) -> [u8; 6] {
    let mut bytes = *b"abcdef";
    bytes.copy_within(range, to);
    bytes
}

#[test]
fn a_part_copied_over_another() {
    assert_eq!((&moved(0..4, 1), &moved(2..6, 0), &moved(3..3, 6)), (b"aabcdf", b"cdefef", b"abcdef"));
    let mut words = vec![1u32, 2, 3, 4];
    words[1..].copy_within(1.., 0);
    assert_eq!(words, [1, 3, 4, 4]);
    let end = words.len() - 1;
    words.copy_within(..end, 1);
    assert_eq!(words, [1, 1, 3, 4]);
    words.copy_within(..=1, 2);
    assert_eq!(words, [1, 1, 1, 1]);
}

#[test]
#[should_panic(expected = "dest is out of bounds")]
fn a_part_copied_too_far() {
    moved(1..4, 4);
}

#[test]
#[should_panic(expected = "range end index 7 out of range for slice of length 6")]
fn a_part_that_is_not_there() {
    moved(1..7, 0);
}

impl Books {
    fn find(&mut self, name: &[u8]) -> Option<&mut Row> {
        self.pages.get_mut(name)
    }

    fn find_sold(&mut self, id: u32) -> Option<&mut u64> {
        let id = id + 1;
        self.sold.get_mut(&id)
    }
}

#[test]
fn a_value_in_a_map_from_a_function() {
    let mut books = Books { pages: Default::default(), sold: [(5, 50)].into_iter().collect() };
    books.pages.insert(b"b"[..].into(), rows().remove(1));
    if let Some(row) = books.find(b"b") {
        row.size += 1;
    }
    assert!(books.find(b"c").is_none());
    *books.find_sold(4).unwrap() += 1;
    assert_eq!((books.pages[&b"b"[..]].size, books.sold[&5]), (3, 51));
}

#[test]
fn a_value_in_a_map_as_a_condition() {
    let mut next: std::collections::HashMap<u32, u32> = (0..4).map(|i| (i, i + 1)).collect();
    let (mut at, mut steps) = (0, 0);
    while let Some(to) = next.get_mut(&at) {
        at = *to;
        *to += 10;
        steps += 1;
    }
    assert_eq!((at, steps, next[&0], next[&3]), (4, 4, 11, 14));
    for id in 0..6 {
        let small = id < 3;
        if small
            && let Some(to) = next.get_mut(&id)
            && *to != 12
        {
            *to = 0;
        } else if let Some(to) = next.get_mut(&(id - 2)) {
            *to += 100;
        }
    }
    assert_eq!([0, 1, 2, 3].map(|id| next[&id]), [0, 112, 100, 114]);
}

struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Reader<'_> {
    /// Every way out of the loop is a `return`.
    fn word(&mut self) -> Option<&'static str> {
        let mut end = None;
        loop {
            let word = match self.bytes[self.at] {
                b'a' => "a",
                _ if self.at == 0 => return None,
                _ => {
                    end.get_or_insert(self.at);
                    self.at -= 1;
                    continue;
                }
            };
            self.at = end.unwrap_or(self.at + 1);
            return Some(word);
        }
    }
}

fn step(at: &mut u64) -> Result<u64, String> {
    *at += 1;
    if *at > 100 { Err("too far".to_owned()) } else { Ok(*at) }
}

fn sum(at: &mut u64, last: u64) -> Result<u64, String> {
    let mut sum = 0;
    loop {
        let (code, more) = match step(at)? {
            1 => {
                step(at)?;
                continue;
            }
            n if n == last => return Ok(sum),
            n => (n, sum + 1),
        };
        sum += code + more;
    }
}

#[test]
fn loops_that_only_return() {
    let mut reader = Reader { bytes: b"xabc", at: 3 };
    assert_eq!((reader.word(), reader.at), (Some("a"), 3));
    reader.at = 0;
    assert_eq!(reader.word(), None);
    assert_eq!((sum(&mut 0, 5), sum(&mut 0, 200)), (Ok(13), Err("too far".to_owned())));
}

#[test]
fn pieces_from_the_back() {
    let file = |path: &str| path.as_bytes().rsplit(|&b| b == b'/').next().map(<[u8]>::len);
    assert_eq!((file("a/bcd"), file("ab"), file("a/"), file("")), (Some(3), Some(2), Some(0), Some(0)));
    let parts: Vec<&[u8]> = b"/a//b".rsplit(|&b| b == b'/').collect();
    assert_eq!(parts, [&b"b"[..], b"", b"a", b""]);
    let code = [9, 1, 2, 3, 4, 5, 6];
    let mut halves = code.rchunks_exact(2).map(|half| half[0] * 10 + half[1]);
    assert_eq!(halves.next(), Some(56));
    assert_eq!(halves.clone().take_while(|half| *half > 12).count(), 1);
    assert_eq!((halves.next(), halves.next(), halves.next()), (Some(34), Some(12), None));
    assert_eq!(code.rchunks_exact(3).map(|three| three[0]).collect::<Vec<_>>(), [4, 1]);
    assert_eq!(code[..1].rchunks_exact(2).count(), 0);
}

#[test]
fn iterators_in_order() {
    let order = |a: &[u8], b: &[u8]| a.iter().map(|x| x / 2).cmp(b.iter().map(|x| x / 2));
    assert_eq!((order(b"", b""), order(b"", b"a"), order(b"a", b"")), (Equal, Less, Greater));
    assert_eq!((order(b"bz", b"cz"), order(b"bzz", b"cz"), order(b"bz", b"cza")), (Equal, Greater, Less));
    assert_eq!((order(b"bzz", b"xz"), order(b"xz", b"bzzz")), (Less, Greater));
}

#[test]
fn bytes_shown_as_text() {
    let bytes = [0, 9, 10, 13, 31, 32, b'"', b'\'', b'\\', b'a', 126, 127, 128, 255];
    assert_eq!(format!("<{}>", bytes.escape_ascii()), r#"<\x00\t\n\r\x1f \"\'\\a~\x7f\x80\xff>"#);
    let (one, two) = (b"a\n".escape_ascii(), b"".escape_ascii());
    assert_eq!(format!("{one}{two}{one}"), r"a\na\n");
}

struct Pc(Wrapping<u64>);

impl Pc {
    fn at(address: u64, bias: u64) -> Self {
        Self(Wrapping(address) + Wrapping(bias))
    }
    fn distance(&self, target: u64) -> i64 {
        (Wrapping(target) - self.0).0 as i64
    }
}

#[test]
fn numbers_that_wrap() {
    let pc = Pc::at(u64::MAX, 5);
    assert_eq!((pc.0.0, pc.distance(1), pc.distance(10)), (4, -3, 6));
    let small = Wrapping(200u8) + Wrapping(100);
    let mask = Wrapping(!0xf);
    assert_eq!(((small & mask).0, (small * Wrapping(9)).0), (32, 140));
}

#[test]
fn arrays_and_tuples() {
    let sizes: [u64; 2] = (3, 4).into();
    let pair: (u64, u64) = [sizes[1], sizes[0]].into();
    assert_eq!((sizes, pair, <[u8; 3]>::from((1, 2, 3))), ([3, 4], (4, 3), [1, 2, 3]));
    let names = ["a".to_owned(), "bcd".to_owned()];
    assert_eq!(names.each_ref().map(String::as_str), ["a", "bcd"]);
    assert_eq!(names.each_ref().map(|name| name.len()), [1, 3]);
}

#[test]
fn groups_of_neighbours() {
    let rows = [(1, 'a'), (1, 'b'), (2, 'c'), (1, 'd')];
    let sizes: Vec<_> = rows.chunk_by(|a, b| a.0 == b.0).map(|group| (group[0].1, group.len())).collect();
    assert_eq!(sizes, [('a', 2), ('c', 1), ('d', 1)]);
    let ordered: Vec<usize> = [3, 4, 4, 1, 2].chunk_by(|a, b| a <= b).map(<[i32]>::len).collect();
    assert_eq!(ordered, [3, 2]);
    assert_eq!(rows[..0].chunk_by(|a, b| a == b).count(), 0);
    let mut twice = vec![1, 2];
    twice.extend_from_within(..);
    assert_eq!(twice, [1, 2, 1, 2]);
}

#[test]
fn small_letters() {
    let (mut count, mut sum) = (0u64, 0u64);
    for c in ('\0'..='\u{D7FF}').chain('\u{E000}'..='\u{10FFFF}') {
        c.to_lowercase().enumerate().for_each(|(i, d)| {
            count += 1;
            sum = sum.wrapping_mul(31).wrapping_add(u64::from(u32::from(d)) + i as u64);
        });
    }
    assert_eq!((count, sum), (1112065, 17989187364998678633));
    assert_eq!('É'.to_lowercase().next().map_or(0, u32::from), 0xe9);
    assert_eq!((b"aB\xc9".to_ascii_lowercase(), b"aB\xe9"[..].to_ascii_uppercase()), (b"ab\xc9".to_vec(), b"AB\xe9".to_vec()));
}

#[test]
fn whole_chunks_changed() {
    let mut bytes = [0; 7];
    for (i, pair) in bytes.chunks_exact_mut(2).enumerate() {
        pair[1] = i as u8 + 1;
    }
    for pair in bytes.chunks_exact_mut(3).take(1) {
        pair[..1].fill(9);
    }
    assert_eq!(bytes, [9, 1, 0, 2, 0, 3, 0]);
}

fn emptied(entry: &mut [u8]) -> Result<usize, String> {
    let (code, rest) = entry.split_first_mut().ok_or("truncated")?;
    if rest.is_empty() {
        *code = 2;
        return Ok(1);
    }
    *code = rest[0] + 1;
    rest.fill(7);
    Ok(rest.len())
}

fn ends(entry: &mut [u8]) -> Option<u8> {
    let (last, rest) = entry.split_last_mut()?;
    *last = rest.first().copied()?;
    rest[0] = 1;
    Some(*last)
}

#[test]
fn first_and_rest() {
    let (mut one, mut three) = ([1], [1, 5, 3]);
    assert_eq!((emptied(&mut []), emptied(&mut one), emptied(&mut three)), (Err("truncated".to_owned()), Ok(1), Ok(2)));
    assert_eq!((one, three), ([2], [6, 7, 7]));
    assert_eq!((ends(&mut []), ends(&mut one), ends(&mut three)), (None, None, Some(6)));
    assert_eq!((one, three), ([2], [1, 7, 6]));
}

fn from_the_front(mut list: &mut [u8]) {
    while let Some((first, rest)) = list.split_first_mut() {
        *first = rest.len() as u8;
        list = rest;
    }
}

fn from_the_back(mut list: &mut [u8]) -> u8 {
    let mut count = 0;
    while let Some((last, rest)) = list.split_last_mut() {
        *last = count;
        count += 1;
        list = rest;
    }
    count
}

fn one_end(list: &mut [u8], back: bool) -> u8 {
    if back {
        match list.split_last_mut() {
            Some((last, rest)) => {
                *last = 1;
                rest.fill(3);
            }
            None => return 9,
        }
    } else {
        let Some((first, rest)) = list.split_first_mut() else { return 8 };
        *first = 1;
        rest.fill(4);
    }
    list[0]
}

#[test]
fn item_by_item() {
    let (mut list, mut one) = ([5; 3], [5]);
    from_the_front(&mut list);
    assert_eq!(list, [2, 1, 0]);
    assert_eq!((from_the_back(&mut list), list), (3, [2, 1, 0]));
    assert_eq!((one_end(&mut list, true), list), (3, [3, 3, 1]));
    assert_eq!((one_end(&mut list, false), list), (1, [1, 4, 4]));
    assert_eq!((one_end(&mut one, true), one_end(&mut [], true), one_end(&mut [], false)), (1, 9, 8));
}

fn name_and_dir<'a>(parts: &[(u8, &'a str)]) -> (Option<&'a str>, Option<&'a str>, usize) {
    let (mut name, mut dir) = (None, None);
    let (mut names, mut dirs) = (0, 0);
    for &(kind, text) in parts {
        let (value, count) = if kind < 2 { (&mut name, &mut names) } else { (&mut dir, &mut dirs) };
        match text.split_once('=') {
            Some((_, part)) => *value = Some(part),
            None if text.is_empty() => *value = None,
            None => {}
        }
        *count += 1;
    }
    (name, dir, names * 10 + dirs)
}

#[test]
fn one_of_two_texts() {
    let owned = "a=b".to_owned();
    assert_eq!(name_and_dir(&[(1, &owned), (2, "x=y"), (2, "z")]), (Some("b"), Some("y"), 12));
    assert_eq!(name_and_dir(&[(1, "a=b"), (2, "x=y"), (0, "")]), (None, Some("y"), 21));
}

fn two_texts(swap: bool, a: &str, b: &str) -> (String, String, u32, u32) {
    let (mut a, mut b, mut m, mut n) = (a.to_owned(), b.to_owned(), 1, 2);
    let (mut x, mut y) = (String::new(), String::new());
    let (text, to) = if swap { (&mut a, &mut x) } else { (&mut b, &mut y) };
    text.push('!');
    to.push_str("to");
    let (p, q) = if swap { (&mut m, &mut n) } else { (&mut n, &mut m) };
    *p += 10;
    *q *= 7;
    a.push_str(&x);
    b.push_str(&y);
    (a, b, m, n)
}

/// The translator refuses this function.
pub fn crossed(swap: bool) -> (String, String) {
    let (mut a, mut b) = (String::new(), String::new());
    let (x, y) = if swap { (&mut a, &mut b) } else { (&mut b, &mut a) };
    x.push('x');
    y.push('y');
    (a, b)
}

#[test]
fn both_chosen() {
    assert_eq!(two_texts(true, "a", "b"), ("a!to".into(), "b".into(), 11, 14));
    assert_eq!(two_texts(false, "a", "b"), ("a".into(), "b!to".into(), 7, 12));
}

fn middles(set: &mut [u8], width: usize) {
    let tuples = &mut set[2..];
    let before = tuples.len() - width;
    for tuple in tuples[..before].chunks_exact_mut(width) {
        tuple[tuple.len() / 2] = 1;
        tuple[1..][1] += 5;
    }
}

fn is_there(test: impl Fn(usize) -> bool, n: usize) -> bool {
    test(n)
}

fn sorted_late(given: &[usize]) -> impl FnMut(usize) -> bool {
    let mut given = given.to_vec().into_iter();
    let mut sorted = None;
    move |n| {
        let sorted = sorted.get_or_insert_with(|| {
            let mut values: Vec<_> = given.by_ref().collect();
            values.sort_unstable();
            values
        });
        sorted.first() == Some(&n)
    }
}

fn asks(mut test: impl FnMut(usize) -> bool) -> (bool, bool) {
    (test(1), test(3))
}

fn same_part(all: &[u8], n: usize) -> Option<bool> {
    let sum = [all[0], 2];
    if sum != all.get(n..n + 2)? {
        return Some(false);
    }
    Some(true)
}

fn in_a_row(all: &[u8], at: usize) -> Option<(u8, usize, bool)> {
    let row = &all.as_chunks::<4>().0[at];
    let from = usize::from(row[0]);
    Some((*row.get(from)?, row.get(from..)?.len(), row.get(1..3)? == [2, 3]))
}

#[test]
fn parts_and_captures() {
    let all = [1, 2, 3, 4, 3, 2, 1, 0, 4, 0, 0, 0];
    assert_eq!([0, 1, 2].map(|at| in_a_row(&all, at)), [Some((2, 3, true)), Some((0, 1, false)), None]);
    let mut set = [0; 11];
    middles(&mut set, 3);
    assert_eq!(set, [0, 0, 0, 1, 5, 0, 1, 5, 0, 0, 0]);
    assert_eq!(asks(sorted_late(&[3, 1, 2])), (true, false));
    assert!(is_there(|n| n == 2, 2));
    assert_eq!([same_part(&[1, 2, 1], 0), same_part(&[1, 2, 1], 1), same_part(&[1, 2, 1], 2)], [Some(true), Some(false), None]);
}

/// A guard over a part of a list.
fn kind(bytes: &[u8]) -> u32 {
    let head = [bytes[1], bytes[2], bytes[3]];
    match u32::from(bytes[0]) {
        0 => 1,
        3 | 4 if head[1..] == [0u8; 2] => 2,
        n if head[..2] != [1, 1] => n,
        _ => 3,
    }
}

#[test]
fn parts_in_guards() {
    let all = [[0, 1, 1, 1], [3, 9, 0, 0], [4, 1, 1, 0], [4, 1, 2, 0], [7, 0, 0, 0]];
    assert_eq!(all.map(|bytes| kind(&bytes)), [1, 2, 3, 4, 7]);
}
