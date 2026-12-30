//! `bytemuck`: values as their bytes in memory, and back.
use bytemuck::{Pod, Zeroable};

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Header {
    magic: [u8; 4],
    kind: u16,
    flags: i16,
    at: u64,
    parts: [Part; 2],
    delta: i64,
}
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Part {
    id: u32,
    low: i8,
    high: u8,
    words: Word,
}
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Word(u16);
// Not in the order that they are written in.
#[repr(C, packed)]
#[derive(Clone, Copy, PartialEq, Eq)]
struct Tight {
    a: u8,
    b: u32,
    c: u16,
}
unsafe impl Zeroable for Header {}
unsafe impl Pod for Header {}
unsafe impl Zeroable for Part {}
unsafe impl Pod for Part {}
unsafe impl Zeroable for Word {}
unsafe impl Pod for Word {}
unsafe impl Zeroable for Tight {}
unsafe impl Pod for Tight {}

fn header() -> Header {
    Header {
        magic: *b"\x7fELF",
        kind: 0x1234,
        flags: -2,
        at: 0x0102_0304_0506_0708,
        parts: [
            Part { id: 0xdead_beef, low: -128, high: 255, words: Word(0xa0b0) },
            Part { id: 1, low: 127, high: 0, words: Word(9) },
        ],
        delta: i64::MIN + 5,
    }
}

#[test]
fn there_and_back() {
    let header = header();
    let bytes = bytemuck::bytes_of(&header);
    assert_eq!(bytes.len(), 40);
    assert_eq!(bytes[..8], [0x7f, b'E', b'L', b'F', 0x34, 0x12, 0xfe, 0xff]);
    assert_eq!(bytes[8..16], [8, 7, 6, 5, 4, 3, 2, 1]);
    assert_eq!(bytes[16..24], [0xef, 0xbe, 0xad, 0xde, 0x80, 0xff, 0xb0, 0xa0]);
    let mut moved = vec![7u8; 3];
    moved.extend_from_slice(bytes);
    let again: Header = bytemuck::pod_read_unaligned(&moved[3..]);
    assert_eq!(again, header);
    let zero = Header::zeroed();
    assert!(bytemuck::bytes_of(&zero).iter().all(|&b| b == 0));
    assert_eq!(zero.parts[1].words, Word(0));
}

#[test]
fn packed() {
    let tight = Tight { a: 1, b: 0x0605_0403, c: 0x0807 };
    let bytes = bytemuck::bytes_of(&tight);
    assert_eq!(bytes, [1, 3, 4, 5, 6, 7, 8]);
    let again: Tight = bytemuck::pod_read_unaligned(bytes);
    assert!(again == tight);
}

#[test]
fn sizes_that_are_wrong() {
    let bytes = [1u8, 2, 3, 4, 5];
    assert_eq!(bytemuck::try_pod_read_unaligned::<u32>(&bytes[1..]), Ok(0x0504_0302));
    let wrong = bytemuck::try_pod_read_unaligned::<u32>(&bytes);
    assert_eq!(wrong, Err(bytemuck::PodCastError::SizeMismatch));
    assert_eq!(wrong.map_err(|e| format!("{e} {e:?}")), Err("SizeMismatch SizeMismatch".to_owned()));
}
#[test]
#[should_panic(expected = "pod_read_unaligned>SizeMismatch")]
fn too_short() {
    let bytes = [1u8, 2, 3];
    let _: u32 = bytemuck::pod_read_unaligned(&bytes);
}

/// The bytes leave the function that makes them.
fn bytes(words: &[u32]) -> &[u8] {
    bytemuck::cast_slice(words)
}
#[test]
fn slices() {
    let words = [1u32, 0x0a0b_0c0d, u32::MAX];
    assert_eq!(bytes(&words), [1, 0, 0, 0, 13, 12, 11, 10, 255, 255, 255, 255]);
    assert_eq!(bytes(&words[..0]), []);
    let signed: &[i32] = bytemuck::cast_slice(&words);
    assert_eq!(signed, [1, 0x0a0b_0c0d, -1]);
    let halves: &[u16] = bytemuck::cast_slice(&words[1..]);
    assert_eq!(halves, [0x0c0d, 0x0a0b, 0xffff, 0xffff]);
    let parts = header().parts;
    assert_eq!(bytemuck::cast_slice::<Part, u8>(&parts)[8..], [1, 0, 0, 0, 127, 0, 9, 0]);
    let fours: &[[u8; 4]] = bytemuck::cast_slice(&[1u8, 2, 3, 4, 5, 6, 7, 8]);
    assert_eq!(fours, [[1, 2, 3, 4], [5, 6, 7, 8]]);
    let mut out = [0u8; 9];
    out[1..].copy_from_slice(bytemuck::cast_slice(&[0x0102_0304_0506_0708u64]));
    assert_eq!(out, [0, 8, 7, 6, 5, 4, 3, 2, 1]);
}
#[test]
#[should_panic(expected = "cast_slice>OutputSliceWouldHaveSlop")]
fn a_rest() {
    let bytes = [1u8, 2, 3, 4, 5];
    let fours: &[[u8; 4]] = bytemuck::cast_slice(&bytes);
    assert_eq!(fours.len(), 1);
}
#[test]
fn values() {
    let word: u32 = bytemuck::cast([1u8, 2, 3, 4]);
    assert_eq!(word, 0x0403_0201);
    let pair: [u32; 2] = bytemuck::cast(0x0102_0304_0506_0708u64);
    assert_eq!(pair, [0x0506_0708, 0x0102_0304]);
    let long: [u8; 16] = bytemuck::cast(0x0f0e_0d0c_0b0a_0908_0706_0504_0302_0100u128);
    assert_eq!(long, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]);
}

/// Rows that may leave a rest.
fn rows(bytes: &[u8]) -> Option<&[Tight]> {
    bytemuck::try_cast_slice(bytes).ok()
}
fn last(bytes: &[u8]) -> Option<u32> {
    let rows = rows(bytes)?;
    Some(rows.last()?.b)
}
#[test]
fn rows_and_a_rest() {
    let bytes = [1, 3, 4, 5, 6, 7, 8, 2, 1, 0, 0, 1, 9, 9, 7];
    assert_eq!(rows(&bytes[..14]).map(|rows| rows.len()), Some(2));
    assert_eq!((last(&bytes[..14]), last(&bytes), last(&[])), (Some(0x0100_0001), None, None));
    let fours = bytemuck::try_cast_slice::<u8, [u8; 4]>(&bytes);
    assert_eq!(fours, Err(bytemuck::PodCastError::OutputSliceWouldHaveSlop));
    let halves = bytemuck::try_cast_slice::<[u8; 2], [u8; 4]>(&[[1, 2], [3, 4], [5, 6]]);
    assert!(halves.is_err());
}

/// Whether the bytes are aligned depends on where they are.
pub fn aligned(bytes: &[u8]) -> bool {
    bytemuck::try_cast_slice::<u8, u32>(bytes).is_ok()
}

const fn squares<const N: usize>() -> [u16; N] {
    let mut out = [0; N];
    let mut i = 0;
    while i < N {
        out[i] = (i * i) as u16;
        i += 1;
    }
    out
}
struct Named {
    name: &'static str,
    codes: &'static [u8],
    pair: (i8, u64),
}
static SQUARES: [u16; 20] = squares();
static NAMED: [Named; 2] = [
    Named { name: "a\"é", codes: b"\0\x7f", pair: (-1, u64::MAX) },
    Named { name: "", codes: &[], pair: (i8::MIN, 0) },
];
static ROW: &[u16] = &squares::<3>();
static HIGH: &[u8] = b"\0\xff";
#[test]
fn statics() {
    assert_eq!((SQUARES[19], SQUARES.len()), (361, 20));
    let shown: Vec<_> = NAMED.iter().map(|n| (n.name, n.codes, n.pair)).collect();
    assert_eq!(shown, [("a\"é", &b"\0\x7f"[..], (-1, u64::MAX)), ("", &[], (-128, 0))]);
    assert_eq!((ROW, HIGH), (&[0u16, 1, 4][..], &[0u8, 255][..]));
}

#[derive(Clone, Copy, PartialEq, Debug)]
#[repr(u8)]
enum State {
    Done = 2,
    New = 0,
}
// SAFETY: `New` is all zeros.
unsafe impl bytemuck::Zeroable for State {}
#[test]
fn an_enum_of_zeros() {
    let state: State = bytemuck::Zeroable::zeroed();
    assert_eq!((state, State::Done as u8), (State::New, 2));
}

fn wide(n: usize) -> u8 {
    if n >= 4 && std::is_x86_feature_detected!("avx512f") {
        // SAFETY: the feature was just found.
        return unsafe { std::arch::x86_64::_mm512_reduce_add_epi32(std::arch::x86_64::_mm512_set1_epi32(0)) as u8 };
    }
    0
}
fn narrow() -> &'static str {
    if !std::is_x86_feature_detected!("avx512f") {
        return "no";
    }
    "yes"
}
#[test]
fn the_cpu() {
    assert_eq!((wide(9), wide(1)), (0, 0));
    assert!(["no", "yes"].contains(&narrow()));
}

#[test]
fn small_functions() {
    assert_eq!(
        (b" \t a b\n".trim_ascii(), b" \x0b ".trim_ascii(), b" a ".trim_ascii_start()),
        (&b"a b"[..], &b"\x0b"[..], &b"a "[..])
    );
    let bounds: Vec<bool> = (0..6).map(|i| "a\u{e9}b".is_char_boundary(i)).collect();
    assert_eq!(bounds, [true, true, false, true, true, false]);
    let turn = 1i128 << 64;
    assert_eq!(((-1i128).rem_euclid(turn), (-1i128).rem_euclid(-turn), 5i128.rem_euclid(-3)), (turn - 1, turn - 1, 2));
    assert_eq!((-turn).rem_euclid(turn), 0);
}

static NAMES: [&str; 3] = names();
const fn names() -> [&'static str; 3] {
    ["-a", "-b", "c"]
}
#[test]
fn lists_of_texts() {
    let words = ["-a".to_owned(), "-d".to_owned()];
    let known: Vec<bool> = words.iter().map(|w| NAMES.contains(&w.as_str())).collect();
    assert_eq!(known, [true, false]);
    let mut all = 0;
    for (at, parts) in [(1u64, vec![(2u64, &b"\"[..]"[..]), (3, &[][..])]), (4, vec![(5, b"xy")])] {
        all += at + parts.iter().map(|(n, b)| n * b.len() as u64).sum::<u64>();
    }
    assert_eq!(all, 25);
    let shown: Vec<String> = [12.25, 12.75, -0.04, 1e21].iter().map(|x| format!("<{x:.1}>")).collect();
    assert_eq!(shown, ["<12.2>", "<12.8>", "<-0.0>", "<1000000000000000000000.0>"]);
    assert_eq!(format!("{:.0} {:.3}", 2.5f64, 1.0 / 3.0), "2 0.333");
}

type Change = fn(&mut Vec<Vec<u8>>);
#[test]
fn bytes_from_one_of_two() {
    let changes: &[(u64, Change)] = &[(2, |l| l.push(b"".to_vec())), (3, |l| l.push(b"abc".to_vec()))];
    let (names, mut out, none) = (vec![7u8, 8], Vec::new(), &b""[..]);
    for (at, (more, change)) in changes.iter().enumerate() {
        let mut parts = vec![none.to_vec()];
        change(&mut parts);
        let body = if at == 0 { &names } else { &parts[1] };
        out.extend(body);
        out.extend_from_slice(body);
        assert_eq!(body.len() as u64, *more);
    }
    assert_eq!(out, b"\x07\x08\x07\x08abcabc");
}

fn sorted<T>(rows: &[T], number: impl Fn(&T) -> u16) -> Vec<&T> {
    let mut rows: Vec<&T> = rows.iter().collect();
    rows.sort_by_key(|row| number(row));
    rows
}
#[test]
fn references_to_tuples() {
    let rows: [(u16, &[u8]); 3] = [(3, b"c"), (1, b"abc"), (3, b"")];
    let sorted = sorted(&rows, |&(n, _)| n);
    let mut long = Vec::new();
    for row in &rows {
        if !row.1.is_empty() {
            long.push(row);
        }
    }
    assert_eq!(long.len() as u16 + long[1].0, 3);
    assert_eq!(sorted.iter().map(|(n, b)| *n as usize * 10 + b.len()).collect::<Vec<_>>(), [13, 31, 30]);
}
