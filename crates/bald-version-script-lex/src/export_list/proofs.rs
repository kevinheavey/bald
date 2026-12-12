#![allow(suspicious_double_ref_op, reason = "a static reference models Arc in the bounded text fixture")]
// Use a checked spare capacity and record spans instead of owning text.
// The parser still chooses the cuts, counts, write slices and publication.
use self as bald_execution;
use self as memchr;
use super::{mangled, name_byte, skip, space};
// The two-run fixture has three cuts and at most two items in every
// other queue. Keep allocations and reallocations outside the model.
#[derive(Clone)]
pub(super) struct Vec<T> {
    data: [Option<T>; 3],
    n: usize,
}
impl<T> Vec<T> {
    fn new() -> Self {
        Self { data: [const { None }; 3], n: 0 }
    }
    fn with_capacity(n: usize) -> Self {
        assert!(n <= 3);
        Self::new()
    }
    fn push(&mut self, item: T) {
        self.data[self.n] = Some(item);
        self.n += 1;
    }
    fn iter(&self) -> impl Iterator<Item = &T> {
        self.data[..self.n].iter().map(|x| x.as_ref().unwrap())
    }
    fn into_iter(self) -> impl Iterator<Item = T> {
        assert!(self.n == 2);
        let [Some(a), Some(b), None] = self.data else { panic!("missing worker") };
        [a, b].into_iter()
    }
    fn len(&self) -> usize {
        self.n
    }
    fn is_empty(&self) -> bool {
        self.n == 0
    }
}
impl<T> FromIterator<T> for Vec<T> {
    fn from_iter<I: IntoIterator<Item = T>>(items: I) -> Self {
        let mut out = Self::new();
        for item in items {
            out.push(item);
        }
        out
    }
}
impl Vec<usize> {
    fn last(&self) -> Option<&usize> {
        self.data[self.n.checked_sub(1)?].as_ref()
    }
    fn windows(&self, width: usize) -> impl Iterator<Item = [usize; 2]> + '_ {
        assert!(width == 2);
        self.data[..self.n].windows(2).map(|pair| [pair[0].unwrap(), pair[1].unwrap()])
    }
}
impl<'a> IntoIterator for &'a Vec<usize> {
    type Item = &'a usize;
    type IntoIter = std::array::IntoIter<&'a usize, 2>;
    fn into_iter(self) -> Self::IntoIter {
        assert!(self.n == 2);
        [self.data[0].as_ref().unwrap(), self.data[1].as_ref().unwrap()].into_iter()
    }
}
macro_rules! vec {
    ($item:expr) => {{
        let mut v = Vec::new();
        v.push($item);
        v
    }};
}

// The header is fixed. Compare its longest token in two pieces to keep
// the libc memcmp bound independent of the production runs.
fn expect(b: &[u8], at: usize, token: &[u8]) -> Option<usize> {
    let at = skip(b, at);
    let (a, z) = token.split_at(token.len() / 2);
    let input = b.get(at..at + token.len())?;
    (input.starts_with(a) && input.ends_with(z)).then_some(at + token.len())
}

const RUN: usize = 2;
fn parallelism() -> usize {
    2
}
fn each_on_thread<I, T>(items: Vec<I>, work: impl Fn(I) -> T) -> Vec<Option<T>> {
    items.into_iter().map(|item| Some(work(item))).collect()
}
fn memchr(byte: u8, input: &[u8]) -> Option<usize> {
    input.iter().position(|&b| b == byte)
}
fn memchr_iter(byte: u8, input: &[u8]) -> impl Iterator<Item = usize> + '_ {
    input.iter().enumerate().filter_map(move |(i, &b)| (b == byte).then_some(i))
}
type Arc<T> = &'static T;
struct Segment;
impl Segment {
    unsafe fn new(_: Arc<dyn Send + Sync>, _: &[u8]) -> Arc<Self> {
        &Segment
    }
}
struct Text;
impl Text {
    fn shared(_: &Arc<Segment>, start: usize, len: usize) -> (usize, usize) {
        (start, len)
    }
}
#[derive(Clone, Copy)]
pub(super) struct Name(usize, usize);
impl Name {
    unsafe fn from_utf8_unchecked((start, len): (usize, usize)) -> Self {
        Self(start, len)
    }
}
#[derive(Clone, Copy)]
pub(super) enum Pattern {
    Exact(Name),
    Any,
}
impl Pattern {
    fn owned_is_exact(_: &[u8], _: bool) -> bool {
        panic!("only mangled or digit-leading names")
    }
}
#[derive(Clone, Copy)]
struct MaybeUninit<T>(Option<T>);
impl<T> MaybeUninit<T> {
    fn write(&mut self, value: T) {
        assert!(self.0.replace(value).is_none());
    }
    unsafe fn assume_init_drop(&mut self) {
        assert!(self.0.take().is_some());
    }
}
pub(super) struct Globals([MaybeUninit<Pattern>; 2], usize, usize);
impl Globals {
    fn with_capacity(n: usize) -> Self {
        assert!(n <= 2);
        Self([MaybeUninit(None); 2], n, 0)
    }
    fn spare_capacity_mut(&mut self) -> &mut [MaybeUninit<Pattern>] {
        &mut self.0[..self.1]
    }
    unsafe fn set_len(&mut self, n: usize) {
        assert!(self.2 == 0 && n == self.1 && self.0.iter().all(|slot| slot.0.is_some()));
        self.2 = n;
    }
    fn is_empty(&self) -> bool {
        self.2 == 0
    }
}
impl Drop for Globals {
    fn drop(&mut self) {
        // A declined list must clean up even the completed worker.
        for i in 0..2 {
            assert!(self.0[i].0.is_some() == (i < self.2));
        }
    }
}
include!("runs.rs");

#[kani::proof]
#[kani::unwind(4)]
fn split_runs_write_only_complete_export_lists() {
    let mut input = *b"{global:ab;c;};";
    let letter = || b'a' + (kani::any::<u8>() & 15);
    for i in 8..10 {
        input[i] = letter();
    }
    if kani::any() {
        input[8] = b'1';
    }
    input[11] = if kani::any() { letter() } else { b'2' };
    if kani::any() {
        input[12] = letter();
    }
    let valid = input[8] != b'1' && input[11] != b'2' && input[12] == b';';
    let keep: Arc<dyn Send + Sync> = &();
    // SAFETY: the fixture retains only indices into this live input.
    let result = unsafe { parse(&input, &keep, kani::any()) };
    assert!(result.is_some() == valid);
    if let Some((rows, locals)) = result {
        assert!(locals.is_empty() && rows.2 == 2);
        // Serial scan, one delimiter at a time from the unpartitioned text.
        let mut start = 8;
        for i in 0..2 {
            let len = input[start..13].iter().position(|&b| b == b';').unwrap();
            let Some(Pattern::Exact(Name(pos, n))) = rows.0[i].0 else { panic!() };
            assert!(pos == start && len == n);
            start += len + 1;
        }
        assert!(start == 13);
    }
    kani::cover!(valid, "delimiter at split with two complete runs");
    kani::cover!(input[8] != b'1' && input[12] != b';', "unterminated second run");
    kani::cover!(input[8] == b'1' && input[11] != b'2' && input[12] == b';', "discard the completed second run");
}
