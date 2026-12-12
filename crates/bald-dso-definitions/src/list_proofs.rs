use super::KeyList;
use std::mem::MaybeUninit;

// Each outer list contributes zero or one base name and zero or one
// versioned name. Native tests also cover arena retention and run building.
struct Column<T>(Option<T>);
impl<T> Column<T> {
    fn len(&self) -> usize {
        usize::from(self.0.is_some())
    }
}
impl<'a, T> IntoIterator for &'a Column<T> {
    type Item = &'a T;
    type IntoIter = std::option::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}
type Run<'a> = (Column<&'a [u8]>, Column<u32>, Column<(usize, usize, u32)>, &'a [u8]);

// Only the temporary list of paired slice jobs is inline. Both published
// columns use actual uninitialized std::vec::Vec spare capacity.
struct Vec<T>([Option<T>; 3], usize);
impl<T> Vec<T> {
    fn with_capacity(n: usize) -> Self {
        assert!(n == 3);
        Self([const { None }; 3], 0)
    }
    fn push(&mut self, item: T) {
        self.0[self.1] = Some(item);
        self.1 += 1;
    }
}
impl<T> IntoIterator for Vec<T> {
    type Item = T;
    type IntoIter = std::array::IntoIter<T, 3>;
    fn into_iter(self) -> Self::IntoIter {
        let [Some(a), Some(b), Some(c)] = self.0 else { panic!("missing run") };
        [a, b, c].into_iter()
    }
}
struct Par(u8);
impl Par {
    fn order<T>(&self, [a, b, c]: [T; 3]) -> [T; 3] {
        match self.0 {
            0 => [a, b, c],
            1 => [a, c, b],
            2 => [b, a, c],
            3 => [b, c, a],
            4 => [c, a, b],
            _ => [c, b, a],
        }
    }
    fn iter<'a, T>(&self, rows: &'a [T]) -> std::array::IntoIter<&'a T, 3> {
        let [a, b, c] = rows else { panic!("expected three lists") };
        self.order([a, b, c]).into_iter()
    }
    fn into_iter<T>(&self, jobs: Vec<T>) -> std::array::IntoIter<T, 3> {
        let [Some(a), Some(b), Some(c)] = jobs.0 else { panic!("missing run") };
        self.order([a, b, c]).into_iter()
    }
}
fn finish<'link>(runs: [Run<'link>; 3], par: &Par) -> KeyList<'link> {
    include!("publish_lists.rs")
}

#[kani::proof]
#[kani::unwind(4)]
fn three_runs_preserve_base_and_versioned_owners() {
    let order = kani::any::<u8>() % 6;
    let [first, last] = kani::any::<[u32; 2]>();
    // Both outer lists exercise both output lanes. The versioned names
    // occupy different nonzero ranges of their respective name buffers.
    let a: &[u8] = b"a";
    let b: &[u8] = b"b";
    let ax: &[u8] = b"_a@X!";
    let by: &[u8] = b"__b@Y!";
    let run0 = (Column(Some(a)), Column(Some(first)), Column(Some((1, 3, first))), ax);
    let run2 = (Column(Some(b)), Column(Some(last)), Column(Some((2, 3, last))), by);
    let empty = (Column(None), Column(None), Column(None), b"".as_slice());
    let list = finish([run0, empty, run2], &Par(order));
    assert!(list.keys.len() == 4 && list.symbols.len() == 4);
    // Exact source range identity also proves the spelling of each key.
    let check = |at: usize, key: &[u8], symbol: u32| {
        assert!(list.symbols[at] == symbol);
        assert!(list.keys[at].len() == key.len());
        assert!(list.keys[at].as_ptr() == key.as_ptr());
    };
    check(0, a, first);
    check(1, b, last);
    check(2, &ax[1..4], first);
    check(3, &by[2..5], last);
    kani::cover!(order == 5 && first == 7 && last == 8, "reversed completion");
    kani::cover!(order == 2 && first > last, "empty list finishes first");
}
