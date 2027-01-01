//! Explicit Index calls can return views or element references with the
//! input lifetime. A local IndexMut call must leave the parent usable.
use bstr::{BStr, BString, ByteSlice};
use std::ops::{Index, IndexMut, RangeInclusive};

fn window(x: &BStr) -> &BStr {
    let range: RangeInclusive<usize> = 1..=3;
    <BStr as Index<RangeInclusive<usize>>>::index(x, range)
}

fn as_bytes(x: &BStr) -> &[u8] {
    x.index(1..)
}

fn tail(x: &mut BStr) -> &mut BStr {
    IndexMut::index_mut(x, 2..)
}

fn freeze(x: &mut BStr) -> &BStr {
    Index::index(x, ..3)
}

fn element(x: &BStr) -> &u8 {
    &x[1]
}

fn element_mut(x: &mut BStr) -> &mut u8 {
    &mut x[2]
}

fn at(x: &BStr) -> &u8 {
    Index::index(x, 0)
}

fn at_mut(x: &mut BStr) -> &mut u8 {
    x.index_mut(1)
}

fn run(data: &[u8]) {
    let mut owned = BString::from(BStr::new(data));
    let address = owned.as_ptr();
    let x = owned.as_bstr_mut();
    let first = Index::index(x, ..);
    assert_eq!(first.as_ptr(), address);
    let at_one = element(first);
    assert_eq!(at_one as *const u8, first[1..].as_ptr());
    let edit = x.index_mut(0..=1);
    edit.reverse();
    let slice = IndexMut::index_mut(x, 1..4);
    slice[0] ^= 77;
    let byte = IndexMut::index_mut(x, 3);
    *byte ^= 33;
    *element_mut(x) ^= 55;
    *at_mut(x) ^= 66;
    let end = tail(x);
    end.reverse();
    let short = freeze(x);
    assert_eq!(at(short) as *const u8, address);
    assert_eq!(short.len(), 3);
    let view = owned.as_bstr();
    let copied = window(view);
    let suffix = as_bytes(view);
    assert_eq!(copied.as_ptr(), suffix.as_ptr());
    assert_eq!(copied.len(), 3);
    assert_eq!(copied, &suffix[..3]);
    let plain = data.index(0..2);
    let mut ordinary = [0; 2];
    IndexMut::index_mut(&mut ordinary, ..).copy_from_slice(plain);
    assert_eq!(ordinary, plain);
    println!("{view:?} {copied:?} {suffix:?} {plain:?}");
}

// Called in separate processes so a failed bounds check cannot be
// mistaken for a returned, potentially invalid, reference.
fn outside(test: u8) {
    let mut data = BString::from("abcd");
    let x = data.as_bstr_mut();
    let past = x.len() + 1;
    let last = x.len();
    match test {
        0 => println!("{}", *Index::index(x, last)),
        1 => *IndexMut::index_mut(x, last) = 0,
        2 => println!("{:?}", x.index(..past)),
        3 => x.index_mut(..=last).reverse(),
        4 => println!("{:?}", Index::index(x, past..)),
        5 => IndexMut::index_mut(x, last..1).reverse(),
        6 => println!("{:?}", &x[..=usize::MAX]),
        7 => (&mut x[2..=usize::MAX]).reverse(),
        8 => println!("{}", *element(x.index(..1))),
        9 => *element_mut(x.index_mut(1..3)) = 0,
        _ => unreachable!(),
    }
    println!("{data:?}");
}

fn main() {
    if let Some(test) = std::env::args().nth(1) {
        outside(test.parse().unwrap());
        return;
    }
    for byte in 0..=255 {
        run(&[byte, 0, 255, 9, byte ^ 128, 97]);
    }
}
