//! Force the public borrowed, exclusive and owning types into signatures.
//! A byte comparison alone misses a clone where a box should move.
use bstr::{BStr, BString, ByteSlice};
use std::borrow::{Borrow, BorrowMut, Cow};
use std::collections::{HashMap, HashSet};

fn boxed(bytes: Box<[u8]>) -> Box<BStr> {
    bytes.into()
}

fn release(owner: Box<BStr>) -> Box<[u8]> {
    owner.into()
}

fn view<'a>(input: &'a [u8]) -> &'a BStr {
    input.into()
}

fn returned_bytes(input: &[u8]) -> &[u8] {
    let bytes = view(input);
    let returned: &[u8] = AsRef::as_ref(bytes);
    let through_method: &[u8] = bytes.borrow();
    assert_eq!(returned.as_ptr(), through_method.as_ptr());
    Some(bytes).map(|v| v.as_ref()).unwrap()
}

fn part_after_first(input: &[u8]) -> &BStr {
    let named = view(input);
    &named[input.len().min(1)..]
}

fn before_nul(input: &[u8]) -> &[u8] {
    let named = view(input);
    let part = named[..].as_bstr();
    part.split(|b| *b == 0).next().unwrap()
}

fn check(input: &[u8]) {
    let borrowed = view(input);
    assert_eq!(returned_bytes(input).as_ptr(), input.as_ptr());
    assert_eq!(part_after_first(input), &input[input.len().min(1)..]);
    assert_eq!(before_nul(input), input.split(|b| *b == 0).next().unwrap());
    let plain: &[u8] = borrowed.into();
    assert_eq!(plain.as_ptr(), input.as_ptr());
    assert_eq!(plain, input);
    let owned: BString = borrowed.to_owned();
    let mut map = HashMap::new();
    map.insert(owned.clone(), 1);
    assert!(map.contains_key(borrowed));
    *map.get_mut(borrowed).unwrap() += 1;
    assert_eq!(map.get_key_value(borrowed).unwrap().0, &owned);
    assert_eq!(map.remove_entry(borrowed).unwrap(), (owned.clone(), 2));
    assert!(map.get(borrowed).is_none());
    let mut set = HashSet::new();
    set.insert(owned.clone());
    assert!(set.contains(borrowed));
    assert_eq!(set.take(borrowed), Some(owned.clone()));
    let again: &BStr = owned.borrow();
    assert_eq!(again.as_ptr(), owned.as_ptr());
    let another: &BStr = owned.as_ref();
    assert_eq!(again, another);
    let text = String::try_from(again);
    let combined: BString = [borrowed, again].into_iter().collect();
    println!("view {:?} {:?} {:?} {:?}", borrowed, owned, text, combined);
    assert_eq!(combined.as_slice(), [input, input].concat());

    let bytes = input.to_vec().into_boxed_slice();
    let address = bytes.as_ptr();
    let mut value = boxed(bytes);
    assert_eq!(value.as_ptr(), address);
    let first = value.clone();
    if !input.is_empty() {
        assert_ne!(first.as_ptr(), value.as_ptr());
        value[0] ^= 1;
    }
    let original = release(first);
    assert_eq!(original.as_ref(), input);
    let bytes = release(value);
    assert_eq!(bytes.as_ptr(), address);
    assert_eq!(bytes.len(), input.len());
    println!("boxes {:?} {:?}", original, bytes);

    let mut work = owned.clone();
    let ptr = work.as_ptr();
    let target: &mut BStr = work.borrow_mut();
    target.make_ascii_uppercase();
    if !input.is_empty() {
        target[0] = 1;
    }
    let range: &mut BStr = work.as_mut();
    let len = range.len();
    let suffix = &mut range[len / 2..];
    suffix.make_ascii_lowercase();
    assert_eq!(ptr, work.as_ptr());
    let part = &borrowed[..input.len() / 2];
    assert_eq!(part.as_ptr(), input.as_ptr());
    println!("change {:?} {:?}", work, part);

    let mut cow: Cow<'_, BStr> = Cow::from(borrowed);
    assert_eq!(cow.as_ptr(), input.as_ptr());
    assert_eq!(cow, borrowed);
    cow.to_mut().push(0);
    println!("cow {:?} {:?}", cow, borrowed);
    assert_eq!(cow.as_ref().len(), input.len() + 1);
    let address = cow.as_ptr();
    let moved = cow.into_owned();
    assert_eq!(moved.as_ptr(), address);
    let address = owned.as_ptr();
    let cow: Cow<'_, BStr> = owned.into();
    assert_eq!(cow.as_ptr(), address);
    let from_cow = cow.into_owned();
    assert_eq!(from_cow.as_ptr(), address);
    assert_eq!(from_cow.as_bstr(), borrowed);
}

fn main() {
    let empty: Box<BStr> = Default::default();
    assert!(release(empty).is_empty());
    let empty: &BStr = Default::default();
    let unique: &mut BStr = Default::default();
    assert!(empty.is_empty());
    assert!(unique.is_empty());
    for &bytes in &[b"".as_slice(), b"a", b"aa\0bb", b"\xf0\x90\x80\x80", b"x\xffY", b"\xc2#\xe2\x82"] {
        check(bytes);
    }
    for byte in 0..=255u8 {
        check(&[0, byte, b'a', b'Z', b'\n']);
    }
}
