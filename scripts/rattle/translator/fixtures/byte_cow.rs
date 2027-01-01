//! Both the tag and storage of a Cow are observable. Exercise all four
//! clone_from pairs and retain the original access to either payload.
use bstr::{BStr, BString, ByteSlice};
use std::borrow::Cow;
use std::cell::Cell;

fn borrowed(x: &Cow<'_, BStr>) -> bool {
    matches!(x, Cow::Borrowed(_))
}

fn read<'a>(x: &'a Cow<'_, BStr>) -> &'a BStr {
    match x {
        Cow::Borrowed(s) => *s,
        Cow::Owned(o) => o.as_bstr(),
    }
}

fn owner<'a>(x: &'a Cow<'_, BStr>) -> Option<&'a BString> {
    match x {
        Cow::Borrowed(_) => None,
        Cow::Owned(o) => Some(o),
    }
}

fn edit<'a>(x: &'a mut Cow<'_, BStr>) -> Option<&'a mut BString> {
    match x {
        Cow::Borrowed(_) => None,
        Cow::Owned(o) => Some(o),
    }
}

fn selected(x: Cow<'_, BStr>) -> BString {
    let Cow::Owned(_) = x else {
        return x.into_owned();
    };
    assert!(matches!(x, Cow::Owned(_)));
    x.into_owned()
}

fn count<'a>(x: Cow<'a, BStr>, n: &Cell<usize>) -> Cow<'a, BStr> {
    n.set(n.get() + 1);
    x
}

// Reexporting Cow or storing a constructor does not change which
// conversion Rust picked. An explicit lifetime belongs to the result.
fn constructors<'a>(input: &'a [u8]) {
    use std::borrow::Cow as Alias;
    use std::borrow::Cow::Borrowed as Keep;
    let view = BStr::new(input);
    let borrowed_fn: fn(&'a BStr) -> Alias<'a, BStr> = Alias::Borrowed;
    let from_fn: fn(&'a BStr) -> Cow<'a, BStr> = Cow::from;
    let owner_fn: fn(BString) -> Cow<'a, BStr> = Cow::Owned;
    let init: fn() -> Cow<'a, BStr> = Cow::default;
    let kept: Cow<BStr> = Keep(view);
    let implicit: Cow<BStr> = From::from(view);
    for value in [
        borrowed_fn(view),
        from_fn(view),
        kept,
        implicit,
        Alias::from(view),
        Cow::<BStr>::from(view),
        Cow::<'a, BStr>::Borrowed(view),
        ::std::borrow::Cow::from(view),
    ] {
        assert!(borrowed(&value));
        assert_eq!(value.as_ptr(), input.as_ptr());
        assert_eq!(value.len(), input.len());
    }
    let mut data = Vec::with_capacity(input.len() + 7);
    data.extend_from_slice(input);
    let (address, capacity) = (data.as_ptr(), data.capacity());
    let mut moved = owner_fn(BString::from(data));
    assert!(!borrowed(&moved));
    assert_eq!(moved.as_ptr(), address);
    assert_eq!(moved.to_mut().capacity(), capacity);
    assert_eq!(moved.to_mut().as_ptr(), address);
    let out = moved.into_owned();
    assert_eq!(out.as_slice(), input);
    assert_eq!(out.capacity(), capacity);
    let inferred: Cow<BStr> = Default::default();
    for empty in [
        init(),
        inferred,
        Alias::default(),
        Cow::<'a, BStr>::default(),
        ::std::borrow::Cow::default(),
        <Cow<'a, BStr> as Default>::default(),
        <Alias<'a, BStr>>::default(),
        Cow::<BStr>::Owned(BString::default()),
    ] {
        assert!(!borrowed(&empty));
        assert!(empty.is_empty());
    }
    let text: Alias<'_, str> = Keep("unchanged");
    let other: Cow<'_, str> = Cow::default();
    assert!(matches!(text, Cow::Borrowed("unchanged")));
    assert!(matches!(other, Cow::Owned(_)));
}

fn run(input: &[u8]) {
    constructors(input);
    let view = input.as_bstr();
    let from_view: Cow<'_, BStr> = Cow::from(view);
    let from_owner = view.to_owned();
    let owner_borrow: Cow<'_, BStr> = Cow::from(&from_owner);
    assert_eq!(owner_borrow.as_ptr(), from_owner.as_ptr());
    assert!(borrowed(&owner_borrow));
    let owned: Cow<'_, BStr> = Cow::from(from_owner);
    let n = Cell::new(0);
    assert!(matches!(count(owned.clone(), &n), Cow::Owned(_)));
    assert_eq!(n.get(), 1);
    for src in [&from_view, &owned] {
        for dst in [&from_view, &owned] {
            let mut value = dst.clone();
            let before = value.as_ptr();
            let source_addr = src.as_ptr();
            assert_eq!(read(src).as_ptr(), source_addr);
            assert_eq!(owner(src).is_none(), borrowed(src));
            let original = match &mut value {
                Cow::Borrowed(_) => 0,
                Cow::Owned(_) => 1,
            };
            if let Some(data) = edit(&mut value) {
                assert_eq!(data.as_ptr(), before);
                data.reserve(16384);
            }
            if let Cow::Owned(_) = value {
                assert!(owner(&value).unwrap().capacity() >= input.len() + 16384);
            }
            let reserved = value.as_ptr();
            value.clone_from(src);
            let after = value.as_ptr();
            let lazy = borrowed(&value);
            assert_eq!(lazy, borrowed(src));
            assert_eq!(value, *src);
            if !input.is_empty() {
                assert_eq!(source_addr == after, lazy);
                if original != 0 {
                    assert_ne!(reserved, after);
                }
            }
            let expected = b"!";
            assert_eq!(value.to_mut().capacity(), input.len());
            value.to_mut().push(b'!');
            let frozen = value.as_ptr();
            let cloned = value.clone();
            assert_ne!(cloned.as_ptr(), frozen);
            assert!(!borrowed(&value));
            let moved = selected(value);
            assert_eq!(frozen, moved.as_ptr());
            assert_eq!(moved.as_slice(), [input, expected].concat());
            assert_eq!(src.as_ptr(), source_addr);
            assert_eq!(view.as_ptr(), input.as_ptr());
            let copy = selected(src.clone());
            assert_eq!(copy, view);
            assert_eq!(copy.capacity(), input.len());
            assert!(input.is_empty() || copy.as_ptr() != source_addr);
            println!(
                "{original} {lazy} {} {} {moved:?} {cloned:>7.3} {copy:?}",
                before == source_addr,
                moved.capacity()
            );
        }
    }
    let other: Cow<'_, str> = Cow::Borrowed("same names");
    assert!(matches!(other, Cow::Borrowed(_)));
}

fn main() {
    for data in [b"".as_slice(), b"\0abc", b"\xc3\xa9", b"\xf0\x9f\x8c\xb8"] {
        run(data);
    }
    for byte in 0..=255u8 {
        run(&[0, byte, 255, 65, byte ^ 1]);
    }
}
