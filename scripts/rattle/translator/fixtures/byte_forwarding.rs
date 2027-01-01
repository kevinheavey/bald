//! Standard conversions forward through one or more reference types.
//! The generic Self is the reference, even when the referent is unsized.
use bstr::{BStr, BString, ByteSlice};
use std::borrow::{Borrow, BorrowMut};

struct Window {
    calls: usize,
    bytes: [u8; 5],
}

impl AsRef<BStr> for Window {
    fn as_ref(&self) -> &BStr {
        self.bytes[1..4].as_bstr()
    }
}

impl AsMut<BStr> for Window {
    fn as_mut(&mut self) -> &mut BStr {
        self.calls += 1;
        self.bytes[1..4].as_bstr_mut()
    }
}

fn view<T: AsRef<BStr>>(value: &T) -> &BStr {
    AsRef::as_ref(value)
}

fn edit<T: AsMut<BStr>>(value: &mut T) -> &mut BStr {
    value.as_mut()
}

fn loan<T: Borrow<BStr>>(value: &T) -> &BStr {
    value.borrow()
}

fn rotate<T: BorrowMut<BStr>>(value: &mut T) {
    value.borrow_mut().rotate_left(1);
}

fn exercise(x: u8) {
    let mut window = Window { calls: 0, bytes: [0x7f, x, x ^ 0xf0, x ^ 0x0f, 0x80] };
    let mut saved = window.bytes;
    let original = window.bytes[1..].as_ptr();
    let shared = &window;
    assert_eq!(view(&shared).as_ptr(), original);
    assert_eq!(view(&&shared).as_ptr(), original);
    let mut unique = &mut window;
    assert_eq!(view(&unique).as_ptr(), original);
    edit(&mut unique).reverse();
    edit(&mut &mut unique).reverse();
    assert_eq!(window.calls, 2);
    assert_eq!(window.bytes, saved);

    let mut bytes = &mut saved[1..4];
    assert_eq!(view(&bytes).as_ptr(), bytes.as_ptr());
    edit(&mut bytes).reverse();
    let data: &[u8] = bytes;
    assert_eq!(view(&data), data);
    let text = "a\0β";
    assert_eq!(view(&text).as_ptr(), text.as_ptr());
    assert_eq!(view(&&text), text.as_bytes());

    let mut owned = BString::from(data);
    let ptr = owned.as_ptr();
    assert_eq!(view(&&owned).as_ptr(), ptr);
    edit(&mut &mut owned).reverse();
    let borrowed = owned.as_bstr();
    assert_eq!(loan(&borrowed).as_ptr(), ptr);
    let mut mutable = owned.as_bstr_mut();
    assert_eq!(loan(&mutable).as_ptr(), ptr);
    rotate(&mut mutable);
    assert_eq!(owned.as_slice(), &[x ^ 0xf0, x ^ 0x0f, x]);
    println!("{x} {:?} {}", owned, window.calls);
}

fn main() {
    for x in 0..=255u8 {
        exercise(x);
    }
}
