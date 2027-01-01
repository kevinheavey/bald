//! Addresses and lengths of transparent views are observable separately.
use bstr::{BStr, BString, ByteSlice};
use std::cell::Cell;

fn counted<'a>(sequence: &Cell<usize>, digit: usize, text: &'a BStr) -> &'a BStr {
    sequence.set(10 * sequence.get() + digit);
    text
}

struct Owner<'a>(BString, &'a Cell<usize>);

impl Owner<'_> {
    fn view(&self) -> &BStr {
        assert_eq!(self.1.get(), 0);
        self.0.as_bstr()
    }
}

impl Drop for Owner<'_> {
    fn drop(&mut self) {
        self.1.set(self.1.get() + 1);
    }
}

// Same spellings, different definitions. These operations must remain calls.
fn eq(a: &BStr, b: &BStr) -> bool {
    a == b
}

fn size_of_val(_: &BStr) -> usize {
    1234
}

fn run(bytes: &[u8]) {
    let a = BStr::new(bytes);
    let b = bytes.as_bstr();
    let full = &a[..];
    let head = &b[..0];
    let tail = &a[bytes.len()..];
    let sequence = Cell::new(0usize);
    let same = std::ptr::eq::<BStr>(counted(&sequence, 1, a), counted(&sequence, 2, full));
    let prefix = std::ptr::addr_eq::<BStr, BStr>(head, counted(&sequence, 3, a));
    let size = std::mem::size_of_val::<BStr>(counted(&sequence, 4, b));
    let alignment = std::mem::align_of_val(counted(&sequence, 5, a));
    assert!(same && prefix);
    assert_eq!(sequence.get(), 12345);
    assert_eq!(size, bytes.len());
    assert_eq!(alignment, 1);
    assert_eq!(size_of_val(a), 1234);
    assert_eq!(std::ptr::eq(a, head), bytes.is_empty());
    assert_eq!(std::ptr::eq(head, tail), bytes.is_empty());
    assert_eq!(std::ptr::addr_eq(head, tail), bytes.is_empty());
    assert!(eq(head, tail));
    let mut owner = BString::from(bytes);
    let unique = owner.as_bstr_mut();
    assert_eq!(std::mem::size_of_val(unique), size);
    assert_eq!(std::mem::align_of_val::<BStr>(unique), alignment);
    let by_address = std::ptr::addr_eq(a, unique);
    let by_pointer = std::ptr::eq(unique, a);
    assert_eq!(by_address, by_pointer);
    assert!(eq(a, unique));
    assert!(bytes.is_empty() || !by_address);
    let ordinary = std::mem::size_of_val(&unique);
    assert_eq!(ordinary, std::mem::size_of::<&mut BStr>());
    if !bytes.is_empty() {
        unique[0] ^= 0x80;
        assert_ne!(unique[0], a[0]);
    }
    // Both temporaries live to the end of the statement. Materializing
    // the left operand in a smaller block could release its allocation
    // and make the second allocation reuse the same address.
    let drops = Cell::new(0);
    let independent =
        std::ptr::eq(Owner(BString::from(bytes), &drops).view(), Owner(BString::from(bytes), &drops).view());
    assert!(bytes.is_empty() || !independent);
    assert_eq!(drops.get(), 2);
    println!("{size} {alignment} {same} {by_pointer} {ordinary} {independent} {owner:?}");
}

fn main() {
    for input in [b"".as_slice(), b"\0abc", b"\xc3\xa9", b"\xff\xfe"] {
        run(input);
    }
    for b in 0..=255 {
        run(&[b, b ^ 0x40, 0, 0xff]);
    }
}
