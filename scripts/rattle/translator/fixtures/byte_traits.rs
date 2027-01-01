//! The same type can satisfy several standard byte borrowing traits.
//! Exercise renamed bounds, an independent implementation, explicit
//! trait calls and preservation of side effects in mutable receivers.
use bstr::{BStr, BString, ByteSlice};
use std::borrow::{Borrow as Loan, BorrowMut};
use std::convert::{AsMut as Edit, AsRef as Read};

struct Record {
    data: Vec<u8>,
    edits: usize,
}

impl Read<BStr> for Record {
    fn as_ref(&self) -> &BStr {
        self.data.as_bstr()
    }
}
impl Edit<BStr> for Record {
    fn as_mut(&mut self) -> &mut BStr {
        self.edits += 1;
        self.data.as_bstr_mut()
    }
}
impl Loan<BStr> for Record {
    fn borrow(&self) -> &BStr {
        Read::as_ref(self)
    }
}
impl BorrowMut<BStr> for Record {
    fn borrow_mut(&mut self) -> &mut BStr {
        self.as_mut()
    }
}

fn view<T: Read<BStr>>(input: &T) -> &BStr {
    input.as_ref()
}

fn explicit<T: Read<BStr>>(input: &T) -> &BStr {
    <T as Read<BStr>>::as_ref(input)
}

fn edit<T: Edit<BStr>>(input: &mut T) -> &mut BStr {
    Edit::<BStr>::as_mut(input)
}

fn parent<T: BorrowMut<BStr>>(input: &T) -> &BStr {
    input.borrow()
}

fn borrowed<T>(input: &T) -> &BStr
where
    T: Loan<BStr>,
{
    Loan::borrow(input)
}

fn first(input: &impl Read<BStr>) -> &BStr {
    Read::as_ref(input)
}

fn reverse(input: &mut impl BorrowMut<BStr>) {
    input.borrow_mut().reverse();
}

fn check<T>(input: &[u8], value: &mut T)
where
    T: Read<BStr> + Edit<BStr> + BorrowMut<BStr>,
{
    let ptr = view(value).as_ptr();
    assert_eq!(explicit(value).as_ptr(), ptr);
    assert_eq!(edit(value).as_ptr(), ptr);
    assert_eq!(parent(value).as_ptr(), ptr);
    assert_eq!(first(value).as_ptr(), ptr);
    assert_eq!(borrowed(value).as_ptr(), ptr);
    reverse(value);
    let changed = view(value);
    assert!(changed.iter().eq(input.iter().rev()));
    println!("{changed:?} {:?}", format!("{changed}").as_bytes());
    edit(value).reverse();
    assert_eq!(view(value), input);
    assert_eq!(borrowed(value).as_ptr(), ptr);
}

fn run(input: &[u8]) {
    let mut value = BString::from(input);
    check(input, &mut value);
    let mut owned: Box<BStr> = input.to_vec().into_boxed_slice().into();
    let alias: fn(&Box<BStr>) -> &BStr = <Box<BStr> as Read<BStr>>::as_ref;
    let update: fn(&mut Box<BStr>) -> &mut BStr = <Box<BStr> as Edit<BStr>>::as_mut;
    let reference = alias(&owned);
    let ptr = <BStr as Read<BStr>>::as_ref(reference).as_ptr();
    update(&mut owned).reverse();
    update(&mut owned).reverse();
    let returned: Box<[u8]> = owned.into();
    assert_eq!(returned.as_ptr(), ptr);
    assert_eq!(&*returned, input);
    let mut local = Record { data: input.to_vec(), edits: 0 };
    check(input, &mut local);
    assert_eq!(local.edits, 3);
    assert_eq!(local.data, input);
    assert_eq!(value.as_slice(), input);
    let bytes: &[u8] = Read::<[u8]>::as_ref(&value);
    assert_eq!(bytes, input);
    let read: fn(&BString) -> &BStr = Loan::borrow;
    assert_eq!(read(&value).as_ptr(), value.as_ptr());
    let items = [&value];
    let all: Vec<&BStr> = items.into_iter().map(Read::<BStr>::as_ref).collect();
    assert_eq!(all[0].as_ptr(), value.as_ptr());
    let mut records = [local];
    for row in records.iter_mut().map(<Record as Edit<BStr>>::as_mut) {
        row.reverse();
    }
    assert_eq!(records[0].edits, 4);
    let get = <Record as BorrowMut<BStr>>::borrow_mut;
    get(&mut records[0]).reverse();
    assert_eq!(records[0].edits, 5);
    assert_eq!(records[0].data, input);
}

fn main() {
    for input in [b"".as_slice(), b"\xff\0", b"word", b"\xF0\x90\x80\x80"] {
        run(input);
    }
    for byte in 0..=255u8 {
        run(&[byte, 1, b'a', 0xff, byte ^ 128]);
    }
}
