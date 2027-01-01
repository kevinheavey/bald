// Caller validation is always on the complete input. Never pass an
// invalid slice to the unsafe API, even in the error controls.
use bstr::{BStr, BString, ByteSlice};

struct Other;
impl Other {
    unsafe fn to_str_unchecked(&self) -> &'static str {
        "different method"
    }
}

fn keep(bytes: &[u8], once: &mut usize) -> usize {
    *once += 1;
    bytes.len()
}

fn same(text: &str, original: &str) {
    assert_eq!(text.as_bytes(), original.as_bytes());
    assert_eq!(text.as_ptr() as usize, original.as_ptr() as usize);
}

fn buffers(owner: &BString, view: &BStr) {
    let reference = core::str::from_utf8(owner.as_slice()).unwrap();
    unsafe {
        same(owner.to_str_unchecked(), reference);
        same(view.to_str_unchecked(), reference);
    }
}

fn check<const N: usize>(mut data: [u8; N]) {
    let other = Other;
    assert_eq!(unsafe { other.to_str_unchecked() }, "different method");
    let bytes: &[u8] = &data;
    match core::str::from_utf8(bytes) {
        Err(e) => println!("{} err {} {:?}", N, e.valid_up_to(), e.error_len()),
        Ok(text) => {
            let mut once = 0;
            unsafe {
                same(bytes.to_str_unchecked(), text);
                same(<[u8] as ByteSlice>::to_str_unchecked(bytes), text);
                same(bytes[..keep(bytes, &mut once)].to_str_unchecked(), text);
                same(data.to_str_unchecked(), text);
                same(ByteSlice::to_str_unchecked(&data), text);
                same(<[u8; N] as ByteSlice>::to_str_unchecked(&data), text);
                same((&data).to_str_unchecked(), text);
            }
            assert_eq!(once, 1);
            let owned = BString::from(bytes);
            buffers(&owned, owned.as_bstr());
            println!("{} ok {:?} {}", N, text.as_bytes(), once);
            let borrowed = &mut data;
            let value = unsafe { borrowed.to_str_unchecked() };
            assert_eq!(value.len(), N);
            if N > 0 {
                borrowed[0] = b'*';
                assert_eq!(data[0], b'*');
            }
        }
    }
}

fn main() {
    check([]);
    check([0]);
    check([0xC0, 0x80]);
    check([0xED, 0xA0, 0x80]);
    check([0xF4, 0x90, 0x80, 0x80]);
    check([0xE2, 0x82]);
    check([0xF4, 0x8F, 0xBF, 0xBF]);
    check(*"根λ🌵".as_bytes().first_chunk::<9>().unwrap());
    for first in 0u8..=255 {
        for second in 0u8..=255 {
            check([first, second]);
        }
    }
}
