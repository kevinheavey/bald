//! Runtime-only checks for the release search dependency on x86-64 Linux.
//! The driver appends Bald's actual COFF export parser.

use memchr::memmem::{self, Finder, FinderBuilder, FinderRev, Prefilter};
use memchr::{memchr, memchr_iter, memchr2, memchr2_iter, memchr3, memchr3_iter, memrchr, memrchr2, memrchr3};

unsafe extern "C" {
    fn mmap(p: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, off: i64) -> *mut u8;
    fn mprotect(p: *mut u8, len: usize, prot: i32) -> i32;
    fn munmap(p: *mut u8, len: usize) -> i32;
}

#[inline(never)]
fn check_bytes(bytes: &[u8], a: u8, b: u8, c: u8) {
    let mut first = [None; 3];
    let mut last = [None; 3];
    let mut count = [0usize; 3];
    for i in 0..bytes.len() {
        let x = bytes[i];
        let k = if x == a {
            0
        } else if x == b {
            1
        } else if x == c {
            2
        } else {
            3
        };
        for j in k..3 {
            if count[j] == 0 {
                first[j] = Some(i);
            }
            last[j] = Some(i);
            count[j] += 1;
        }
    }
    assert_eq!(memchr(a, bytes), first[0]);
    assert_eq!(memchr2(a, b, bytes), first[1]);
    assert_eq!(memchr3(a, b, c, bytes), first[2]);
    assert_eq!(memrchr(a, bytes), last[0]);
    assert_eq!(memrchr2(a, b, bytes), last[1]);
    assert_eq!(memrchr3(a, b, c, bytes), last[2]);
    assert_eq!(memchr_iter(a, bytes).count(), count[0]);
    assert_eq!(memchr2_iter(a, b, bytes).count(), count[1]);
    assert_eq!(memchr3_iter(a, b, c, bytes).count(), count[2]);
}

// The finder must be usable after this stack frame disappears.
fn borrowed(needle: &[u8]) -> (Finder<'_>, FinderRev<'_>) {
    (Finder::new(needle), FinderRev::new(needle))
}

#[inline(never)]
fn substring(bytes: &[u8], needle: &[u8]) {
    let mut first = None;
    let mut last = None;
    if bytes.len() >= needle.len() {
        for i in 0..=bytes.len() - needle.len() {
            if &bytes[i..i + needle.len()] == needle {
                if first.is_none() {
                    first = Some(i);
                }
                last = Some(i);
            }
        }
    }
    assert_eq!(memmem::find(bytes, needle), first);
    assert_eq!(memmem::rfind(bytes, needle), last);
    let (f, r) = borrowed(needle);
    assert_eq!(f.needle().as_ptr(), needle.as_ptr());
    assert_eq!(r.needle().as_ptr(), needle.as_ptr());
    assert_eq!(f.needle().len(), needle.len());
    assert_eq!(r.needle().len(), needle.len());
    assert_eq!(f.find(bytes), first);
    assert_eq!(r.rfind(bytes), last);
    assert_eq!(f.clone().into_owned().find(bytes), first);
    assert_eq!(r.clone().into_owned().rfind(bytes), last);
    let mut builder = FinderBuilder::new();
    builder.prefilter(Prefilter::None);
    assert_eq!(builder.build_forward(needle).find(bytes), first);
    assert_eq!(f.find_iter(bytes).next(), first);
    assert_eq!(r.rfind_iter(bytes).next(), last);
}

// Deliberately walk one byte at a time, independent of the paired searches.
fn export_reference(bytes: &[u8]) -> Option<&[u8]> {
    let mut start = 0;
    let mut assigned = false;
    let mut end = 0;
    while end < bytes.len() {
        let b = bytes[end];
        if b == b',' {
            break;
        }
        if b == b'=' && !assigned {
            assigned = true;
            start = end + 1;
        } else if b == b'.' && assigned {
            return None;
        }
        end += 1;
    }
    if end > start { Some(&bytes[start..end]) } else { None }
}

fn main() {
    const PAGE: usize = 4096;
    let base = unsafe { mmap(core::ptr::null_mut(), 3 * PAGE, 0, 0x22, -1, 0) };
    assert_ne!(base.addr(), usize::MAX);
    let middle = unsafe { base.add(PAGE) };
    assert_eq!(unsafe { mprotect(middle, PAGE, 3) }, 0);
    let page = unsafe { core::slice::from_raw_parts_mut(middle, PAGE) };
    let mut edges = 0usize;
    let mut slices = 0usize;
    let mut patterns = 0usize;
    let mut exports = 0usize;
    page.fill(0xFF);
    for n in 0..=PAGE {
        for start in [0, PAGE - n] {
            let s = &mut page[start..start + n];
            check_bytes(s, 0, 17, 89);
            edges += 1;
            if n > 0 {
                s[n - 1] = 0;
                check_bytes(s, 0, 17, 89);
                s[0] = 0;
                check_bytes(s, 0, 17, 89);
                edges += 2;
                s[0] = 0xFF;
                s[n - 1] = 0xFF;
            }
        }
    }
    for i in 0..PAGE {
        page[i] = (i * 37 + i / 251) as u8;
    }
    for pad in 0..64 {
        for n in
            [0, 1, 2, 3, 7, 8, 15, 16, 17, 30, 31, 32, 33, 63, 64, 65, 95, 127, 128, 129, 255, 256, 257, 1024, 4000]
        {
            let s = &page[pad..pad + n];
            for key in 0..16u8 {
                let a = key * 17;
                check_bytes(s, a, if key % 3 == 0 { a } else { b',' }, if key % 2 == 0 { b'=' } else { a });
                slices += 1;
            }
        }
    }
    for n in [0, 1, 2, 3, 7, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 255, 256, 257, 1024, 4096] {
        for start in [0, PAGE - n] {
            let s = &page[start..start + n];
            for size in [0, 1, 2, 3, 7, 15, 16, 17, 31, 32, 33, 63, 64, 65, 129, 257] {
                substring(s, &page[PAGE - size..]);
                substring(s, &page[..size]);
                patterns += 2;
            }
        }
    }
    page.fill(b'a');
    for split in [0, 15, 16, 31, 32, 33, 255, 4095] {
        page[split] = b'b';
        for n in [2, 3, 16, 32, 33, 64, 255] {
            substring(page, &page[PAGE - n..]);
            substring(page, &page[..n]);
            patterns += 2;
        }
        page[split] = b'a';
    }
    let alphabet = b"X=,.\0\xFF";
    for mut code in 0..46656usize {
        let mut s = [0u8; 6];
        for b in &mut s {
            *b = alphabet[code % 6];
            code /= 6;
        }
        assert_eq!(coff_local_export_target(&s), export_reference(&s));
        exports += 1;
    }
    assert_eq!(coff_local_export_target(b""), None);
    assert_eq!(unsafe { munmap(base, 3 * PAGE) }, 0);
    println!(
        "{} {} {} {} {} {} {}",
        edges,
        slices,
        patterns,
        exports + 1,
        core::mem::size_of::<Finder<'static>>(),
        core::mem::align_of::<Finder<'static>>(),
        core::mem::size_of::<FinderRev<'static>>()
    );
}
