// A boundary test shared by the original, the Rust declaration control
// and the generated Rattle package. Only the test driver creates mappings.
use std::ffi::c_void;

unsafe extern "C" {
    fn mmap(start: *mut c_void, bytes: usize, protection: i32, flags: i32, fd: i32, offset: i64) -> *mut c_void;
    fn mprotect(start: *mut c_void, bytes: usize, protection: i32) -> i32;
    fn munmap(start: *mut c_void, bytes: usize) -> i32;
}

const PAGE: usize = 4096;

#[inline(never)]
fn first(needle: u8, bytes: &[u8]) -> Option<usize> {
    bald_byte_search::find(needle, bytes)
}

fn boundaries() -> usize {
    // The driver checks this host's page size and records the actual
    // protection changes and release of this three-page mapping.
    let address = unsafe { mmap(std::ptr::null_mut(), 3 * PAGE, 0, 0x22, -1, 0) };
    assert!(address as usize != usize::MAX && !address.is_null());
    let middle = unsafe { address.cast::<u8>().add(PAGE) };
    assert_eq!(unsafe { mprotect(middle.cast(), PAGE, 3) }, 0);
    let mut cases = 0usize;
    {
        // Only the accessible page is turned into a reference.
        let page = unsafe { std::slice::from_raw_parts_mut(middle, PAGE) };
        for n in 0..=PAGE {
            for at in [0, PAGE - n] {
                let part = &mut page[at..at + n];
                part.fill(255);
                assert_eq!(first(0, part), None);
                cases += 1;
                if n != 0 {
                    part[n - 1] = 0;
                    assert_eq!(first(0, part), Some(n - 1));
                    part[0] = 0;
                    assert_eq!(first(0, part), Some(0));
                    cases += 2;
                }
            }
        }
    }
    assert_eq!(unsafe { munmap(address, 3 * PAGE) }, 0);
    cases
}

fn scalar() -> usize {
    let mut bytes = [0u8; 4224];
    for (i, b) in bytes.iter_mut().enumerate() {
        *b = (i * 37 + i / 251) as u8;
    }
    let mut cases = 0usize;
    for at in 0..64 {
        for n in [0, 1, 7, 15, 16, 31, 32, 63, 64, 127, 128, 255, 1024, 4096] {
            let part = &bytes[at..at + n];
            let mut expected = [usize::MAX; 256];
            for i in (0..part.len()).rev() {
                expected[part[i] as usize] = i;
            }
            for (j, result) in expected.iter().enumerate() {
                assert_eq!(first(j as u8, part).unwrap_or(usize::MAX), *result);
                cases += 1;
            }
        }
    }
    cases
}

fn main() {
    let lengths: &[u16] = match std::env::args().nth(1).as_deref() {
        Some("large") => &[65535],
        _ => LENGTHS,
    };
    let mut names = Vec::<u8>::new();
    for &len in lengths {
        names.resize(names.len() + len as usize, b'a');
        names.push(0);
    }
    if let Some(mode) = std::env::args().nth(1) {
        let rounds = std::env::args().nth(2).unwrap().parse::<usize>().unwrap();
        let count = if mode == "archive" { batch(&names, rounds) } else { measure(&names, rounds) };
        println!("{count}");
    } else {
        let parts = serial(&names, 0);
        assert_eq!(parts.len(), lengths.len());
        let mut cursor = 0;
        for (i, part) in parts.iter().enumerate() {
            assert_eq!(part.len(), lengths[i] as usize);
            assert!(part.as_ptr() == names.as_ptr().wrapping_add(cursor));
            cursor += part.len() + 1;
        }
        assert_eq!(cursor, names.len());
        assert_eq!(serial(b"\0\0a\0missing", 1).len(), 3);
        let guards = boundaries();
        let alignments = scalar();
        println!("{guards} {alignments} {cursor}");
    }
}
