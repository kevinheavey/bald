//! Compare the eight complete operations, including short and block paths.
//! Use identical caller code for both shared libraries.
#![allow(unused_unsafe)]
use std::hint::black_box;
use std::io::Write;

#[cfg(exported)]
mod calls;
#[cfg(exported)]
use calls::{bald_elf_hash, bald_gnu_default_order, bald_gnu_section_policy};

const CASES: &[&[u8]] = &[
    b"",
    b".",
    b".text",
    b".text.hot.input",
    b".text.startup",
    b".gnu.hash",
    b".plt",
    b".tbss",
    b".data.rel.ro",
    b".init_array",
    b".fini_array.00302",
    b".rela.dyn",
    b".rela.plt",
    b".foo",
    b".rodata.str1.1",
    b".gcc_except_table",
    b".eh_frame",
    b".note.gnu.property",
    b".bss.hot",
    b".debug_info",
    b".interp",
    b".got.plt",
    b".tdata",
    b".comment",
    b"\xff\0.data",
];

fn sysv(name: &[u8]) -> u32 {
    name.iter().fold(0u32, |h, &b| {
        let v = (h << 4).wrapping_add(u32::from(b));
        let high = v & 0xf000_0000;
        (v ^ (high >> 24)) & !high
    })
}

fn djb(name: &[u8]) -> u32 {
    name.iter().fold(5381u32, |h, &b| h.wrapping_mul(33).wrapping_add(u32::from(b)))
}

fn record(name: &[u8], flags: u64, kind: u32, out: &mut Vec<u8>) {
    let cstr = name.split(|&b| b == 0).next().unwrap();
    // SAFETY: the matching reviewed entry points consume borrowed bytes
    // only for the duration of the call, and accept these scalar values.
    unsafe {
        let words = [
            bald_elf_hash::elf_hash(name),
            bald_elf_hash::gnu_hash(name),
            bald_elf_hash::elf_hash_cstr(name),
            bald_elf_hash::gnu_hash_cstr(name),
        ];
        assert_eq!(words, [sysv(name), djb(name), sysv(cstr), djb(cstr)]);
        for word in words {
            out.extend(word.to_le_bytes());
        }
        out.extend(bald_gnu_default_order::default_order(name, flags, kind).to_le_bytes());
        out.push(bald_gnu_default_order::nonalloc_tie(name));
        out.extend(bald_gnu_section_policy::name_flags(name, flags & 1 != 0, kind & 1 != 0).to_le_bytes());
        out.extend(bald_gnu_section_policy::array_type(name, kind).to_le_bytes());
    }
}

// Fail on any speculative read past a name ending at the page boundary.
fn page_ends(out: &mut Vec<u8>) {
    unsafe extern "C" {
        fn getpagesize() -> i32;
        fn mmap(a: *mut u8, n: usize, prot: i32, flags: i32, fd: i32, off: i64) -> *mut u8;
        fn mprotect(a: *mut u8, n: usize, prot: i32) -> i32;
        fn munmap(a: *mut u8, n: usize) -> i32;
    }
    // SAFETY: reserve exactly two pages on Linux, then touch only the
    // first. Each borrow ends before the next write or the final unmap.
    unsafe {
        let n = usize::try_from(getpagesize()).unwrap();
        assert!(n.is_power_of_two() && n >= 4096);
        let p = mmap(std::ptr::null_mut(), 2 * n, 3, 0x22, -1, 0);
        assert!(!p.is_null() && p.addr() != usize::MAX);
        assert_eq!(mprotect(p.add(n), n, 0), 0);
        for len in (0..=257).chain([1023, 1024, 1025, 4095, 4096]) {
            let bytes = std::slice::from_raw_parts_mut(p.add(n - len), len);
            for (i, b) in bytes.iter_mut().enumerate() {
                *b = (i % 255 + 1) as u8;
            }
            record(bytes, u64::MAX, u32::MAX, out);
            for pos in 0..len.min(36) {
                let previous = bytes[pos];
                bytes[pos] = 0;
                record(bytes, pos as u64, len as u32, out);
                bytes[pos] = previous;
            }
        }
        assert_eq!(munmap(p, n * 2), 0);
    }
}

fn check() {
    let mut out = Vec::new();
    for &name in CASES {
        for flags in 0..32 {
            for kind in [0, 1, 2, 3, 4, 6, 7, 8, 9, 14, 15, 16, 17, 18, u32::MAX] {
                record(name, flags, kind, &mut out);
            }
        }
    }
    let mut bytes = [0u8; 544];
    let mut state = 1u64;
    for round in 0..8192 {
        for b in &mut bytes {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
            *b = (state >> 56) as u8;
        }
        let start = round % 32;
        let len = (state >> 16) as usize % 513;
        record(&bytes[start..start + len], state, (state >> 32) as u32, &mut out);
    }
    page_ends(&mut out);
    assert_eq!(out.len() % 31, 0);
    std::io::stdout().lock().write_all(&out).unwrap();
}

fn time(case: &str) {
    let table: Vec<u8> = (0..4128).map(|i| ((i * 37 % 255) + 1) as u8).collect();
    let (width, rounds) = match case {
        "short" => (15, 3_000_000),
        "block" => (96, 1_000_000),
        "long" => (4096, 24_000),
        "order" => (0, 1_000_000),
        _ => panic!("unknown benchmark"),
    };
    let mut value = 0u64;
    for i in 0..rounds {
        let start = i % 32;
        // SAFETY: identical calls to those checked in record above.
        let result = unsafe {
            if width == 0 {
                let name = black_box(CASES[i % CASES.len()]);
                let flags = bald_gnu_section_policy::name_flags(name, false, true);
                u64::from(bald_gnu_default_order::default_order(name, flags, 1))
            } else {
                let name = black_box(&table[start..start + width]);
                u64::from(bald_elf_hash::gnu_hash_cstr(name))
            }
        };
        value = value.wrapping_add(black_box(result));
    }
    println!("{case} {rounds} {value}");
}

fn main() {
    match std::env::args().nth(1) {
        None => check(),
        Some(case) => time(&case),
    }
}
