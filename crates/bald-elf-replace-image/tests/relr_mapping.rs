//! ELF64 little-endian program headers and dynamic tags at the boundary
//! between a published file and the next incremental RELR read.
#![cfg(kani)]

use bald_elf_replace_elf::{Elf, Segment};
use bald_elf_types::PT_LOAD;

fn segment() -> Segment {
    Segment {
        kind: kani::any(),
        offset: kani::any(),
        vaddr: kani::any(),
        filesz: kani::any(),
        memsz: kani::any(),
        ..Segment::default()
    }
}

fn headers(a: Segment, b: Segment) -> [u8; 176] {
    let mut file = [0; 176];
    file[..6].copy_from_slice(b"\x7fELF\x02\x01");
    file[16] = 3;
    file[18] = 62;
    file[32] = 64;
    file[52] = 64;
    file[54] = 56;
    file[56] = 2;
    file[64..120].copy_from_slice(&a.encode());
    file[120..176].copy_from_slice(&b.encode());
    file
}

// The mathematical sum can exceed 64 bits. Saturating the exclusive
// end excludes the last possible address even in a malformed segment.
fn hit(s: Segment, p: u64) -> bool {
    s.kind == 1 && p >= s.vaddr && p < u64::MAX && p - s.vaddr < s.filesz
}

#[kani::proof]
#[kani::unwind(5)]
fn reparsed_load_headers_use_the_first_file_backed_match() {
    let (a, b, p) = (segment(), segment(), kani::any());
    let file = headers(a, b);
    let elf = Elf::observed_pair(&file).unwrap();
    let selected = if hit(a, p) {
        Some(a)
    } else if hit(b, p) {
        Some(b)
    } else {
        None
    };
    let expected = selected.map(|s| {
        let at = u128::from(s.offset) + u128::from(p - s.vaddr);
        kani::assume(at <= u128::from(u64::MAX));
        at as u64
    });
    let mapped = elf.offset_of(p);
    assert!(mapped == expected);
    kani::cover!(hit(a, p) && hit(b, p) && a.offset != b.offset, "overlapping loads");
    kani::cover!(!hit(a, p) && hit(b, p) && a.kind != PT_LOAD, "skip a non-load header");
    kani::cover!(p == u64::MAX && a.vaddr.checked_add(a.filesz).is_none() && a.kind == PT_LOAD, "saturated end");
    kani::cover!(p > 1 << 32 && mapped == Some(u64::MAX), "highest representable file offset");
}

// These conditions match Mapping.well. The length describes the file
// whose program headers were read, without allocating its entire payload.
fn load(size: u64) -> Segment {
    let s = Segment { kind: PT_LOAD, ..segment() };
    kani::assume(s.filesz <= s.memsz && s.vaddr.checked_add(s.memsz).is_some());
    kani::assume(s.offset.checked_add(s.filesz).is_some_and(|end| end <= size));
    s
}

fn pair(size: u64) -> (Segment, Segment) {
    let (a, b) = (load(size), load(size));
    kani::assume(a.vaddr + a.memsz <= b.vaddr || b.vaddr + b.memsz <= a.vaddr);
    kani::assume(a.offset + a.filesz <= b.offset || b.offset + b.filesz <= a.offset);
    (a, b)
}

// Any nonempty certified range (a table or application field). The
// caller must separately map the first byte even for a zero-length table.
fn extent(s: Segment) -> (u64, u64) {
    let (p, n): (u64, u64) = kani::any();
    kani::assume(p >= s.vaddr && n > 0);
    kani::assume(u128::from(p) + u128::from(n) <= u128::from(s.vaddr + s.filesz));
    (p, n)
}

#[kani::proof]
#[kani::unwind(5)]
fn every_certified_table_byte_maps_contiguously_and_excludes_bss() {
    let size = kani::any();
    let (a, b) = pair(size);
    let file = headers(a, b);
    let elf = Elf::observed_pair(&file).unwrap();
    let s = if kani::any() { a } else { b };
    let (p, n) = extent(s);
    let j: u64 = kani::any();
    kani::assume(j < n);
    let start = elf.offset_of(p).unwrap();
    assert!(start == s.offset + (p - s.vaddr));
    assert!(start + n <= size);
    assert!(elf.offset_of(p + j) == Some(start + j));
    if s.filesz < s.memsz {
        let tail: u64 = kani::any();
        kani::assume(s.filesz <= tail && tail < s.memsz);
        assert!(elf.offset_of(s.vaddr + tail).is_none());
        kani::cover!(tail == s.filesz && n == 8 && p + n == s.vaddr + tail, "field ends at first BSS byte");
    }
    kani::cover!(s == b && j > 1 << 32 && j + 1 == n, "last byte beyond four GiB");
    kani::cover!(start + n == size && size == u64::MAX, "maximal file size");
    kani::cover!(s == a && s.vaddr > b.vaddr && start < b.offset, "reverse virtual and file order");
}

// Two certified ranges can live in either order in one segment or in
// different segments. A write to one cannot touch the other in the file.
#[kani::proof]
#[kani::unwind(5)]
fn disjoint_application_and_table_extents_do_not_alias_in_the_file() {
    let (a, b) = pair(kani::any());
    let file = headers(a, b);
    let elf = Elf::observed_pair(&file).unwrap();
    let (p, n) = extent(a);
    let same: bool = kani::any();
    let (q, m) = extent(if same { a } else { b });
    kani::assume(p + n <= q || q + m <= p);
    let x = elf.offset_of(p).unwrap();
    let y = elf.offset_of(q).unwrap();
    assert!(x + n <= y || y + m <= x);
    kani::cover!(same && n == 8 && m == 16 && x + n == y, "adjacent application field and table");
    kani::cover!(!same && n == 8 && x > y && p < q, "opposite segment order");
    kani::cover!(!same && x + n == y && p + n == q, "adjacent loads");
    kani::cover!(same && y + m == x && m > 65535, "long preceding table");
}

// The incremental reader calls span on the translated first byte.
// This checks the whole *file* extent, not the segment extent. Keep
// both facts explicit so that neither is silently used for the other.
#[kani::proof]
#[kani::unwind(5)]
fn translated_table_read_needs_both_file_and_segment_bounds() {
    let size = 176;
    let s = load(size);
    let file = headers(s, Segment::default());
    let elf = Elf::observed_pair(&file).unwrap();
    let (p, n): (u64, u64) = kani::any();
    let table = elf.offset_of(p).and_then(|at| bald_elf_replace_elf::span(elf.data, at, n));
    let mapped = hit(s, p);
    let offset = if mapped { s.offset + (p - s.vaddr) } else { 0 };
    let fits = mapped && u128::from(offset) + u128::from(n) <= u128::from(size);
    assert!(table.is_some() == fits);
    let certified = mapped && u128::from(p) + u128::from(n) <= u128::from(s.vaddr + s.filesz);
    assert!(!certified || fits);
    if let Some(bytes) = table {
        assert!(bytes.len() as u64 == n);
        assert!(bytes.as_ptr() == file[offset as usize..].as_ptr());
    }
    kani::cover!(fits && !certified && n == 8, "word crosses file-backed segment end");
    kani::cover!(mapped && !fits && n == 8, "mapped start but short file");
    kani::cover!(mapped && n == u64::MAX && offset > 1, "64-bit file end overflow");
    kani::cover!(certified && n == 0, "empty table at mapped start");
    kani::cover!(!mapped && n == 0, "no starting byte even for empty table");
}

// A pair of existing dynamic destinations in either order, with an
// unrelated or repeated record in between. Read the individual words
// with the same little-endian readers used by Image::parse.
#[kani::proof]
#[kani::unwind(5)]
fn dynamic_lookup_preserves_the_first_relocation_destinations() {
    use bald_elf_replace_elf::{Dyn, u64_at};
    use bald_elf_replace_image::Dynamic;
    use bald_elf_types::{DT_RELR, DT_RELRSZ};
    let (addr, size) = (DT_RELR as u64, DT_RELRSZ as u64);
    let start: u64 = kani::any();
    kani::assume(start <= u64::MAX - 48);
    let (a, b, c, tag): (u64, u64, u64, u64) = kani::any();
    kani::assume(tag != 0 && tag != 0x6000000f && tag != 0x60000011);
    let (first, last) = if kani::any() { (addr, size) } else { (size, addr) };
    let row = |i: u64, t: u64, v: u64| {
        let mut bytes = [0; 16];
        bytes[..8].copy_from_slice(&t.to_le_bytes());
        bytes[8..].copy_from_slice(&v.to_le_bytes());
        (start + 16 * i, Dyn { tag: u64_at(&bytes, 0).unwrap(), value: u64_at(&bytes, 8).unwrap() })
    };
    let dynamic = Dynamic { entries: vec![row(0, first, a), row(1, tag, b), row(2, last, c)] };
    let address = if first == addr {
        Some((start, a))
    } else if tag == addr {
        Some((start + 16, b))
    } else {
        Some((start + 32, c))
    };
    let extent = if first == size {
        Some((start, a))
    } else if tag == size {
        Some((start + 16, b))
    } else {
        Some((start + 32, c))
    };
    assert!(dynamic.get(addr) == address);
    assert!(dynamic.get(size) == extent);
    kani::cover!(first == addr && tag == addr && a != b, "duplicate address");
    kani::cover!(first == size && tag == size && a != b, "duplicate size");
    kani::cover!(start > 1 << 32 && tag != size && tag != addr, "high file offset");
    kani::cover!(start == u64::MAX - 48 && tag == last, "last complete entry");
}
