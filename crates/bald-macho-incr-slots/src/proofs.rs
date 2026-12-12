use super::take_entry;

// Stubs and GOT entries live in file-backed sections. A mapped slice
// fits in isize, and the section occupies a representable address range.
// Entry alignment is relative to the section, including for 6-byte stubs.
fn check_entries<const WIDTH: u64>() {
    let (addr, size, old): (u64, u64, u64) = kani::any();
    kani::assume(size <= isize::MAX as u64 && old <= size && addr <= u64::MAX - size);
    let section = bald_macho_core::OutSec {
        segname: String::new(),
        sectname: String::new(),
        flags: 0,
        align_pow2: 0,
        extent: bald_macho_core::SectionExtent::checked(size, 0).unwrap(),
        addr,
        offset: 0,
        zerofill: false,
        reserved1: 0,
        reserved2: 0,
        parts: Vec::new(),
    };
    let mut cursor = old;
    let first = take_entry(&mut cursor, &section, WIDTH);
    let padding = (WIDTH - old % WIDTH) % WIDTH;
    let used = padding + WIDTH;
    assert_eq!(first.is_some(), used <= size - old);
    let Some(start) = first else {
        assert_eq!(cursor, old);
        kani::cover!(size - old >= WIDTH, "padding alone prevents allocation");
        return;
    };
    assert_eq!(start - addr, old + padding);
    assert_eq!(cursor, old + used);
    assert!(cursor <= size);
    let before = cursor;
    let second = take_entry(&mut cursor, &section, WIDTH);
    assert_eq!(second.is_some(), WIDTH <= size - before);
    if let Some(next) = second {
        assert_eq!(next, start + WIDTH);
        assert_eq!(cursor, before + WIDTH);
        assert!(cursor <= size);
    } else {
        assert_eq!(cursor, before);
    }
    kani::cover!(padding > 0 && second.is_some() && cursor == size, "two adjacent entries exactly fill the reserve");
}

#[kani::proof]
fn got_entries() {
    check_entries::<8>();
}

#[kani::proof]
fn x86_64_stubs() {
    check_entries::<6>();
}

#[kani::proof]
fn arm64_stubs() {
    check_entries::<12>();
}
