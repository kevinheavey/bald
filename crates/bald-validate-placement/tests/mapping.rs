#![forbid(unsafe_code)]

// Test the mapping relation directly with independent ELF records. The
// record reader and the content checkers have their own byte-level tests.
use bald_validate_elf::{Elf, ReadError, Section, Segment};
use bald_validate_placement::mapping;
use object::elf::{PT_DYNAMIC, PT_GNU_EH_FRAME, PT_GNU_RELRO, PT_LOAD, SHT_DYNAMIC, SHT_NOBITS, SHT_PROGBITS};

fn section(name: &'static [u8], flags: u64, offset: u64, size: u64) -> Section<'static> {
    Section {
        name,
        kind: SHT_PROGBITS,
        flags,
        addr: 0x400000 + offset,
        offset,
        size,
        align: 8,
        entsize: 0,
        link: 0,
        info: 0,
        data: &[],
    }
}

fn segment(kind: u32, flags: u32, offset: u64, filesz: u64, memsz: u64) -> Segment {
    Segment {
        kind,
        flags,
        vaddr: 0x400000 + offset,
        offset,
        filesz,
        memsz,
        align: if kind == PT_LOAD { 4096 } else { 1 },
    }
}

fn image(sections: &[Section<'static>], segments: &[Segment]) -> Elf<'static> {
    let headers = 64 + 56 * (2 + segments.len() as u64);
    let mut elf = Elf {
        kind: 2,
        entry: 0x401000,
        phoff: 64,
        sections: vec![section(b".text", 6, 0x1000, 8)],
        segments: vec![segment(PT_LOAD, 4, 0, headers, headers), segment(PT_LOAD, 5, 0x1000, 8, 8)],
        symbols: vec![],
        relas: vec![],
    };
    elf.sections.extend_from_slice(sections);
    elf.segments.extend_from_slice(segments);
    elf
}

fn check(elf: &Elf<'_>) -> Result<(), ReadError> {
    mapping::check(elf, None, None, None)
}

#[test]
fn relro_can_end_in_a_partial_page_or_be_padded_explicitly() {
    // GNU ld starts near the page end. A Bald image can reserve the tail
    // in memory or back it with the file, including before a BSS-only tail.
    for (start, filesz, memsz) in [(0x2fe0, 8, 8), (0x2000, 8, 4096), (0x2000, 4096, 4096)] {
        let mut elf = image(
            &[section(b".data.rel.ro", 3, start, 8)],
            &[segment(PT_LOAD, 6, start, filesz, memsz), segment(PT_GNU_RELRO, 4, start, filesz, 0x3000 - start)],
        );
        check(&elf).unwrap();
        elf.sections.push(Section { kind: SHT_NOBITS, ..section(b".bss", 3, 0x3000, 96) });
        elf.segments[2].memsz = 0x3060 - start;
        check(&elf).unwrap();
        elf.sections[2].addr -= 8;
        assert!(check(&elf).is_err());
    }
}

#[test]
fn relro_must_cover_all_and_only_the_protected_prefix() {
    let mut elf = image(
        &[section(b".data.rel.ro", 3, 0x2000, 0x1008), section(b".data", 3, 0x4000, 8)],
        &[segment(PT_LOAD, 6, 0x2000, 0x2008, 0x2008), segment(PT_GNU_RELRO, 4, 0x2000, 0x2000, 0x2000)],
    );
    check(&elf).unwrap();
    let good = elf.segments[3];
    for wrong in [
        Segment { kind: 0, ..good },
        Segment { flags: 6, ..good },
        Segment { offset: 0x1000, ..good },
        Segment { vaddr: 0x401000, ..good },
        Segment { filesz: 0x1008, ..good },
        Segment { filesz: 4096, memsz: 4096, ..good },
        Segment { filesz: 0x2008, memsz: 0x3000, ..good },
    ] {
        elf.segments[3] = wrong;
        assert!(matches!(check(&elf), Err(ReadError::Malformed(_))), "{wrong:?}");
    }
    elf.segments[3] = good;
    elf.sections[2].addr = 0x403008;
    elf.sections[2].offset = 0x3008;
    elf.segments[2] = segment(PT_LOAD, 6, 0x2000, 0x1010, 0x1010);
    elf.segments[3].filesz = 0x1010;
    assert!(check(&elf).is_err(), "ordinary writable data shares a protected page");
}

#[test]
fn pie_checks_both_dynamic_and_relocated_data_before_writable_data() {
    let mut elf = image(
        &[
            section(b".data.rel.ro", 3, 0x2000, 8),
            Section { kind: SHT_DYNAMIC, ..section(b".dynamic", 3, 0x2008, 0xa0) },
            section(b".data", 3, 0x3000, 8),
        ],
        &[
            segment(PT_LOAD, 6, 0x2000, 0x1008, 0x1008),
            segment(PT_DYNAMIC, 6, 0x2008, 0xa0, 0xa0),
            segment(PT_GNU_RELRO, 4, 0x2000, 4096, 4096),
        ],
    );
    assert!(check(&elf).is_err());
    assert!(mapping::check_pie(&elf).is_err());
    elf.kind = 3;
    mapping::check_pie(&elf).unwrap();
    elf.sections[1].name = b".data";
    assert!(mapping::check_pie(&elf).is_err());
}

#[test]
fn only_unwind_reservations_may_leave_gaps_in_a_mixed_read_only_load() {
    let mut elf = image(
        &[
            section(b".rodata", 2, 0x2000, 32),
            section(b".eh_frame_hdr", 2, 0x2020, 24),
            section(b".eh_frame", 2, 0x12038, 48),
        ],
        &[segment(PT_LOAD, 4, 0x2000, 0x50068, 0x50068), segment(PT_GNU_EH_FRAME, 4, 0x2020, 24, 24)],
    );
    let replaced = |e: &Elf<'_>| mapping::check(e, None, None, Some(&[]));
    replaced(&elf).unwrap();
    assert!(check(&elf).is_err());
    elf.sections[1].size -= 8;
    assert!(replaced(&elf).is_err());
    elf.sections[1].size += 8;
    elf.sections[3].offset += 8;
    assert!(replaced(&elf).is_err());
    elf.sections[3].offset -= 8;
    elf.segments[2].flags = 6;
    assert!(replaced(&elf).is_err());
}

#[test]
fn patch_loads_allow_live_content_but_no_unowned_bytes() {
    let mut elf = image(
        &[
            section(b".eh_frame_hdr", 2, 0x2000, 24),
            section(b".eh_frame", 2, 0x2018, 48),
            section(b".bald.text", 6, 0x3000, 8),
            section(b".bald.rodata", 2, 0x213000, 8),
            section(b".bald.data", 3, 0x313000, 8),
        ],
        &[
            segment(PT_LOAD, 4, 0x2000, 72, 72),
            segment(PT_GNU_EH_FRAME, 4, 0x2000, 24, 24),
            segment(PT_LOAD, 5, 0x3000, 0x200000, 0x200000),
            segment(PT_LOAD, 4, 0x203000, 0x110000, 0x110000),
            segment(PT_LOAD, 6, 0x313000, 0x40000, 0x40000),
        ],
    );
    let mut bytes = vec![0; 0x353000];
    for start in [0x3000, 0x213000, 0x313000] {
        bytes[start] = 1;
    }
    mapping::check(&elf, None, None, Some(&bytes)).unwrap();
    for unowned in [0x3008, 0x203000, 0x213008, 0x313008] {
        bytes[unowned] = 1;
        assert!(mapping::check(&elf, None, None, Some(&bytes)).is_err());
        bytes[unowned] = 0;
    }
    elf.segments[5].flags = 6;
    assert!(mapping::check(&elf, None, None, Some(&bytes)).is_err());
}

#[test]
fn empty_crt_marker_preserves_word_alignment_but_never_backs_bss() {
    let data = section(b".data", 3, 0x2000, 4);
    let mut bss = section(b".bss", 3, 0x2020, 24);
    bss.kind = SHT_NOBITS;
    bss.align = 32;
    bss.offset = 0x2008;
    let mut elf = image(&[data, bss], &[segment(PT_LOAD, 6, 0x2000, 8, 56)]);
    let with_crt = |elf: &Elf<'_>| mapping::check_static(elf, None, None, None, false, true);
    assert!(check(&elf).is_err());
    with_crt(&elf).unwrap();
    for size in [3, 5, 7, 9, 16, 33] {
        elf.segments[2].filesz = size;
        elf.sections[2].offset = 0x2000 + size;
        assert!(with_crt(&elf).is_err(), "file extent {size}");
    }
}
