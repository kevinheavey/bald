#![forbid(unsafe_code)]

// Test the mapping relation directly with independent ELF records. The
// record reader and the content checkers have their own byte-level tests.
use bald_validate_elf::{Elf, ReadError, Section, Segment};
use bald_validate_mapping as mapping;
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
    let bytes = vec![0; 0x52068];
    let replaced = |e: &Elf<'_>| mapping::check(e, None, None, Some(&bytes));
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
            section(b".eh_frame", 2, 0x12018, 48),
            section(b".bald.text", 6, 0x53000, 8),
            section(b".bald.rodata", 2, 0x263000, 8),
            section(b".bald.data", 3, 0x363000, 8),
        ],
        &[
            segment(PT_LOAD, 4, 0x2000, 0x50048, 0x50048),
            segment(PT_GNU_EH_FRAME, 4, 0x2000, 24, 24),
            segment(PT_LOAD, 5, 0x53000, 0x200000, 0x200000),
            segment(PT_LOAD, 4, 0x253000, 0x110000, 0x110000),
            segment(PT_LOAD, 6, 0x363000, 0x40000, 0x40000),
        ],
    );
    let mut bytes = vec![0; 0x3a3000];
    for start in [0x53000, 0x263000, 0x363000] {
        bytes[start] = 1;
    }
    mapping::check(&elf, None, None, Some(&bytes)).unwrap();
    for unowned in [0x53008, 0x253000, 0x263008, 0x363008] {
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
    let with_crt = |elf: &Elf<'_>| mapping::check_static(elf, None, None, None, false, true, None);
    assert!(check(&elf).is_err());
    with_crt(&elf).unwrap();
    for size in [3, 5, 7, 9, 16, 33] {
        elf.segments[2].filesz = size;
        elf.sections[2].offset = 0x2000 + size;
        assert!(with_crt(&elf).is_err(), "file extent {size}");
    }
}

fn client(pie: bool) -> Elf<'static> {
    use object::elf::{PT_INTERP, SHT_FINI_ARRAY, SHT_INIT_ARRAY, SHT_NOTE};
    let mut elf = image(
        &[
            section(b".init", 6, 0x1000, 8),
            section(b".fini", 6, 0x1010, 8),
            Section { align: 1, ..section(b".interp", 2, 0x200, 16) },
            section(b".eh_frame_hdr", 2, 0x2000, 16),
            section(b".eh_frame", 2, 0x2010, 16),
            Section { kind: SHT_NOTE, ..section(b".note.ABI-tag", 2, 0x2020, 32) },
            Section { kind: SHT_INIT_ARRAY, ..section(b".init_array", 3, 0x3000, 8) },
            Section { kind: SHT_FINI_ARRAY, ..section(b".fini_array", 3, 0x3008, 8) },
            Section { kind: SHT_DYNAMIC, ..section(b".dynamic", 3, 0x3010, 32) },
            // The first three lazy words reside on the protected page.
            section(b".got.plt", 3, 0x3fe8, 32),
            section(b".data", 3, 0x4008, 8),
        ],
        &[
            segment(PT_INTERP, 4, 0x200, 16, 16),
            segment(PT_LOAD, 4, 0x2000, 64, 64),
            Segment { align: 4, ..segment(PT_GNU_EH_FRAME, 4, 0x2000, 16, 16) },
            segment(PT_LOAD, 6, 0x3000, 0x1010, 0x1010),
            Segment { align: 8, ..segment(PT_DYNAMIC, 6, 0x3010, 32, 32) },
            segment(PT_GNU_RELRO, 4, 0x3000, 0x1000, 0x1000),
        ],
    );
    elf.kind = if pie { 3 } else { 2 };
    elf.sections[0] = section(b".text", 6, 0x1008, 8);
    elf.entry = elf.sections[0].addr;
    elf.segments[0] = segment(PT_LOAD, 4, 0, 0x210, 0x210);
    elf.segments[1] = segment(PT_LOAD, 5, 0x1000, 24, 24);
    elf.segments[..3].rotate_right(1);
    elf
}

#[test]
fn hosted_startup_dynamic_and_unwind_views_match_their_loads() {
    for pie in [false, true] {
        let run = |e: &Elf<'_>| mapping::check_client(e, pie, true, None);
        let mut elf = client(pie);
        run(&elf).unwrap();
        assert!(mapping::check_client(&elf, !pie, true, None).is_err());
        assert!(mapping::check_client(&elf, pie, false, None).is_err());
        assert!(mapping::check_pie(&elf).is_err());
        assert!(check(&elf).is_err());
        for i in 0..elf.segments.len() {
            elf.segments[i].flags ^= 2;
            assert!(matches!(run(&elf), Err(ReadError::Malformed(_))), "segment {i}");
            elf.segments[i].flags ^= 2;
            elf.segments[i].offset += 8;
            assert!(run(&elf).is_err(), "segment {i}");
            elf.segments[i].offset -= 8;
        }
        for i in 0..elf.sections.len() {
            elf.sections[i].flags ^= 1;
            assert!(run(&elf).is_err(), "section {i}");
            elf.sections[i].flags ^= 1;
        }
        elf.segments.swap(0, 1);
        assert!(run(&elf).is_err());
        elf.segments.swap(0, 1);
        elf.segments[6].kind = 0;
        assert!(run(&elf).is_err());
        elf.segments[6].kind = PT_DYNAMIC;
        elf.segments[3].filesz += 8;
        elf.segments[3].memsz += 8;
        assert!(matches!(run(&elf), Err(ReadError::Malformed(_))));
    }
}

#[test]
fn empty_crt_markers_can_align_the_end_of_client_data_only() {
    for pie in [false, true] {
        let mut elf = client(pie);
        elf.sections.last_mut().unwrap().size = 4;
        elf.sections.push(Section { kind: SHT_NOBITS, align: 1, ..section(b".bss", 3, 0x4010, 1) });
        elf.segments[5].memsz += 1;
        let mut bytes = vec![0; 0x4010];
        let run = |e: &Elf<'_>, image: &[u8]| mapping::check_client(e, pie, true, Some(image));
        run(&elf, &bytes).unwrap();
        assert!(mapping::check_client(&elf, pie, true, None).is_err());
        bytes[0x400c] = 1;
        assert!(run(&elf, &bytes).is_err());
        bytes[0x400c] = 0;
        elf.segments[5].filesz -= 1;
        assert!(run(&elf, &bytes).is_err());
        elf.segments[5].filesz += 1;
        elf.segments[5].memsz += 8;
        elf.sections.last_mut().unwrap().addr += 8;
        assert!(run(&elf, &bytes).is_err());
    }
}

#[test]
fn arm64_got_page_is_independent_of_the_default_profile() {
    let mut elf = image(
        &[section(b".got", 3, 0x20000, 8), section(b".data", 3, 0x30000, 8)],
        &[segment(PT_LOAD, 6, 0x20000, 0x10008, 0x10008), segment(PT_GNU_RELRO, 4, 0x20000, 65536, 65536)],
    );
    mapping::check_aarch64(&elf).unwrap();
    assert!(check(&elf).is_err());
    elf.segments[3] = segment(PT_GNU_RELRO, 4, 0x20000, 4096, 4096);
    assert!(mapping::check_aarch64(&elf).is_err());
    elf.sections[2] = section(b".data", 3, 0x21000, 8);
    elf.segments[2] = segment(PT_LOAD, 6, 0x20000, 0x1008, 0x1008);
    check(&elf).unwrap();
    assert!(mapping::check_aarch64(&elf).is_err());
}

#[test]
fn arm64_explicit_padding_exactly_occupies_the_zero_fill_tail() {
    let pad = Section { kind: SHT_NOBITS, align: 1, ..section(b".relro_padding", 3, 0x20208, 0xdf8) };
    let mut elf = image(
        &[section(b".got", 3, 0x20200, 8), pad],
        &[segment(PT_LOAD, 6, 0x20200, 8, 0xe00), segment(PT_GNU_RELRO, 4, 0x20200, 8, 0xe00)],
    );
    mapping::check_aarch64(&elf).unwrap();
    assert!(check(&elf).is_err());
    for wrong in [
        Section { addr: pad.addr + 1, ..pad },
        Section { size: pad.size - 1, ..pad },
        Section { kind: SHT_PROGBITS, ..pad },
        Section { offset: pad.offset + 1, ..pad },
    ] {
        elf.sections[2] = wrong;
        assert!(mapping::check_aarch64(&elf).is_err());
    }
    elf.sections[2] = pad;
    elf.segments[2].memsz -= 1;
    assert!(mapping::check_aarch64(&elf).is_err());
}

#[test]
fn hosted_probe_base_can_precede_the_exception_and_unwind_tables() {
    let mut elf = client(true);
    let check = |elf: &Elf<'_>| mapping::check_client(elf, true, true, None);
    elf.sections[4] = section(b".rodata", 2, 0x2000, 8);
    elf.sections[5] = Section { align: 1, ..section(b".stapsdt.base", 2, 0x2008, 1) };
    elf.sections[6] = Section { align: 4, ..section(b".gcc_except_table", 2, 0x200c, 4) };
    elf.sections.extend([section(b".eh_frame_hdr", 2, 0x2010, 16), section(b".eh_frame", 2, 0x2020, 32)]);
    elf.segments[4] = Segment { align: 4, ..segment(PT_GNU_EH_FRAME, 4, 0x2010, 16, 16) };
    check(&elf).unwrap();
    let base = elf.sections[5];
    for bad in [
        Section { size: 2, ..base },
        Section { flags: 3, ..base },
        Section { offset: base.offset + 1, ..base },
        Section { name: b".other", ..base },
    ] {
        elf.sections[5] = bad;
        assert!(check(&elf).is_err(), "{bad:?}");
    }
}

#[test]
fn a_read_only_registry_may_precede_but_not_split_unwind_tables() {
    let mut elf = client(true);
    let check = |elf: &Elf<'_>| mapping::check_client(elf, true, true, None);
    elf.sections[4] = section(b".rodata", 2, 0x2000, 8);
    elf.sections[5] = section(b"registry", 2, 0x2008, 8);
    elf.sections[6] = section(b".eh_frame_hdr", 2, 0x2010, 16);
    elf.sections.push(section(b".eh_frame", 2, 0x2020, 32));
    elf.segments[4] = Segment { align: 4, ..segment(PT_GNU_EH_FRAME, 4, 0x2010, 16, 16) };
    check(&elf).unwrap();
    elf.sections[5].flags = 3;
    assert!(check(&elf).is_err());
    elf.sections[5] = section(b".eh_frame_hdr", 2, 0x2008, 16);
    elf.sections[6] = section(b"registry", 2, 0x2018, 8);
    elf.segments[4] = Segment { align: 4, ..segment(PT_GNU_EH_FRAME, 4, 0x2008, 16, 16) };
    assert!(check(&elf).is_err());
}
