#![forbid(unsafe_code)]
use bald_validate_elf::{Elf, Section, Segment};
use bald_validate_reserve::{capacities, frame_padding, spare};
const LOAD: u32 = 1;

fn section(name: &'static [u8], offset: u64, size: u64) -> Section<'static> {
    Section { name, kind: 1, flags: 2, addr: offset, offset, size, align: 8, entsize: 0, link: 0, info: 0, data: &[] }
}

fn image(sections: Vec<Section<'static>>) -> Elf<'static> {
    Elf { kind: 3, entry: 0, phoff: 64, sections, segments: vec![], symbols: vec![], relas: vec![] }
}

#[test]
fn small_and_scaled_reserves_include_written_and_read_only_data() {
    let mut elf = image(vec![section(b".text", 0, 0x1000)]);
    assert_eq!(capacities(&elf).unwrap(), [0x200000, 0x100000, 0x40000]);
    elf.sections[0].size = 0x9c16497;
    elf.sections.extend([
        section(b".rodata", 0, 0x61be70),
        section(b".gcc_except_table", 0, 0x488658),
        section(b".data", 0, 0x4cc8),
        section(b".data.rel.ro", 0, 0x3cfbb8),
        section(b".bss", 0, 0x5f28),
    ]);
    assert_eq!(capacities(&elf).unwrap(), [0x4e0c000, 0x2aa000, 0xf7000]);
    elf.sections.push(section(b".dynstr", 0, 0x100000));
    assert_eq!(capacities(&elf).unwrap()[1], 0x4ca000);
    elf.sections.push(section(b".dynsym", 0, u64::MAX));
    assert!(capacities(&elf).is_err());
}

#[test]
fn appended_frames_must_fit_the_original_room() {
    let lsda = Section { align: 4, ..section(b".gcc_except_table", 0x42080, 8) };
    let elf = image(vec![lsda]);
    let frame = section(b".eh_frame", 0x2000, 0x60);
    assert_eq!(frame_padding(&elf, &frame).unwrap(), 0x40020);
    for size in [0x3c, 0x41, 0x40084] {
        assert!(frame_padding(&elf, &Section { size, ..frame }).is_err());
    }
    let shifted = image(vec![Section { addr: lsda.addr + 4, ..lsda }]);
    assert!(frame_padding(&shifted, &frame).is_err());
    let note = Section { kind: 7, align: 4, ..section(b".note.ABI-tag", 0x42080, 32) };
    assert_eq!(frame_padding(&image(vec![note]), &frame).unwrap(), 0x40020);
    for bad in [Section { kind: 1, ..note }, Section { size: 31, ..note }, Section { offset: note.offset + 4, ..note }]
    {
        assert!(frame_padding(&image(vec![bad]), &frame).is_err());
    }
    assert_eq!(bald_validate_reserve::initial_frame_size(&image(vec![note]), &frame).unwrap(), 0x40);
}

#[test]
fn final_frame_reserve_requires_one_exact_read_only_mapping() {
    let frame = section(b".eh_frame", 0x2000, 0x60);
    let load =
        Segment { kind: LOAD, flags: 4, offset: 0x1000, vaddr: 0x1000, filesz: 0x41080, memsz: 0x41080, align: 4096 };
    let mut elf = image(vec![frame]);
    elf.segments.push(load);
    assert_eq!(frame_padding(&elf, &frame).unwrap(), 0x40020);
    for bad in [
        Segment { flags: 6, ..load },
        Segment { vaddr: 0x2000, ..load },
        Segment { filesz: 0x4107c, memsz: 0x4107c, ..load },
        Segment { filesz: 0x41078, ..load },
    ] {
        elf.segments[0] = bad;
        assert!(frame_padding(&elf, &frame).is_err());
    }
    elf.segments = vec![load, load];
    assert!(frame_padding(&elf, &frame).is_err());
    elf.segments.pop();
    elf.entry = 0x1100;
    assert!(frame_padding(&elf, &frame).is_err());
}

#[test]
fn patch_loads_have_exact_permissions_positions_sizes_and_zero_tails() {
    let mut elf = image(vec![
        section(b".text", 0, 0x1000),
        section(b".strtab", 0x1000, 0x100),
        section(b".symtab", 0x344000, 0x100),
    ]);
    let load =
        |offset, vaddr, flags, filesz| Segment { kind: LOAD, offset, vaddr, flags, filesz, memsz: filesz, align: 4096 };
    elf.segments = vec![
        load(0, 0, 6, 0x1000),
        load(0x4000, 0x2000, 5, 0x200000),
        load(0x204000, 0x202000, 4, 0x100000),
        load(0x304000, 0x302000, 6, 0x40000),
    ];
    let mut raw = vec![0; 0x344000];
    for (index, name, size, flags, align) in
        [(1, b".bald.text".as_slice(), 0, 6, 16), (2, b".bald.rodata", 17, 2, 16), (3, b".bald.data", 1, 3, 8)]
    {
        let p = elf.segments[index];
        let s = Section { flags, addr: p.vaddr, align, ..section(name, p.offset, size) };
        spare(&elf, &p, &s, &raw, &[], None).unwrap();
        for wrong in [
            Segment { memsz: p.filesz + 1, ..p },
            Segment { filesz: p.filesz + 4096, memsz: p.memsz + 4096, ..p },
            Segment { flags: 7, ..p },
            Segment { offset: p.offset + 4096, ..p },
            Segment { vaddr: p.vaddr + 4096, ..p },
        ] {
            assert!(spare(&elf, &wrong, &s, &raw, &[], None).is_err());
        }
        for at in [p.offset + s.size, p.offset + p.filesz - 1] {
            raw[at as usize] = 1;
            assert!(spare(&elf, &p, &s, &raw, &[], None).is_err());
            raw[at as usize] = 0;
        }
    }
}
