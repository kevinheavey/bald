//! Verify the load commands a kernel reads after ordinary section layout.
use bald_args_elf::Magic;
use bald_elf_types::{Arch, EM_X86_64, PT_LOAD};
use bald_layout_builtin_segments::{BuiltinLayout, layout_reusing};
use bald_layout_control::{LayoutControl, SeparateCode};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_placement::Segment;
use bald_output_patch::{ElfHeaderLayout, write_elf_headers};

fn inputs(sizes: [u16; 4], alignments: [u8; 4]) -> [OutputSection; 4] {
    let make = |index: usize, name: &[u8], flags, kind| {
        let mut section = bald_layout_section_init::empty_section(name, flags, kind);
        section.size = u64::from(sizes[index]) + 1;
        section.align = 1 << (alignments[index] & 7);
        section.inputs.add_ordinary();
        section
    };
    [make(0, b".rodata", 2, 1), make(1, b".text", 6, 1), make(2, b".data", 3, 1), make(3, b".bss", 3, 8)]
}

fn group(sections: &[OutputSection], order: &[OutputSectionId], base: u64) -> Vec<Segment> {
    let (segments, _) = bald_layout_segments::build_load_segments(
        &Default::default(),
        sections,
        order,
        (Magic::Normal, Arch::X86_64, false),
        true,
        4096,
        &[],
        (false, false, false),
        (false, None, true, base),
    );
    assert_eq!(segments.len(), 3);
    segments
}

fn emit(sections: &[OutputSection], segments: &[Segment], base: u64, entry: u64) -> [u8; 64 + 3 * 56] {
    let mut header = [0u8; 64 + 3 * 56];
    bald_test_support_par::par(|par| {
        write_elf_headers(
            par,
            &mut header,
            ElfHeaderLayout {
                paged: true,
                arch: Arch::X86_64,
                output_machine: EM_X86_64,
                osabi: 0,
                lld: false,
                pie: false,
                gnu_pie_executable: false,
                entry_addr: entry,
                e_flags: 0,
                phnum: 3,
                spare_program_headers: 0,
                script_phdrs: None,
                dynamic: None,
                base,
                outsecs: sections,
                segments,
                load_align: 4096,
                phdr: false,
                relro: None,
                gnu_property_sec: None,
                note_segments: &[],
                eh_hdr_sec: None,
                sframe_sec: None,
                tls: None,
                stack_exec: false,
                gnu_stack: None,
                s390_pgste: false,
            },
            0,
            0,
        )
    })
    .expect("three ordinary static LOAD headers must fit");
    header
}

fn check_loads(sizes: [u16; 4], alignments: [u8; 4], page_number: u32) {
    let arch = Arch::X86_64;
    let page = 4096u64;
    let mut base = u64::from(page_number) * page;
    let mut sections = inputs(sizes, alignments);
    let order = [0, 1, 2, 3].map(OutputSectionId::from_u32);
    let mut segments = group(&sections, &order, base);
    let headers = 64 + 3 * 56;
    let (mut vaddr, mut off) = (base + headers, headers);
    let control = LayoutControl { separate_code: Some(SeparateCode::Loadable), ..Default::default() };
    layout_reusing(
        BuiltinLayout {
            outsecs: &mut sections,
            order: &order,
            segments: &mut segments,
            section_start: &[],
            control: &control,
            arch,
            magic: Magic::Normal,
            now: false,
            got_plt_header: 0,
            script_addresses: None,
            scriptless: true,
            gnu_insert: None,
            base: &mut base,
            page,
            bss_word: 8,
            relro_enabled: false,
            headerless: false,
            separate: SeparateCode::Loadable,
            headers_apart: false,
            ld_relro: false,
            vaddr: &mut vaddr,
            off: &mut off,
            relro_start: &mut None,
            relro_end: &mut 0,
            relro_pin: None,
        },
        None,
    )
    .unwrap();
    let header = emit(&sections, &segments, base, sections[1].addr);
    let u64_at = |start| u64::from_le_bytes(header[start..start + 8].try_into().unwrap());
    assert_eq!(u64_at(24), sections[1].addr);
    assert_eq!((u64_at(32), &header[54..58]), (64, &[56, 0, 3, 0][..]));
    let mut end_page = 0;
    for (segment, permissions) in [4, 5, 6u32].into_iter().enumerate() {
        let ph = 64 + 56 * segment;
        assert_eq!(u64_at(ph), u64::from(PT_LOAD) | (u64::from(permissions) << 32));
        let (offset, start, filesz, memsz) = (u64_at(ph + 8), u64_at(ph + 16), u64_at(ph + 32), u64_at(ph + 40));
        assert!(filesz <= memsz && offset + filesz <= off);
        assert_eq!(u64_at(ph + 48), page);
        assert_eq!(offset % page, start % page);
        assert!(start / page >= end_page);
        end_page = (start + memsz).div_ceil(page);
        for &index in [&[0][..], &[1], &[2, 3]][segment] {
            let section = &sections[index];
            let end = section.addr + u64::from(sizes[index]) + 1;
            assert_eq!(section.addr % (1 << (alignments[index] & 7)), 0);
            assert!(start <= section.addr && end <= start + memsz);
            if index == 3 {
                assert!(section.addr >= start + filesz);
            } else {
                assert_eq!(section.offset.get(), offset + section.addr - start);
                assert!(end <= start + filesz);
            }
        }
    }
    assert!(sections[2].addr + sections[2].size <= sections[3].addr);
}

#[test]
fn page_boundaries() {
    // All 10,000 independent combinations of section length and alignment.
    // Each section takes lengths 1, 4095, 4096, 4097, 65536 and alignments 1 or 128.
    let sizes = [0, 4094, 4095, 4096, u16::MAX];
    for case in 0..10_000 {
        let digits = [case % 10, case / 10 % 10, case / 100 % 10, case / 1000];
        check_loads(digits.map(|d| sizes[d % 5]), digits.map(|d| if d < 5 { 0 } else { 7 }), 0x400);
    }
}
