use bald_address_domains::FileOffset;
use bald_elf_abi::Rela;
use bald_elf_types::{Arch, SHF_ALLOC, SHT_NOBITS, SHT_PROGBITS};
use bald_layout_merge_types::OutputSection;
use bald_output_plt::{RelAddends, put_reloc};
use bald_parallel_write::image::ImageMut;

fn section(index: u64, sh_type: u32, size: u64, addr: u64) -> OutputSection {
    OutputSection {
        offset: FileOffset::new(16 + 8 * index),
        inputs: bald_output_section_bits::HostedInputs::NONE,
        ..bald_test_support_output_section::section(b"", SHF_ALLOC, sh_type, size, 4, addr)
    }
}

/// The offset at which the addend for `addr` is stored, if any.
fn place(sections: &[OutputSection], addr: u64) -> Option<usize> {
    let mut out = vec![0; 16 + 8 * (sections.len() + 1)];
    let addends = RelAddends::default();
    let record = Rela { r_offset: addr, r_info: 8, r_addend: 0x55 };
    put_reloc(&mut ImageMut::new(&mut out), Arch::X86, Some((sections, &addends)), &mut 0, record).unwrap();
    let mut stored = None;
    addends.apply_noting(&mut ImageMut::new(&mut out), Arch::X86, |at| stored = Some(at));
    stored
}

#[test]
fn an_addend_goes_to_the_first_section_at_its_address() {
    // Few and many sections in descending order, with holes, empty ones and
    // .bss; then an overlay whose second member shares its first one's address.
    for (count, overlay) in [(10, false), (100, false), (10, true), (100, true)] {
        let mut sections: Vec<_> = (0..count)
            .map(|i| {
                let sh_type = if i % 7 == 3 { SHT_NOBITS } else { SHT_PROGBITS };
                section(i, sh_type, if i % 5 == 4 { 0 } else { 8 }, 0x1000 + 12 * (count - i))
            })
            .collect();
        if overlay {
            let addr = sections[count as usize - 2].addr;
            sections.push(section(count, SHT_PROGBITS, 8, addr));
        }
        for addr in 0x1000..0x1000 + 12 * (count + 2) {
            let holds = |s: &&OutputSection| s.sh_type != SHT_NOBITS && (s.addr..s.addr + s.size).contains(&addr);
            let expected = sections.iter().find(holds).map(|s| (s.offset.get() + addr - s.addr) as usize);
            assert_eq!(place(&sections, addr), expected, "{count} {overlay} {addr:#x}");
        }
    }
}
