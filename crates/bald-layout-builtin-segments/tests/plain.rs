//! The default GNU layout has its own loop. It must place sections like the general one.
use bald_args_elf::Magic;
use bald_elf_types::{Arch, SHF_ALLOC, SHF_EXECINSTR, SHF_TLS, SHF_WRITE, SHT_NOBITS, SHT_PROGBITS};
use bald_layout_builtin_segments::{BuiltinLayout, layout};
use bald_layout_control::{LayoutControl, SeparateCode};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_placement::Segment;
use bald_test_support_output_section::section;

const DATA: u64 = SHF_ALLOC | SHF_WRITE;
/// Name, flags, type, size and alignment, by the LOAD that each belongs to.
type Kind = (&'static str, u64, u32, u64, u64);
const KINDS: [&[Kind]; 3] = [
    &[
        (".rodata", SHF_ALLOC, SHT_PROGBITS, 0x1234, 32),
        (".rodata.wide", SHF_ALLOC, SHT_PROGBITS, 3, 0x2000),
        (".rodata.empty", SHF_ALLOC, SHT_PROGBITS, 0, 16),
    ],
    &[
        (".text", SHF_ALLOC | SHF_EXECINSTR, SHT_PROGBITS, 0x123, 16),
        (".text.wide", SHF_ALLOC | SHF_EXECINSTR, SHT_PROGBITS, 0x1000, 0x4000),
    ],
    &[
        (".tdata", DATA | SHF_TLS, SHT_PROGBITS, 9, 8),
        (".tbss", DATA | SHF_TLS, SHT_NOBITS, 0x21, 64),
        (".init_array", DATA, SHT_PROGBITS, 24, 8),
        (".got.plt", DATA, SHT_PROGBITS, 40, 8),
        (".data", DATA, SHT_PROGBITS, 0x11, 32),
        (".bss", DATA, SHT_NOBITS, 0x1003, 64),
        (".empty", DATA, SHT_PROGBITS, 0, 0x2000),
    ],
];

type Placed = (Vec<(u64, u64, u64)>, Vec<[u64; 6]>, [u64; 3], Option<u64>, u64);

fn place(groups: &[Vec<OutputSection>], starts: &[(String, u64)], policy: u32, separate: SeparateCode) -> Placed {
    let mut outsecs: Vec<_> = groups.iter().flatten().cloned().collect();
    let order: Vec<_> = (0..outsecs.len()).map(|id| OutputSectionId::from_u32(u32::try_from(id).unwrap())).collect();
    let mut first = 0;
    let mut segments = Vec::new();
    for group in groups.iter().filter(|group| !group.is_empty()) {
        segments.push(Segment {
            flags: group[0].perm().bits(),
            first,
            last: first + group.len() - 1,
            vaddr: 0,
            paddr: 0,
            offset: 0,
            filesz: 0,
            memsz: 0,
            align: 0,
        });
        first += group.len();
    }
    let (mut base, mut relro_start, mut relro_end) = (0x400000 + if policy & 1 != 0 { 0x230 } else { 0 }, None, 0);
    let (mut vaddr, mut off) = (base + 0x190, 0x190);
    layout(BuiltinLayout {
        outsecs: &mut outsecs,
        order: &order,
        segments: &mut segments,
        section_start: starts,
        control: &LayoutControl::default(),
        arch: Arch::X86_64,
        magic: Magic::Normal,
        now: policy & 2 != 0,
        got_plt_header: 24,
        script_addresses: None,
        scriptless: true,
        base: &mut base,
        page: 0x1000,
        bss_word: 8,
        relro_enabled: policy & 4 != 0,
        headerless: false,
        separate,
        headers_apart: policy & 8 != 0,
        ld_relro: false,
        gnu_insert: None,
        vaddr: &mut vaddr,
        off: &mut off,
        relro_start: &mut relro_start,
        relro_end: &mut relro_end,
        relro_pin: None,
    })
    .unwrap();
    (
        outsecs.iter().map(|s| (s.addr, s.offset.get(), s.size)).collect(),
        segments.iter().map(|s| [s.vaddr, s.paddr, s.offset, s.filesz, s.memsz, s.align]).collect(),
        [base, vaddr, off],
        relro_start,
        relro_end,
    )
}

#[test]
fn an_option_that_places_no_section_moves_nothing() {
    // This name is in no layout, so the general loop runs without an address to use.
    let unrelated = [("absent".to_owned(), 0x1234)];
    let pick = |group: usize, mask: usize| -> Vec<OutputSection> {
        let kinds = KINDS[group].iter().enumerate().filter(|(bit, _)| mask >> bit & 1 != 0);
        kinds
            .map(|(_, &(name, flags, sh_type, size, align))| {
                let mut section = section(name.as_bytes(), flags, sh_type, size, align, 0);
                if name == ".got.plt" {
                    section.inputs.set_lazy_binding_slots::<true>();
                }
                section
            })
            .collect()
    };
    let mut layouts = std::collections::HashSet::new();
    for case in 0..1 << KINDS.iter().map(|kinds| kinds.len()).sum::<usize>() {
        let groups = [pick(0, case & 7), pick(1, case >> 3 & 3), pick(2, case >> 5)];
        if case & 31 == 0 {
            continue;
        }
        for policy in 0..16 {
            for separate in [SeparateCode::Code, SeparateCode::Loadable] {
                let found = place(&groups, &[], policy, separate);
                assert_eq!(found, place(&groups, &unrelated, policy, separate), "case {case}, policy {policy}");
                layouts.insert(found);
            }
        }
    }
    assert!(layouts.len() > 10_000, "{}", layouts.len());
}
