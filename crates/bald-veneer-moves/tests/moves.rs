use bald_address_domains::FileOffset;
use bald_elf_types::{SHF_ALLOC, SHF_EXECINSTR, SHT_NOBITS, SHT_PROGBITS};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_output_section_bits::{BackendMetadata, HostedInputs};
use bald_veneer_moves::Moves;
use bald_veneer_pads::Pads;

fn section(addr: u64, size: u64, sh_type: u32) -> OutputSection {
    OutputSection {
        offset: FileOffset::new(addr),
        inputs: HostedInputs::NONE,
        backend_metadata: BackendMetadata::generated(16, false),
        ..bald_test_support_output_section::section(
            b".x".as_slice(),
            SHF_ALLOC | SHF_EXECINSTR,
            sh_type,
            size,
            16,
            addr,
        )
    }
}

const TEXT: OutputSectionId = OutputSectionId::from_usize_unchecked(0);
const PLT: OutputSectionId = OutputSectionId::from_usize_unchecked(1);

#[test]
fn inputs_move_by_the_islands_before_them_and_later_outputs_by_their_address() {
    // `.text` gets a 32-byte island at 0x1000 and a 64-byte one at 0x3000.
    let planned = [(0x1000, 0x4000), (0x5000, 0x100)];
    let now = [section(0x1000, 0x4000 + 96, SHT_PROGBITS), section(0x5060, 0x100, SHT_PROGBITS)];
    let pads = Pads::default();
    let islands = [(TEXT, vec![(0x1000, 32), (0x3000, 64)])];
    let moves = Moves::new(&planned, &now, islands.into_iter(), &pads).unwrap();
    assert_eq!(moves.site(TEXT, 0x1800), Some(0x1800));
    // An island at an input's offset goes before that input.
    assert_eq!(moves.site(TEXT, 0x2000), Some(0x2000 + 32));
    assert_eq!(moves.site(TEXT, 0x4000), Some(0x4000 + 96));
    assert_eq!(moves.target(0x2004), Some(0x2004 + 32));
    assert_eq!(moves.target(0x5010), Some(0x5070));
    // Past every output, or where one ends and the next starts, nothing is
    // known: routing resolves those branches again.
    assert_eq!(moves.target(0x9000), None);
}

#[test]
fn an_output_that_grew_otherwise_or_a_shared_boundary_is_not_mapped() {
    let planned = [(0x1000, 0x1000), (0x2000, 0x100)];
    // `.text` did not grow, but its neighbour did by bytes no island explains.
    let now = [section(0x1000, 0x1000, SHT_PROGBITS), section(0x2000, 0x180, SHT_PROGBITS)];
    let pads = Pads::default();
    let moves = Moves::new(&planned, &now, std::iter::empty(), &pads).unwrap();
    assert_eq!(moves.site(TEXT, 0x1100), Some(0x1100));
    assert_eq!(moves.site(PLT, 0x2010), None);
    assert_eq!(moves.target(0x2010), None);
    // 0x2000 ends `.text` as well as starting the next output.
    assert_eq!(moves.target(0x2000), None);
}

#[test]
fn only_overlapping_contents_refuse_the_map() {
    let planned = [(0x1000, 0x1000), (0x1800, 0x100)];
    let pads = Pads::default();
    let bss = [section(0x1000, 0x1000, SHT_PROGBITS), section(0x1800, 0x100, SHT_NOBITS)];
    assert!(Moves::new(&planned, &bss, std::iter::empty(), &pads).is_some());
    let data = [section(0x1000, 0x1000, SHT_PROGBITS), section(0x1800, 0x100, SHT_PROGBITS)];
    assert!(Moves::new(&planned, &data, std::iter::empty(), &pads).is_none());
}

#[test]
fn paired_moves_match_separate_lookups_across_islands_and_endpoints() {
    let pads = Pads::default();
    let planned = [(0x1000, 0x1000), (0x2000, 0x100)];
    for count in [0, 1, 2, 3, 8, 9, 25] {
        let bytes = 16 * count;
        let now = [section(0x1080, 0x1000 + bytes, SHT_PROGBITS), section(0x2080 + bytes, 0x100, SHT_PROGBITS)];
        let spans: Vec<_> = (0..count).map(|i| (8 + 16 * (i / 2), 16)).collect();
        let moves = Moves::new(&planned, &now, [(TEXT, spans.clone())].into_iter(), &pads).unwrap();
        for offset in 0..256 {
            let site = 0x1000 + offset;
            let shift: u64 = spans.iter().filter(|&&(pos, _)| pos <= offset).map(|&(_, n)| n).sum();
            assert_eq!(moves.site(TEXT, site), Some(0x1080 + offset + shift));
            for target in [0, 0xfff, 0x1000, 0x1008, site + 1, 0x1fff, 0x2000, 0x2004, 0x2100, u64::MAX] {
                assert_eq!(moves.pair(TEXT, site, target), moves.site(TEXT, site).zip(moves.target(target)));
            }
        }
        // The very start of the caller's own output is also the preceding
        // output's end. It must still be resolved from the symbol.
        assert_eq!(moves.pair(PLT, 0x2004, 0x2000), None);
    }
}

#[test]
fn a_nobits_source_does_not_claim_addresses_of_an_overlapping_output() {
    let pads = Pads::default();
    let planned = [(0x1000, 0x1000), (0x1800, 0x100)];
    let now = [section(0x1100, 0x1000, SHT_PROGBITS), section(0x1a00, 0x100, SHT_NOBITS)];
    let moves = Moves::new(&planned, &now, std::iter::empty(), &pads).unwrap();
    assert_eq!(moves.pair(PLT, 0x1804, 0x1808), Some((0x1a04, 0x1908)));
}
