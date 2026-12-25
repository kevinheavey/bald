//! How far distances may drift in a layout.
use bald_address_domains::{FileOffset, Lma};
use bald_elf_types::SHF_ALLOC;
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_placement::Segment;
use bald_layout_relax_drift::{Drift, reaches};

fn section(name: &str, addr: u64, size: u64, align: u64, flags: u64) -> OutputSection {
    OutputSection {
        mbind_node: 0,
        name: name.as_bytes().into(),
        flags,
        sh_type: bald_elf_types::SHT_PROGBITS,
        align,
        size,
        entsize: 0,
        addr,
        lma: Lma::at_vma(addr),
        offset: FileOffset::new(addr),
        rank: 0,
        inputs: bald_output_section_bits::HostedInputs::NONE,
        script_command: None,
        script_name_primary: true,
        backend_metadata: bald_output_section_bits::BackendMetadata::NONE,
        script_input_policy: bald_output_section_bits::ScriptInputPolicy::NONE,
    }
}

fn segment(first: usize, last: usize) -> Segment {
    Segment { flags: 0, first, last, vaddr: 0, paddr: 0, offset: 0, filesz: 0, memsz: 0, align: 0 }
}

#[test]
fn margins_follow_the_boundaries_between_the_two_places() {
    let x = SHF_ALLOC | bald_elf_types::SHF_EXECINSTR;
    let w = SHF_ALLOC | bald_elf_types::SHF_WRITE;
    let outsecs = vec![
        section(".text", 0x1000, 0x800, 4, x),
        section(".plt", 0x1800, 0x40, 16, x),
        section(".data", 0x3000, 0x100, 8, w),
    ];
    let order: Vec<_> = (0..3).map(OutputSectionId::from_usize_unchecked).collect();
    let segments = [segment(0, 1), segment(2, 2)];
    let drift = Drift::new(&outsecs, &order, &segments, 0x1000, false);
    let margin = |drift: &Drift<'_>, to| drift.margin(&outsecs, 0, to, || None);
    assert_eq!(margin(&drift, 0x1100), Some(3));
    assert_eq!(margin(&drift, 0x1810), Some(15));
    assert_eq!(margin(&drift, 0x3010), Some(0x2000));
    // Nothing is there: an absolute address does not move with code.
    assert_eq!(margin(&drift, 0x2000), None);
    assert_eq!(margin(&drift, 0x3100), None);
    // A label where .plt starts may be .text's last.
    assert_eq!(drift.margin(&outsecs, 0, 0x1800, || Some(1)), Some(15));
    assert_eq!(drift.margin(&outsecs, 0, 0x1800, || Some(0)), Some(0x2000));
    let incomplete = Drift::new(&outsecs, &order, &segments[..1], 0x1000, false);
    assert_eq!(margin(&incomplete, 0x3010), Some(0x2000));
    let pinned = Drift::new(&outsecs, &order, &segments, 0x1000, true);
    assert_eq!(margin(&pinned, 0x1100), Some(4095));
    assert_eq!(margin(&pinned, 0x1810), None);
    assert_eq!(pinned.margin(&outsecs, 0, 0x1000, || Some(2)), None);
    // `-n` maps all of it with one segment; `-N` has no pages at all.
    let one = Drift::new(&outsecs, &order, &[segment(0, 2)], 0x1000, false);
    assert_eq!((margin(&one, 0x1810), margin(&one, 0x3010)), (Some(15), Some(0x2000)));
    let packed = Drift::new(&outsecs, &order, &[segment(0, 2)], 1, false);
    assert_eq!(margin(&packed, 0x3010), Some(15));
}

#[test]
fn reach_holds_back_the_margin_on_both_sides() {
    assert!(reaches(-2048, 0, -2048, 2048));
    assert!(!reaches(-2048, 1, -2048, 2048));
    assert!(reaches(2040, 7, -2048, 2048));
    assert!(!reaches(2041, 7, -2048, 2048));
    assert!(!reaches(i64::MAX, 1, i64::MIN, i64::MAX));
}
