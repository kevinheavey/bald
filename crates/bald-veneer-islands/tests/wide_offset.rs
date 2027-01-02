use bald_elf_types::{SHF_ALLOC, SHF_EXECINSTR, SHT_PROGBITS};
use bald_layout_bin_types::Bin;
use bald_layout_merge_types::OutputSectionId;
use bald_layout_placement::{DROPPED, Placement, Placements};
use bald_test_support_output_section::section;
use bald_veneer_islands::{IslandSection, Islands};

#[test]
fn inserting_a_veneer_promotes_a_narrow_offset() {
    const LIMIT: u64 = 1 << 32;
    let output = OutputSectionId::from_u32(0);
    let original = LIMIT - 8;
    let mut row = Placements::dropped(4);
    for (i, offset) in [0, original - 8, original].into_iter().enumerate() {
        row.set(i, Placement { out_sec: output.into(), offset });
    }

    let mut bin = Bin {
        placements: vec![row],
        metadata: bald_layout_types::MetadataLayout {
            build_id: None,
            package: None,
            memtag: None,
            gnu_property: None,
            riscv_attributes: None,
            arm_attributes: None,
            sframe: None,
            landing_pads: false,
        },
        outsecs: Default::default(),
        placement_candidates: Default::default(),
        merge: Default::default(),
        merge_writes: Default::default(),
        many_merge_frags: Default::default(),
        common_offsets: Default::default(),
        common_sec: Default::default(),
        tls_common_sec: Default::default(),
        script_plans: Default::default(),
        class_spills: Default::default(),
        script_merge: Default::default(),
        script_aux: Default::default(),
        script_data: Default::default(),
        script_fills: Default::default(),
        link_order_targets: Default::default(),
        stack_exec: Default::default(),
        link_warnings: Default::default(),
        eh_frame_inputs: Default::default(),
        hosted: Default::default(),
        arm_exidx_deletions: Default::default(),
    };
    bin.outsecs.secs.push(section(b".text", SHF_ALLOC | SHF_EXECINSTR, SHT_PROGBITS, LIMIT, 8, 0));
    let group = IslandSection {
        output,
        alignment: 8,
        positions: vec![original],
        counts: vec![1],
        phase: 0,
        granule: 8,
        anchors: vec![None],
        wide: vec![false],
    };
    let islands = Islands { range: 1 << 27, sections: vec![group], stride: 16, ..Default::default() };
    bald_test_support_par::par(|p| islands.apply(p, &mut bin));
    let row = &bin.placements[0];

    assert_eq!(bin.outsecs.secs[0].size, LIMIT + 16);
    assert!(row.at(0).offset == 0);
    assert!(row.at(1).offset == original - 8);
    assert!(row.at(2).offset == LIMIT + 8);
    assert!(row.target(3) == DROPPED);
}
