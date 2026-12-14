#[kani::proof]
fn margin_covers_every_aligned_drift() {
    let bits = if kani::any() {
        16
    } else if kani::any() {
        21
    } else {
        28
    };
    let (from, to, addend): (u64, u64, i64) = kani::any();
    let delta = i128::from(to) + i128::from(addend) - i128::from(from);
    let margin = kani::any::<u64>() & !3;
    let m = i128::from(margin);
    let limit = 1i128 << (bits - 1);
    let ok = super::fits_margin(delta, bits, margin);
    assert_eq!(ok, delta % 4 == 0 && delta - m >= -limit && delta + m < limit);
    let drift = i128::from(kani::any::<i64>()) & !3;
    if ok && (-m..=m).contains(&drift) {
        assert!((-limit..limit).contains(&(delta + drift)) && (delta + drift) % 4 == 0);
    }
    kani::cover!(ok && m > 0 && delta - m == -limit, "lower reach endpoint");
    kani::cover!(!ok && m == limit && delta == 0, "no reach left");
}

// Three one-page outputs, with a data page between the two code pages.
// A local branch fits even the shortest immediate before incremental growth.
// Supply a decoded branch or an adjacent pair to both pruning passes.
#[kani::proof]
#[kani::unwind(4)]
fn tail_growth_cannot_discard_an_out_of_range_branch() {
    use super::{Destination, Location};
    use crate::{BranchAddend, ImportThunks, OutSec, OutputSectionId, SectionPlan, Site, Target};
    use bald_coff_types::{IMAGE_REL_ARM64_BRANCH14, IMAGE_REL_ARM64_BRANCH19, IMAGE_REL_ARM64_BRANCH26};
    use bald_pe_write_plan::Placement;

    let (kind, reach) = if kani::any() {
        (IMAGE_REL_ARM64_BRANCH14, 32_i64 << 10)
    } else if kani::any() {
        (IMAGE_REL_ARM64_BRANCH19, 1_i64 << 20)
    } else {
        (IMAGE_REL_ARM64_BRANCH26, 128_i64 << 20)
    };
    let cross = kani::any::<bool>();
    let backwards = kani::any::<bool>();
    let incremental = kani::any::<bool>();
    let source = if backwards { 2 } else { 0 };
    let target = 2 - source;
    let code = |executable| OutSec {
        number: None,
        name: vec![],
        chars: if executable { 0x6000_0020 } else { 0x4000_0040 },
        align: 4,
        size: 4096,
        rva: 0,
        file_off: 0,
        has_raw: true,
        initialized_size: None,
    };
    let placement = |i| Placement { out: OutputSectionId::from_usize_unchecked(i), ..Placement::default() };
    let sections = std::mem::ManuallyDrop::new(SectionPlan {
        script_outputs: vec![],
        contribution_order: vec![],
        comdats: vec![],
        out_index: Default::default(),
        traditional_import: None,
        warnings: vec![],
        deferred_merges: vec![],
        placements: vec![vec![placement(source), placement(target)]],
        outsecs: vec![code(true), code(false), code(true)],
    });
    let span = crate::image_span(&sections.outsecs, crate::ImageSpan::start(1, 0).unwrap(), 4096).unwrap();
    let imports = std::mem::ManuallyDrop::new(ImportThunks::default());
    if kani::any() {
        // Two TBZs, both directly reachable before growth. A 64 KiB
        // reserve makes each cross-output branch unreachable. The exact
        // pass must keep both sites whenever either crosses outputs.
        let site = |relocation| Site {
            object: 0,
            section: 0,
            relocation,
            offset: (4 * relocation) as u64,
            bits: crate::arm64_branch_bits(IMAGE_REL_ARM64_BRANCH14).unwrap(),
            #[cfg(target_pointer_width = "64")]
            addend: BranchAddend::default(),
            target: Target::Local(0, relocation, BranchAddend::default()),
        };
        let second: bool = kani::any();
        let destination =
            |other: bool| Some(Destination::Input(Location { object: 0, section: usize::from(other), value: 0 }));
        let mut pair = vec![site(0), site(1)];
        crate::prune_sites(&mut pair, &sections, (span, true), None, (&imports, 0), |sites| {
            assert!(sites.len() == 2 && sites[0].relocation == 0 && sites[1].relocation == 1);
            vec![destination(cross), destination(second)]
        });
        if cross || second {
            assert!(pair.len() == 2);
            assert!(pair[0].relocation == 0 && pair[0].offset == 0);
            assert!(pair[1].relocation == 1 && pair[1].offset == 4);
        } else {
            assert!(pair.is_empty());
        }
        kani::cover!(!cross && second && pair.len() == 2, "only the second branch needs a thunk");
        return;
    }
    let offset = || kani::any::<u32>() & 4092;
    let (pc, symbol, effective) = (offset(), offset(), offset());
    let addend = BranchAddend::new(effective as i32 - symbol as i32).unwrap();
    let site = Site {
        object: 0,
        section: 0,
        relocation: 0,
        offset: u64::from(pc),
        bits: crate::arm64_branch_bits(kind).unwrap(),
        #[cfg(target_pointer_width = "64")]
        addend,
        target: Target::Local(0, 0, addend),
    };
    let mut kept = vec![site];
    crate::prune_sites(&mut kept, &sections, (span, incremental), None, (&imports, 0), |_| {
        vec![Some(Destination::Input(Location { object: 0, section: usize::from(cross), value: symbol }))]
    });

    // Rebuild the final displacement independently of the planner's span.
    let reserve = if incremental { kani::any::<u32>() & !4095 } else { 0 };
    kani::assume(reserve <= u32::MAX - 4 * 4096);
    let gap = 8192 + i64::from(reserve);
    let movement = if !cross {
        0
    } else if backwards {
        -gap
    } else {
        gap
    };
    let delta = movement + i64::from(effective) - i64::from(pc);
    if !(-reach..reach).contains(&delta) {
        assert!(kept.len() == 1);
    }
    assert!(kept.is_empty() == !(cross && incremental));
    kani::cover!(kind == IMAGE_REL_ARM64_BRANCH14 && reserve == 320 * 1024 && delta >= reach, "TBZ beyond a tail");
    kani::cover!(kind == IMAGE_REL_ARM64_BRANCH19 && delta == reach, "first unreachable forward conditional");
    kani::cover!(kind == IMAGE_REL_ARM64_BRANCH26 && delta == -reach - 4, "first unreachable backward call");
    kani::cover!(cross && !incremental && kept.is_empty(), "small fixed image");
    kani::cover!(!cross && reserve > 0 && kept.is_empty(), "same output survives growth directly");
}

include!("../../tests/kani/induction.rs");
