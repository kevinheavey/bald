use super::*;
use bald_binary_read::endian::{ByteOrder, Le};
use bald_pe_write_plan::Placement;
#[test]
fn deferred_default_merges_do_not_force_unused_branch_islands() {
    // One ARM64 BL relocation to an external name. Its input symbol may
    // be an absolute declaration overridden by a real definition later.
    let mut bytes = vec![0u8; 96];
    Le::put_at::<u16>(&mut bytes, 0, 0xaa64u16);
    Le::put_at(&mut bytes, 2, 1u16);
    Le::put_at(&mut bytes, 8, 74u32);
    Le::put_at(&mut bytes, 12, 1u32);
    bytes[20..25].copy_from_slice(b".text");
    Le::put_at(&mut bytes, 36, 4u32);
    Le::put_at(&mut bytes, 40, 60u32);
    Le::put_at(&mut bytes, 44, 64u32);
    Le::put_at(&mut bytes, 52, 1u16);
    Le::put_at::<u32>(&mut bytes, 56, 0x60300020u32);
    Le::put_at::<u32>(&mut bytes, 60, 0x94000000u32);
    Le::put_at(&mut bytes, 72, 3u16);
    bytes[74..80].copy_from_slice(b"target");
    Le::put_at(&mut bytes, 86, -1i16);
    bytes[90] = IMAGE_SYM_CLASS_EXTERNAL;
    Le::put_at(&mut bytes, 92, 4u32);
    let objects = [CoffObject::parse("small-merged-image", &bytes).unwrap()];
    let text = OutputSectionId::from_usize_unchecked(0);
    let mut sections = SectionPlan {
        script_outputs: Vec::new(),
        contribution_order: Vec::new(),
        comdats: Vec::new(),
        out_index: FxHashMap::default(),
        traditional_import: None,
        warnings: Vec::new(),
        deferred_merges: vec![(b".idata", b".rdata")],
        guard_names: None,
        placements: vec![vec![Placement { out: text, ..Placement::default() }].into()],
        externals: Default::default(),
        outsecs: vec![OutSec {
            number: None,
            name: b".text".to_vec(),
            chars: 0x60000020,
            align: 4,
            size: 8,
            rva: 0,
            file_off: 0,
            has_raw: true,
            initialized_size: None,
        }],
    };
    assert!(sites(&objects, &sections, (0, false), 4096, None, (&ImportThunks::default(), 0)).unwrap().is_empty());
    // Incremental tail reserves grow output sections at their ends: only a
    // second code output puts one between a branch and its target.
    assert!(sites(&objects, &sections, (0, true), 4096, None, (&ImportThunks::default(), 0)).unwrap().is_empty());
    // Recheck when the executable count first exceeds u8. Wrapping
    // back to zero would incorrectly discard this short-image branch.
    for count in [2, 256, 257] {
        sections.outsecs.extend((sections.outsecs.len()..count).map(|i| OutSec {
            number: None,
            name: format!(".code{i}").into_bytes(),
            chars: 0x60000020,
            align: 4,
            size: 8,
            rva: 0,
            file_off: 0,
            has_raw: true,
            initialized_size: None,
        }));
        assert_eq!(sites(&objects, &sections, (0, true), 4096, None, (&ImportThunks::default(), 0)).unwrap().len(), 1);
        assert!(sites(&objects, &sections, (0, false), 4096, None, (&ImportThunks::default(), 0)).unwrap().is_empty());
    }
    sections.outsecs.truncate(1);
    let unresolved = |name: &[u8]| name == b"target";
    assert_eq!(
        sites(&objects, &sections, (0, false), 4096, Some(&unresolved), (&ImportThunks::default(), 0)).unwrap().len(),
        1
    );
    sections.outsecs[0].size = 0x9000000;
    assert_eq!(sites(&objects, &sections, (0, false), 4096, None, (&ImportThunks::default(), 0)).unwrap().len(), 1);
    // A genuinely local absolute target still requires its island even
    // for a small image: it is not bounded by the image's own span.
    bytes[90] = 3;
    let local = [CoffObject::parse("local-absolute", &bytes).unwrap()];
    sections.outsecs[0].size = 8;
    assert_eq!(sites(&local, &sections, (0, false), 4096, None, (&ImportThunks::default(), 0)).unwrap().len(), 1);
}

#[test]
fn islands_stay_in_each_callers_output_section() {
    let mut bytes = vec![0u8; 116];
    Le::put_at::<u16>(&mut bytes, 0, 0xaa64u16);
    Le::put_at(&mut bytes, 2, 2u16);
    for i in 0..2 {
        let at = 20 + i * 40;
        bytes[at..at + 5].copy_from_slice(if i == 0 { b".text" } else { b".far\0" });
        Le::put_at(&mut bytes, at + 16, 8u32);
        Le::put_at::<u32>(&mut bytes, at + 20, 100u32 + i as u32 * 8);
        Le::put_at::<u32>(&mut bytes, at + 36, 0x60300020u32);
    }
    let objects = [CoffObject::parse("two-outputs", &bytes).unwrap()];
    let ids = [OutputSectionId::from_usize_unchecked(0), OutputSectionId::from_usize_unchecked(1)];
    let mut sections = SectionPlan {
        script_outputs: Vec::new(),
        contribution_order: Vec::new(),
        comdats: Vec::new(),
        out_index: FxHashMap::default(),
        traditional_import: None,
        warnings: Vec::new(),
        deferred_merges: Vec::new(),
        guard_names: None,
        placements: vec![ids.iter().map(|&out| Placement { out, ..Placement::default() }).collect()],
        externals: Default::default(),
        outsecs: [b".text".as_slice(), b".far"]
            .iter()
            .enumerate()
            .map(|(i, name)| OutSec {
                number: None,
                name: name.to_vec(),
                chars: 0x60000020,
                align: 4,
                size: 8,
                rva: 0x1000 + i as u64 * 0x9000000,
                file_off: 0,
                has_raw: true,
                initialized_size: None,
            })
            .collect(),
    };
    let sites = (0..2)
        .map(|section| Site {
            object: 0,
            section,
            relocation: 0,
            offset: 0,
            bits: 28,
            #[cfg(target_pointer_width = "64")]
            addend: BranchAddend::default(),
            target: Target::Absolute(0, BranchAddend::default()),
        })
        .collect();
    let mut tail = 8;
    let thunks =
        place(&objects, &mut sections, ids[0], sites, &mut tail, &ImportThunks::default(), &mut Islands::default())
            .unwrap();
    for (i, &id) in ids.iter().enumerate() {
        let thunk = thunks[&RelocationSite::from_indices_unchecked(0, i, 0)];
        assert_eq!(thunk.out, id);
        assert_eq!(thunk.off, 8);
        assert_eq!(sections.outsecs[i].size, 20);
    }
    assert_eq!(tail, 20);
}

#[test]
fn islands_move_what_lies_at_or_past_them() {
    let id = OutputSectionId::from_usize_unchecked;
    let islands = Islands {
        moves: vec![(id(1), vec![(16, 12), (40, 24), (40, 36), (72, 48)]), (id(0), vec![])],
        ..Islands::default()
    };
    for (offset, shift) in [(0, 0), (15, 0), (16, 12), (39, 12), (40, 36), (71, 36), (72, 48), (100, 48)] {
        assert_eq!(islands.moved(id(1), offset), shift, "offset {offset}");
        assert_eq!(islands.moved(id(0), offset), 0);
    }
}

#[test]
fn literal_loads_never_take_a_branch_thunk() {
    use bald_coff_types::{IMAGE_REL_ARM64_BRANCH14, IMAGE_REL_ARM64_BRANCH19, IMAGE_REL_ARM64_BRANCH26};
    // b.eq, cbz x0, cbnz w1: branches a thunk may stand in for.
    for branch in [0x5400_0000, 0xb400_0000, 0x3500_0001] {
        assert!(thunkable(IMAGE_REL_ARM64_BRANCH19, branch));
    }
    // ldr w1 / ldr x0 / ldr q0 / ldrsw x2 / prfm (literal) read their target.
    for load in [0x1800_0001, 0x5800_0000, 0x9c00_0000, 0x9800_0002, 0xd800_0000] {
        assert!(!thunkable(IMAGE_REL_ARM64_BRANCH19, load));
    }
    assert!(thunkable(IMAGE_REL_ARM64_BRANCH26, 0x9400_0000));
    assert!(thunkable(IMAGE_REL_ARM64_BRANCH14, 0x3600_0000));
}
