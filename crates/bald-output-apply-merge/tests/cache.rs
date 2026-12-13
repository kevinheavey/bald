use bald_binary_read::endian::{ByteOrder, Le};
use bald_elf_abi::Sym;
use bald_input_parse::parse_object;
use bald_input_storage::LinkStorage;
use bald_input_types::{FileId, InputSectionId, SectionId};
use bald_layout_merge_types::{FragMap, MergeFrag, OutputSection, OutputSectionId};
use bald_layout_placement::{MERGE_SEC, Placement};
use bald_output_apply_merge::{LazyMerge, MergeLayout, MergeSlot};
use bald_output_apply_types::{Job, OutputRange};

fn exercise<const PREPARED: bool>(base: u64, shift: u32) {
    let storage = LinkStorage::new();
    // A minimal ELF container; only the test's symbol table is used below.
    let mut bytes = vec![0; 128];
    bytes[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    for (at, value) in [(16, 1u16), (18, 62), (52, 64), (58, 64), (60, 1)] {
        Le::put_at::<u16>(&mut bytes, at, value);
    }
    Le::put_at(&mut bytes, 20, 1u32);
    Le::put_at(&mut bytes, 40, 64u64);
    let symbols = [(1, 0), (1, 8), (2, 0)].map(|(section, value)| Sym {
        st_name: 0,
        st_info: 3,
        st_other: 0,
        st_shndx: section,
        st_value: value,
        st_size: 0,
    });
    let obj = bald_test_support_par::par(|par| parse_object(par, &storage, "cache.o", &bytes)).unwrap();
    obj.symbols = &symbols;
    let fragments = [(0, 10), (8, 30), (0, 80), (8, 90)].map(|(input, output)| MergeFrag {
        in_off: input,
        out_off: output + shift,
        len: 8,
        owned: true,
        shard: 0,
    });
    let maps = [
        FragMap::new(&storage, OutputSectionId::from_u32(0), &fragments[..2], false),
        FragMap::new(&storage, OutputSectionId::from_u32(0), &fragments[2..], true),
    ];
    let mut placements = [
        Placement { out_sec: MERGE_SEC, offset: 0 },
        Placement { out_sec: MERGE_SEC, offset: 0 },
        Placement { out_sec: MERGE_SEC, offset: 1 },
    ];
    let placements = [&mut placements[..]];
    let sections = [OutputSection {
        entsize: 1,
        inputs: bald_output_section_bits::HostedInputs::MERGED,
        ..bald_test_support_output_section::section(b".debug_str", 0, 1, 128, 1, base)
    }];
    let layout = MergeLayout {
        tombstone: None,
        resolution: None,
        files: &[],
        placements: &placements,
        merge: &maps,
        outsecs: &sections,
    };
    let job = Job {
        section: InputSectionId::new(FileId::from_u32(0), SectionId::from_u32(0)),
        // SAFETY: an empty range is within this test's empty output image.
        output: unsafe { OutputRange::new_unchecked(0, 0) },
        addr: 0,
    };
    let other_maps = [
        FragMap::new(&storage, OutputSectionId::from_u32(0), &fragments[2..], true),
        FragMap::new(&storage, OutputSectionId::from_u32(0), &fragments[..2], false),
    ];
    let other = MergeLayout { merge: &other_maps, ..layout };
    let mut slot = MergeSlot::<PREPARED>::empty();
    let mut state = slot.bind(&job, obj, &layout);
    for _ in 0..2 {
        for (symbol, addend, expected) in
            [(0, 0, 10), (0, 9, 31), (1, 1, 31), (1, -1, 17), (2, 1, 81), (2, 9, 91), (0, 1, 11), (0, 16, 38)]
        {
            // SAFETY: every test symbol has a valid merge-section placement.
            assert_eq!(unsafe { state.resolve(symbol, addend) }.unwrap(), base + u64::from(shift) + expected);
        }
        // Errors must not publish a memo value, including the zero-key sentinel.
        for addend in [-1, 17, i64::MAX] {
            // SAFETY: symbol zero has a valid merge-section placement.
            assert!(unsafe { state.resolve(0, addend) }.is_err());
        }
    }
    // Prime the last-symbol cache, then reuse the slot with the maps
    // exchanged. Both layouts and both maps are alive throughout.
    for (context, expected) in [(&layout, 10), (&other, 80), (&layout, 10)] {
        let mut state = slot.bind(&job, obj, context);
        let lazy = LazyMerge::new(&job, obj, context);
        assert!(!state.cached_symbol(0));
        for _ in 0..2 {
            let value = base + u64::from(shift) + expected;
            // SAFETY: symbol zero has a valid placement in both layouts.
            assert_eq!(unsafe { state.resolve(0, 0) }.unwrap(), value);
            assert_eq!(unsafe { lazy.resolve(0, 0) }.unwrap(), value);
            assert_eq!(state.cached_symbol(0), PREPARED);
        }
    }
}

#[test]
fn ordinary_cache_preserves_symbol_and_section_identity() {
    for generation in 0..16 {
        exercise::<false>(0x1000 + generation * 4096, generation as u32 * 13);
    }
}

#[test]
fn prepared_cache_preserves_symbol_and_section_identity() {
    for generation in 0..16 {
        exercise::<true>(0x1000 + generation * 4096, generation as u32 * 13);
    }
}
