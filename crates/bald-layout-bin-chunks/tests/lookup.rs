use bald_arithmetic::Pow2Alignment;
use bald_elf_types::{SHT_FINI_ARRAY, SHT_INIT_ARRAY, SHT_NOTE, SHT_PROGBITS};
use bald_layout_bin_chunks::lookup::ChunkLookup;
use bald_layout_bin_chunks::{Chunk, Chunks};
use bald_layout_bin_names::FoldedSection;
use bald_layout_bin_script::ContribRank;
use bald_script_sections::InputSpecId;

fn input(name: &[u8], sh_type: u32) -> FoldedSection<'_> {
    FoldedSection::classify(name, || name, sh_type, false)
}

fn first(name: &[u8], rank: ContribRank, sh_type: u32, flags: u64, size: u64) -> Chunk<'_> {
    Chunk::first(input(name, sh_type), rank, flags, 0, size, Pow2Alignment::ONE)
}

#[test]
fn hashed_chunks_preserve_name_equality_and_note_payload_class() {
    let mut chunks = Chunks::new();
    let mut lookup = ChunkLookup::default();
    for index in 0..40 {
        let name: &'static [u8] = Box::leak(format!(".custom.{index}").into_bytes().into_boxed_slice());
        for sh_type in [SHT_NOTE, SHT_PROGBITS] {
            assert_eq!(lookup.find(&chunks, input(name, sh_type), ContribRank::ORPHAN, 0), None);
            let inserted = chunks.push(first(name, ContribRank::ORPHAN, sh_type, 0, 0));
            lookup.inserted(&chunks, inserted, (index + 1) * 2, 4096);
            assert_eq!(lookup.find(&chunks, input(name, sh_type), ContribRank::ORPHAN, 0), Some(inserted));
        }
    }
    let distinct: &'static [u8] = Box::leak(b".custom.7".to_vec().into_boxed_slice());
    assert_eq!(lookup.find(&chunks, input(distinct, SHT_NOTE), ContribRank::ORPHAN, 0), Some(14));
    assert_eq!(lookup.find(&chunks, input(distinct, SHT_PROGBITS), ContribRank::ORPHAN, 0), Some(15));
}

#[test]
fn hashed_chunks_keep_script_ranks_distinct_from_note_classes() {
    let mut chunks = Chunks::new();
    let mut lookup = ChunkLookup::default();
    for spec in 0..40 {
        let rank = ContribRank::named(InputSpecId::from_u32(spec)).unwrap();
        for sh_type in [SHT_NOTE, SHT_PROGBITS] {
            assert_eq!(lookup.find(&chunks, input(b"same", sh_type), rank, 0), None);
            let index = chunks.push(first(b"same", rank, sh_type, 0, 0));
            lookup.inserted(&chunks, index, (spec as usize + 1) * 2, 4096);
            assert_eq!(lookup.find(&chunks, input(b"same", sh_type), rank, 0), Some(index));
        }
    }
    let rank = ContribRank::named(InputSpecId::from_u32(7)).unwrap();
    assert_eq!(lookup.find(&chunks, input(b"same", SHT_NOTE), rank, 0), Some(14));
    assert_eq!(lookup.find(&chunks, input(b"same", SHT_PROGBITS), rank, 0), Some(15));
    assert_eq!(lookup.find(&chunks, input(b"same", SHT_NOTE), ContribRank::ORPHAN, 0), None);
}

#[test]
fn capacity_hints_preserve_chunks_after_growth_and_sparse_observations() {
    let names: Vec<Vec<u8>> = (0..160).map(|i| format!(".wide.{i}").into_bytes()).collect();
    for (stride, hint) in [(1, 8), (1, 64), (4, 64)] {
        let mut chunks = Chunks::new();
        let mut lookup = ChunkLookup::default();
        for (index, name) in names.iter().enumerate() {
            let kind = if index % 2 == 0 { SHT_NOTE } else { SHT_PROGBITS };
            let id = chunks.push(first(name, ContribRank::ORPHAN, kind, 0, 0));
            lookup.inserted(&chunks, id, (index + 1) * stride, hint);
        }
        assert_eq!(chunks.as_slice().len(), names.len());
        for (index, name) in names.iter().enumerate() {
            let kind = if index % 2 == 0 { SHT_NOTE } else { SHT_PROGBITS };
            assert_eq!(lookup.find(&chunks, input(name, kind), ContribRank::ORPHAN, 0), Some(index));
        }
    }
}

#[test]
fn compatibility_classes_survive_hash_promotion_and_lld_keeps_merging() {
    use bald_elf_types::{SHF_ALLOC, SHF_EXCLUDE, SHT_NOBITS};
    let classes = [
        (SHF_ALLOC, SHT_NOBITS),
        (SHF_ALLOC, SHT_PROGBITS),
        (0, SHT_PROGBITS),
        (SHF_ALLOC | SHF_EXCLUDE, SHT_PROGBITS),
    ];
    for lld in [false, true] {
        let mut chunks = Chunks::new();
        let mut lookup = ChunkLookup::new(lld, false);
        for n in 0..40 {
            let name: &'static [u8] = Box::leak(format!(".classes.{n}").into_bytes().into_boxed_slice());
            for (flags, sh_type) in classes {
                if let Some(index) = lookup.find(&chunks, input(name, sh_type), ContribRank::ORPHAN, flags) {
                    assert!(lld);
                    assert_eq!(index, n);
                    continue;
                }
                let index = chunks.push(first(name, ContribRank::ORPHAN, sh_type, flags, 1));
                lookup.inserted(&chunks, index, n + 1, 4096);
            }
        }
        assert_eq!(chunks.as_slice().len(), if lld { 40 } else { 160 });
        for (n, chunk) in chunks.as_slice().iter().enumerate() {
            assert_eq!(
                lookup.find(&chunks, input(chunk.name(), chunk.sh_type()), chunk.rank, chunk.first_flags),
                Some(n)
            );
        }
    }
}

#[test]
fn mixed_legacy_and_native_lists_keep_the_array_type_in_both_orders() {
    let lookup = ChunkLookup::new(true, false);
    let align = Pow2Alignment::new(16).unwrap();
    for (name, legacy, ty) in
        [(b".init_array", b".ctors.500", SHT_INIT_ARRAY), (b".fini_array", b".dtors.500", SHT_FINI_ARRAY)]
    {
        let old = FoldedSection::classify(name, || legacy, SHT_PROGBITS, true);
        let native = FoldedSection::classify(name, || name, ty, true);
        for (head, tail) in [(old, native), (native, old)] {
            let mut c = Chunk::first(head, ContribRank::ORPHAN, 3, 3, 8, align);
            assert_eq!((c.name(), c.sh_type()), (name.as_slice(), ty));
            assert_eq!((c.first_flags, c.wx, c.size, c.align.get()), (3, 3, 8, 16));
            let mut chunks = Chunks::new();
            chunks.push(c);
            assert_eq!(lookup.find(&chunks, tail, ContribRank::ORPHAN, 3), Some(0));
            lookup.merge_type(&mut c, tail);
            assert_eq!((c.name(), c.sh_type()), (name.as_slice(), ty));
        }
    }
}

#[test]
fn chunks_keep_their_order_and_mutations_across_spills() {
    let mut chunks = Chunks::new();
    assert!(chunks.as_slice().is_empty());
    for i in 0..33 {
        let index = chunks.push(first(b".text", ContribRank::ORPHAN, SHT_PROGBITS, 0, i as u64));
        assert_eq!(index, i);
        chunks.as_mut_slice()[index].size += 1;
        assert_eq!(chunks.as_slice().len(), i + 1);
        for (j, chunk) in chunks.as_slice().iter().enumerate() {
            assert_eq!(chunk.size, j as u64 + 1);
        }
    }
}

#[test]
fn only_legacy_lists_in_the_matching_array_change_type() {
    for (name, legacy, array) in
        [(b".init_array", b".ctors", SHT_INIT_ARRAY), (b".fini_array", b".dtors", SHT_FINI_ARRAY)]
    {
        for source in [b".ctors".as_slice(), b".dtors", b".ctorsX", b".dtorsX"] {
            let folded = FoldedSection::classify(name, || source, SHT_PROGBITS, true);
            let expected = if source == legacy { array } else { SHT_PROGBITS };
            assert_eq!(folded.parts(), (name.as_slice(), expected));
        }
        for (key, kind, fold) in [
            (name.as_slice(), SHT_PROGBITS, false),
            (name, SHT_NOTE, true),
            (b".text", SHT_PROGBITS, true),
            (b".init_arraz", SHT_PROGBITS, true),
        ] {
            let unchanged = FoldedSection::classify(key, || panic!("unexpected input lookup"), kind, fold);
            assert_eq!(unchanged.parts(), (key, kind));
        }
    }
}

#[test]
fn mixed_types_follow_the_linkers_merge_rules() {
    use bald_elf_types::SHT_NOBITS;
    let kinds = [SHT_NOBITS, SHT_PROGBITS, SHT_NOTE, SHT_INIT_ARRAY, SHT_FINI_ARRAY];
    for head in kinds {
        for tail in kinds {
            let gnu = if head == SHT_NOBITS { tail } else { head };
            let lld = if head == tail { head } else { SHT_PROGBITS };
            for (mode, expected) in [(false, gnu), (true, lld)] {
                let mut chunk = first(b".data", ContribRank::ORPHAN, head, 0, 12);
                ChunkLookup::new(mode, false).merge_type(&mut chunk, input(b".data", tail));
                assert_eq!(chunk.sh_type(), expected);
            }
        }
    }
}
