use bald_binary_read::endian::{ByteOrder, Le};
use bald_gc_pre::precompute;
use bald_input_cache_state::CacheRecorder;
use bald_input_storage::LinkStorage;

// A real ELF object with two CIEs, three FDEs and a separate LSDA relocation.
// Keeping the bytes here makes the graph test independent of a host assembler.
fn object() -> Vec<u8> {
    object_with(1, &[(8, 5, 1), (20, 1, 2), (24, 4, 2), (40, 6, 1), (52, 2, 2), (68, 3, 2)])
}

fn object_with(first_global: u32, relocations: &[(u64, u64, u64)]) -> Vec<u8> {
    let mut bytes = vec![0; 64];
    bytes[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    Le::put_at(&mut bytes, 16, 1u16);
    Le::put_at(&mut bytes, 18, 62u16);
    Le::put_at(&mut bytes, 20, 1u32);
    Le::put_at(&mut bytes, 52, 64u16);
    Le::put_at(&mut bytes, 58, 64u16);
    Le::put_at(&mut bytes, 60, 7u16);
    Le::put_at(&mut bytes, 62, 6u16);
    let mut frame = vec![0; 80];
    for (offset, length, cie) in [(0, 8u32, 0u32), (12, 16, 16), (32, 8, 0), (44, 12, 16), (60, 12, 64)] {
        Le::put_at::<u32>(&mut frame, offset, length);
        Le::put_at::<u32>(&mut frame, offset + 4, cie);
    }
    let mut relocs = Vec::new();
    for &(offset, symbol, kind) in relocations {
        relocs.extend_from_slice(&offset.to_le_bytes());
        relocs.extend_from_slice(&((symbol << 32) | kind).to_le_bytes());
        relocs.extend_from_slice(&0u64.to_le_bytes());
    }
    let strings = b"\0f1\0f2\0f3\0lsda\0personality_a\0personality_b\0";
    let mut symbols = vec![0; 24];
    for (name, section, value) in [(1u32, 1u16, 0u64), (4, 1, 4), (7, 1, 8), (10, 1, 12), (15, 0, 0), (29, 0, 0)] {
        symbols.extend_from_slice(&name.to_le_bytes());
        let binding = if symbols.len() / 24 < first_global as usize { 0 } else { 0x10 };
        symbols.extend_from_slice(&[binding, 0]);
        symbols.extend_from_slice(&section.to_le_bytes());
        symbols.extend_from_slice(&value.to_le_bytes());
        symbols.extend_from_slice(&0u64.to_le_bytes());
    }
    let names = b"\0.text\0.eh_frame\0.rela.eh_frame\0.symtab\0.strtab\0.shstrtab\0";
    let mut headers = vec![[0u8; 64]];
    for (name, kind, flags, data, link, info, entsize) in [
        (1u32, 1u32, 6u64, vec![0; 16], 0u32, 0u32, 0u64),
        (7, 1, 2, frame, 0, 0, 0),
        (17, 4, 0, relocs, 4, 2, 24),
        (32, 2, 0, symbols, 5, first_global, 24),
        (40, 3, 0, strings.to_vec(), 0, 0, 0),
        (48, 3, 0, names.to_vec(), 0, 0, 0),
    ] {
        bytes.resize(bytes.len().next_multiple_of(8), 0);
        let mut h = [0u8; 64];
        Le::put_at::<u32>(&mut h, 0, name);
        Le::put_at::<u32>(&mut h, 4, kind);
        Le::put_at::<u64>(&mut h, 8, flags);
        Le::put_at(&mut h, 24, bytes.len() as u64);
        Le::put_at(&mut h, 32, data.len() as u64);
        Le::put_at::<u32>(&mut h, 40, link);
        Le::put_at::<u32>(&mut h, 44, info);
        Le::put_at(&mut h, 48, 8u64);
        Le::put_at::<u64>(&mut h, 56, entsize);
        headers.push(h);
        bytes.extend(data);
    }
    bytes.resize(bytes.len().next_multiple_of(8), 0);
    let shoff = bytes.len() as u64;
    Le::put_at::<u64>(&mut bytes, 40, shoff);
    for h in headers {
        bytes.extend(h);
    }
    bytes
}

#[test]
fn each_fde_reaches_only_its_cie_personality_after_its_lsda() {
    let bytes = object();
    let storage = LinkStorage::new();
    let object =
        bald_test_support_par::par(|par| bald_input_parse::parse_object(par, &storage, "personalities.o", &bytes))
            .unwrap();
    let graph =
        bald_test_support_par::par(|par| precompute(par, &storage, CacheRecorder::disabled(), &[object])).unwrap();
    let fdes: Vec<_> = bald_gc_pre::FdeRecords::new(graph.fdes[0])
        .map(|(function, deps)| (function.index(), deps.iter().map(|symbol| symbol.index()).collect::<Vec<_>>()))
        .collect();
    assert_eq!(fdes, [(1, vec![4, 5]), (2, vec![6]), (3, vec![5])]);
    // A CIE reference is a dependency of its functions, never a blanket root.
    assert!(graph.pinned.is_empty());
    assert_ne!(graph.referenced[0][0] & (1 << 5), 0);
    assert_ne!(graph.referenced[0][0] & (1 << 6), 0);
}

#[test]
fn only_a_local_pc_without_dependencies_can_disappear_from_the_gc_graph() {
    // The first FDE carries a local LSDA. The second just names a local
    // function. The third names the first global, an undefined GNU root.
    let bytes = object_with(5, &[(20, 1, 2), (24, 4, 2), (52, 2, 2), (68, 5, 2)]);
    let storage = LinkStorage::new();
    bald_test_support_par::par(|par| {
        let object = bald_input_parse::parse_object(par, &storage, "pc-only.o", &bytes).unwrap();
        let graph = precompute(par, &storage, CacheRecorder::disabled(), &[object]).unwrap();
        assert_eq!(graph.fdes[0], [1, 1, 4, 5, 0]);
        assert_eq!(graph.referenced[0], [1 << 5]);
        assert!(graph.personalities.is_empty());
    });
}

#[test]
fn local_cie_personalities_are_conditional_dependencies_not_pinned_roots() {
    let mut bytes = object();
    let shoff = Le::get_at::<u64>(&bytes, 40) as usize;
    let symtab = shoff + 4 * 64;
    let symbols = Le::get_at::<u64>(&bytes, symtab + 24) as usize;
    Le::put_at(&mut bytes, symtab + 44, 7u32);
    for index in 1..7 {
        bytes[symbols + index * 24 + 4] = 0;
    }
    for index in [5, 6] {
        Le::put_at(&mut bytes, symbols + index * 24 + 6, 1u16);
    }
    let storage = LinkStorage::new();
    let object = bald_test_support_par::par(|par| {
        bald_input_parse::parse_object(par, &storage, "local-personalities.o", &bytes)
    })
    .unwrap();
    let graph =
        bald_test_support_par::par(|par| precompute(par, &storage, CacheRecorder::disabled(), &[object])).unwrap();
    let fdes: Vec<_> = bald_gc_pre::FdeRecords::new(graph.fdes[0])
        .map(|(function, deps)| (function.index(), deps.iter().map(|symbol| symbol.index()).collect::<Vec<_>>()))
        .collect();
    assert_eq!(fdes, [(1, vec![4, 5]), (2, vec![6]), (3, vec![5])]);
    assert!(graph.pinned.is_empty());
    assert_eq!(graph.personalities.iter().map(|(_, symbol)| symbol.index()).collect::<Vec<_>>(), [5, 6]);
}

#[test]
fn pipeline_keeps_selected_file_order_across_misses() {
    use bald_gc_pre::{GcPipeline, IndexedFiles, precompute_pipelined};
    let bytes = object();
    let mut changed = bytes.clone();
    let shoff = Le::get_at::<u64>(&changed, 40) as usize;
    let relocs = Le::get_at::<u64>(&changed, shoff + 3 * 64 + 24) as usize;
    Le::put_at(&mut changed, relocs + 12, 6u32);
    let storage = LinkStorage::new();
    bald_test_support_par::par(|par| {
        let a = bald_input_parse::parse_object(par, &storage, "a.o", &bytes).unwrap();
        let b = bald_input_parse::parse_object(par, &storage, "b.o", &changed).unwrap();
        let files = [&*a, &*b, &*a];
        let cache = CacheRecorder::disabled();
        let expected = precompute(par, &storage, cache, &files).unwrap();
        assert_ne!(expected.fdes[0], expected.fdes[1]);
        assert!(IndexedFiles::new(&files, &[1, 3]).is_err());
        assert!(IndexedFiles::new(&files, &[1, 3, 4, 5]).is_err());
        for cached in [0, 2, 5, 7] {
            let pipeline = GcPipeline::new(6);
            let indices = [1, 3, 5];
            for (i, &file) in files.iter().enumerate() {
                if cached & (1 << i) != 0 {
                    pipeline.fill(par, &storage, cache, indices[i], file);
                }
            }
            let indexed = IndexedFiles::new(&files, &indices).unwrap();
            let actual = precompute_pipelined(par, &storage, cache, indexed, pipeline).unwrap();
            assert_eq!(actual.fdes, expected.fdes);
            assert_eq!(actual.referenced, expected.referenced);
        }
        let indexed = IndexedFiles::new(&files, &[1, 3, 6]).unwrap();
        assert!(precompute_pipelined(par, &storage, cache, indexed, GcPipeline::new(6)).is_err());
    });
}

#[test]
fn borrowed_graph_keeps_the_unwind_terminator_and_all_dependencies() {
    let mut relocations = vec![(8, 5, 1), (20, 1, 2), (24, 4, 2), (40, 6, 1), (52, 2, 2), (68, 3, 2)];
    relocations.extend([(76, 4, 1); 10]);
    let bytes = object_with(1, &relocations);
    let storage = LinkStorage::new();
    bald_test_support_par::par(|par| {
        let object = bald_input_parse::parse_object(par, &storage, "terminator.o", &bytes).unwrap();
        let cache = CacheRecorder::disabled();
        let stored = precompute(par, &storage, cache, &[object]).unwrap();
        let direct = bald_gc_pre::precompute_for_mark(par, &storage, cache, &[object]).unwrap();
        assert!(!direct.per_file[0].fully_stored());
        assert!(!direct.per_file[0].borrows(2));
        assert!(stored.per_file[0].fully_stored());
        assert_eq!(direct.pinned, stored.pinned);
        assert_eq!(direct.pinned.len(), 1);
        assert_eq!(direct.fdes, stored.fdes);
        assert_eq!(direct.personalities, stored.personalities);
        assert_eq!(direct.collectable, stored.collectable);
        assert_eq!(direct.per_file[0].offsets(), stored.per_file[0].offsets());
        assert_eq!(direct.per_file[0].edges(), stored.per_file[0].edges());
        assert_eq!(direct.per_file[0].edges().len(), 10);
    });
}
