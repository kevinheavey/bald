use bald_codeview_types::Space;
use bald_pdb_model::TypeSource;
use bald_pdb_type_parallel::merge_with_servers;

#[test]
fn a_missing_server_keeps_each_request_in_module_order() {
    let name = b"missing-pilot-type-server.pdb\0";
    let mut server = 4u32.to_le_bytes().to_vec();
    server.extend_from_slice(&((22 + name.len()) as u16).to_le_bytes());
    server.extend_from_slice(&0x1515u16.to_le_bytes());
    server.extend_from_slice(&[0; 20]);
    server.extend_from_slice(name);
    let modules = [
        TypeSource { name: "empty", types: &[] },
        TypeSource { name: "first", types: &server },
        TypeSource { name: "embedded", types: &[4, 0, 0, 0, 8, 0, 1, 16, 0x74, 0, 0, 0, 1, 0] },
        TypeSource { name: "second", types: &server },
    ];
    let merged =
        bald_test_support_par::par(|par| merge_with_servers(par, &modules, None, &[], &mut |_| {})).unwrap().unwrap();
    assert_eq!(merged.unusable.iter().map(|(i, _)| *i).collect::<Vec<_>>(), [1, 3]);
    assert_eq!(merged.maps.iter().map(|m| m.records.len()).collect::<Vec<_>>(), [0, 0, 1, 0]);
}

#[test]
fn parallel_chunks_keep_type_and_id_offsets_across_duplicates() {
    let pointer = [10, 0, 2, 16, 0x74, 0, 0, 0, 12, 0, 1, 0];
    let id = [10, 0, 5, 22, 0, 0, 0, 0, b'a', b'b', b'c', 0];
    let mut bytes = 4u32.to_le_bytes().to_vec();
    // The first chunk contributes only one type, the last only one ID.
    bytes.extend_from_slice(&pointer.repeat(16 * 1024));
    bytes.extend_from_slice(&id);
    // A chunk with no canonical records still occupies its input ranks.
    // The next source adds a distinct, unaligned record after those ranks.
    let tail = [4, 0, 0, 0, 8, 0, 1, 16, 0x74, 0, 0, 0, 1, 0];
    let sources = [
        TypeSource { name: "chunks.obj", types: &bytes },
        TypeSource { name: "duplicate.obj", types: &bytes },
        TypeSource { name: "tail.obj", types: &tail },
    ];
    let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
    let merged = bald_test_support_par::install(&pool, |par| merge_with_servers(par, &sources, None, &[], &mut |_| {}))
        .unwrap()
        .unwrap();
    assert_eq!(merged.types.offsets, [56, 68]);
    assert_eq!(merged.types.get(1).unwrap(), [10, 0, 1, 16, 0x74, 0, 0, 0, 1, 0, 0xf2, 0xf1]);
    assert_eq!(merged.maps[2].records[0].value, bald_codeview_types::FIRST + 1);
    assert_eq!(merged.ids.offsets, [56]);
    assert_eq!(merged.types.get(0).unwrap(), pointer);
    assert_eq!(merged.ids.get(0).unwrap(), id);
    assert_eq!(merged.maps[0].records, merged.maps[1].records);
    assert_eq!(merged.maps[0].records.last().unwrap().space, Space::Id);
}

#[test]
fn first_parse_error_wins_even_after_a_fallback() {
    let mut broken = 4u32.to_le_bytes().to_vec();
    // Make the first failing source more expensive than the last.
    broken.extend_from_slice(&[10, 0, 2, 16, 0x74, 0, 0, 0, 12, 0, 1, 0].repeat(1024));
    broken.push(1);
    let sources = [
        TypeSource { name: "end-precomp.obj", types: &[4, 0, 0, 0, 2, 0, 0x14, 0] },
        TypeSource { name: "first.obj", types: &broken },
        TypeSource { name: "last.obj", types: &[4, 0, 0, 0, 1] },
    ];
    let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
    let result = bald_test_support_par::install(&pool, |par| merge_with_servers(par, &sources, None, &[], &mut |_| {}));
    let Err(error) = result else { panic!("expected a parse error") };
    assert_eq!(error.to_string(), "first.obj: merging CodeView types");
}
