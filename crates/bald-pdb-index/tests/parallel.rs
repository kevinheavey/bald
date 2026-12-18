use bald_codeview_types::{records, u32_at};
use bald_pdb_index::index::{build, first_occurrences};
use bald_pdb_model::PublicSymbol;

#[test]
fn public_batches_and_empty_modules_share_the_record_stream() {
    let names: Vec<_> = (0..2049).map(|i| format!("public_{i}")).collect();
    let publics: Vec<_> = names
        .iter()
        .enumerate()
        .map(|(i, name)| PublicSymbol { name: name.as_bytes(), section: 1, offset: i as u32, function: false })
        .collect();
    let udt = vec![10, 0, 8, 0x11, 0, 0, 0, 0, b'A', b'B', b'C', 0];
    let other = vec![10, 0, 8, 0x11, 0, 0, 0, 0, b'X', b'Y', b'Z', 0];
    let globals = [vec![], udt.clone(), udt.clone(), vec![], other.clone(), vec![]];
    let streams = vec![4u32.to_le_bytes().to_vec(); globals.len()];
    let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
    for len in [0, 127, 128, 129, publics.len()] {
        let publics = &publics[..len];
        let result = bald_test_support_par::install(&pool, |par| {
            build(par, &[], publics, &streams, &[4; 6], &globals, &mut |_| {})
        })
        .unwrap();
        let rows = records(result.records.bytes()).unwrap();
        assert_eq!(rows.len(), publics.len() + 2);
        for (i, name) in names[..len].iter().enumerate() {
            assert_eq!(u32_at(rows[i], 8).unwrap(), i as u32);
            assert_eq!(&rows[i][14..14 + name.len()], name.as_bytes());
        }
        let end = rows[..publics.len()].iter().map(|row| row.len() as u32).sum::<u32>();
        assert_eq!(result.module_refs, [vec![], vec![end], vec![end], vec![], vec![end + udt.len() as u32], vec![]]);
        assert_eq!(rows[publics.len()..], [udt.as_slice(), other.as_slice()]);
    }
}

#[test]
fn global_record_hash_collisions_keep_distinct_records() {
    // Some twenty records share each hash; only bytes tell them apart.
    // Enough to span several parallel chunks, each record repeated after
    // them all.
    let records: Vec<_> = (0..20_000u32).map(u32::to_le_bytes).collect();
    let candidates: Vec<(u64, &[u8])> = (records.iter().chain(records.iter().rev()))
        .map(|record| (u64::from(u32::from_le_bytes(*record) % 1000), record.as_slice()))
        .collect();
    let first = bald_test_support_par::par(|par| first_occurrences(par, &candidates));
    for (at, &owner) in first.iter().enumerate() {
        let expected = if at < records.len() { at } else { 2 * records.len() - 1 - at };
        assert_eq!(owner as usize, expected);
    }
}
