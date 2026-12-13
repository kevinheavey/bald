use bald_codeview_incremental::{embedded_map, known};
use bald_codeview_types::{FIRST, Table};

fn pointers(to: &[u32]) -> Vec<u8> {
    let mut raw = 4u32.to_le_bytes().to_vec();
    for target in to {
        raw.extend_from_slice(&[10, 0, 2, 0x10]);
        raw.extend_from_slice(&target.to_le_bytes());
        raw.extend_from_slice(&0x1000cu32.to_le_bytes());
    }
    raw
}

#[test]
fn parallel_lookups_keep_each_modules_matches_in_order() {
    // Each graph has a different known leaf at record zero and an identical
    // pointer to that record whose output therefore differs.
    let seed = pointers(&[0x74, 0x75]);
    let objects = [pointers(&[0x74, FIRST]), pointers(&[0x75, FIRST])];
    let tables = || {
        let (mut types, mut ids) = (Table::default(), Table::default());
        embedded_map(&seed, &mut types, &mut ids).unwrap();
        (types, ids)
    };
    let (mut types, mut ids) = tables();
    let prepared = std::thread::scope(|scope| {
        let (tpi, ipi) = (&types, &ids);
        let jobs = objects
            .each_ref()
            .map(|raw| scope.spawn(move || known::prepare(known::parse(raw).unwrap(), tpi, ipi).unwrap()));
        jobs.map(|job| job.join().unwrap())
    });
    let (mut serial_types, mut serial_ids) = tables();
    for (i, graph) in prepared.into_iter().enumerate() {
        let expected = embedded_map(&objects[i], &mut serial_types, &mut serial_ids).unwrap();
        let actual = graph.merge(&mut types, &mut ids).unwrap();
        assert_eq!(actual.records, expected.records);
        assert_eq!(actual.records[0].value, FIRST + i as u32);
        assert_eq!(actual.records[1].value, FIRST + 2 + i as u32);
    }
    assert_eq!(types.records.bytes, serial_types.records.bytes);
    assert_eq!(ids.records.bytes, serial_ids.records.bytes);
}

#[test]
fn cycles_wait_for_ordered_merge_and_deduplicate_as_units() {
    let raw = pointers(&[FIRST + 1, FIRST]);
    let (mut types, mut ids) = (Table::default(), Table::default());
    let graphs = [(); 2].map(|()| known::prepare(known::parse(&raw).unwrap(), &types, &ids).unwrap());
    for graph in graphs {
        let map = graph.merge(&mut types, &mut ids).unwrap();
        assert_eq!(map.records[0].value, FIRST);
        assert_eq!(map.records[1].value, FIRST + 1);
        assert_eq!(types.records.len(), 2);
    }
    assert_eq!(&types.records.bytes[56..], &raw[4..]);
}
