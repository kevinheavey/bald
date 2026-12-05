use super::*;

fn meta(route: u64, confirm: u64, len: u32) -> GsymMeta {
    GsymMeta { len, flags: 0, h: route, c: confirm }
}

fn sample() -> Vec<Vec<GsymMeta>> {
    (0..40u64)
        .map(|input| {
            (0..(input * 7 % 23 + 1))
                .map(|row| {
                    let name = (input * 31 + row * 17) % 97;
                    meta(name.wrapping_mul(0x9e37_79b9_7f4a_7c15), name ^ 0xabcd, (name % 13) as u32)
                })
                .collect()
        })
        .collect()
}

#[test]
fn equal_names_share_ids_and_distinct_names_do_not() {
    let inputs = sample();
    let views: Vec<&[GsymMeta]> = inputs.iter().map(Vec::as_slice).collect();
    let table = NameTable::build(&views);
    let mut by_name = std::collections::HashMap::new();
    for (input, metadata) in inputs.iter().enumerate() {
        for (row, meta) in metadata.iter().enumerate() {
            let id = table.rows(input)[row];
            assert!((id as usize) < table.len());
            assert_eq!(*by_name.entry((meta.c, meta.len)).or_insert(id), id);
            assert_eq!(table.find(meta.h, meta.c, meta.len), Some(id));
            assert_eq!(table.shard_of_id(id), shard_of(meta.h));
        }
    }
    let distinct: std::collections::HashSet<u32> = by_name.values().copied().collect();
    assert_eq!(distinct.len(), by_name.len());
    assert_eq!(table.len(), by_name.len());
    assert_eq!(table.find(1, 2, 3), None);
}

#[test]
fn ids_do_not_depend_on_the_thread_count() {
    let inputs = sample();
    let views: Vec<&[GsymMeta]> = inputs.iter().map(Vec::as_slice).collect();
    let build = |threads| {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
        pool.install(|| {
            let table = NameTable::build(&views);
            (0..views.len()).flat_map(|input| table.rows(input).to_vec()).collect::<Vec<_>>()
        })
    };
    assert_eq!(build(1), build(4));
}
