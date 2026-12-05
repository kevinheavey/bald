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
            assert!((id as usize) < table.id_bound());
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

#[test]
fn visitors_see_each_shard_in_input_order_with_first_occurrences() {
    let inputs = sample();
    let views: Vec<&[GsymMeta]> = inputs.iter().map(Vec::as_slice).collect();
    let (table, states) = NameTable::build_with(
        &views,
        |_, _, meta| (meta.len % 7) as u8,
        |shard| (shard, Vec::new(), 0u32),
        |(_, seen, firsts), row| {
            if row.new {
                assert_eq!(row.local, *firsts);
                *firsts += 1;
            }
            seen.push(*row);
        },
    );
    let mut visited = 0;
    for (shard, seen, firsts) in &states {
        assert!(seen.windows(2).all(|pair| (pair[0].input, pair[0].row) < (pair[1].input, pair[1].row)));
        for row in seen {
            let meta = &inputs[row.input][row.row];
            assert_eq!(shard_of(meta.h), *shard);
            assert_eq!(row.tag, (meta.len % 7) as u8);
            assert_eq!((row.confirm, row.len), (meta.c, meta.len));
            assert_eq!(table.id(*shard, row.local), table.rows(row.input)[row.row]);
            assert!(row.local < *firsts);
        }
        visited += seen.len();
    }
    assert_eq!(visited, inputs.iter().map(Vec::len).sum::<usize>());
}
