use super::{Group, Grouped, Inputs, LinkStorage, Rec, SHARDS, dedup};

// One-byte fragments, one distinct byte in each active shard. Feed the
// publisher the same group shape as the proof, with the real worker pool,
// hash tables, result writer and final arena-backed fragment tables.
fn publish(_par: &bald_par::Par, data: &[&[u8]]) -> Grouped {
    let groups: Vec<Group> = data
        .iter()
        .enumerate()
        .map(|(input, bytes)| {
            let records: Vec<Rec> = bytes
                .iter()
                .enumerate()
                .map(|(index, &byte)| Rec {
                    h: u64::from(byte) << 32,
                    h2: u64::from(byte),
                    len: 1,
                    in_off: index as u32,
                    input: input as u32,
                    fragment: index as u32,
                })
                .collect();
            let group = Group::sorted(&records, vec![bytes.len() as u32], Vec::new());
            for (shard, rec) in (0..SHARDS).flat_map(|shard| group.shard(shard).iter().map(move |rec| (shard, rec))) {
                assert_eq!(rec.h >> 32, shard as u64);
            }
            group
        })
        .collect();
    Grouped::new(groups, data.len())
}

#[test]
fn empty_group_preserves_result_ownership_across_workers() {
    for workers in [1, 4] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            for last in [0, 1] {
                let data: [&[u8]; 3] = [&[1, 0], &[], &[last]];
                let grouped = publish(par, &data);
                assert_eq!(grouped.frag_start, [0, 2, 2, 3]);
                let inputs = Inputs { name: &[0; 3], align: &[1; 3], data: &data };
                let storage = LinkStorage::new();
                for keep in [false, true] {
                    let (rows, shards) = dedup(par, &storage, &grouped, inputs, &[2], keep);
                    for (shard, output) in shards.iter().enumerate() {
                        let size = usize::from(shard < 2);
                        assert_eq!(output.sizes, [size as u64]);
                        assert_eq!(output.writes.as_ref().map(|w| w[0].len()), keep.then_some(size));
                    }
                    for (i, bytes) in data.iter().enumerate() {
                        assert_eq!(rows[i].len(), bytes.len());
                        for (j, &byte) in bytes.iter().enumerate() {
                            let row = rows[i][j];
                            assert_eq!((row.in_off, row.len, row.shard), (j as u32, 1, byte));
                            assert_eq!((row.out_off, row.owned), (0, i == 0));
                        }
                    }
                }
            }
        });
    }
}

#[test]
fn tables_keep_input_offsets_and_first_occurrences() {
    // Long inputs whose one-byte fragments repeat across inputs: every row's
    // offset is its position, and only a byte's first occurrence owns it.
    let sizes = [3, 40_005, 0, 16_384, 16_385, 7];
    let bytes: Vec<Vec<u8>> =
        sizes.iter().enumerate().map(|(i, &n)| (0..n).map(|j| ((i * 7 + j) % SHARDS) as u8).collect()).collect();
    let data: Vec<&[u8]> = bytes.iter().map(Vec::as_slice).collect();
    for workers in [1, 4] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            let grouped = publish(par, &data);
            let inputs = Inputs { name: &[0; 6], align: &[1; 6], data: &data };
            let storage = LinkStorage::new();
            let (rows, _) = dedup(par, &storage, &grouped, inputs, &[SHARDS], false);
            let mut seen = [false; SHARDS];
            for (i, input) in data.iter().enumerate() {
                assert_eq!(rows[i].len(), input.len());
                for (j, &byte) in input.iter().enumerate() {
                    let row = rows[i][j];
                    assert_eq!((row.in_off, row.len, row.shard, row.out_off), (j as u32, 1, byte, 0));
                    assert_eq!(row.owned, !std::mem::replace(&mut seen[usize::from(byte)], true));
                }
            }
        });
    }
}

#[test]
fn sorted_groups_keep_input_order_within_each_shard() {
    // Shards from the hash's bits 32 and up, out of order across inputs.
    let shards = [3u64, 0, 3, 31, 0, 3, 7, 31];
    let records: Vec<Rec> = shards
        .iter()
        .enumerate()
        .map(|(index, &shard)| Rec {
            h: shard << 32 | index as u64,
            h2: index as u64,
            len: index as u32 + 1,
            in_off: index as u32,
            input: (index / 3) as u32,
            fragment: (index % 3) as u32,
        })
        .collect();
    // A reused vector may be longer or shorter than the group.
    for reused in [0, 1, 5, 20] {
        let group = Group::sorted(&records, vec![3, 3, 2], vec![records[0]; reused]);
        assert_eq!(group.records.len(), records.len());
        assert_eq!(group.counts, [3, 3, 2]);
        for shard in 0..SHARDS {
            let run: Vec<u64> = group.shard(shard).iter().map(|rec| rec.h2).collect();
            let expected: Vec<u64> = (0..shards.len() as u64).filter(|&i| shards[i as usize] == shard as u64).collect();
            assert_eq!(run, expected, "shard {shard}");
        }
    }
}

// Workers write one table at the same time. `ShardPlaced` in
// `verification/aeneas/MergeTableCases.lean` runs the Lean translation of
// `Shard::place` on the table that this test expects.
#[test]
fn shards_share_a_table() {
    const SECOND: u64 = 1 << 32;
    let record = |h, h2, len, in_off, input, fragment| Rec { h, h2, len, in_off, input, fragment };
    let records = [
        record(5, 1, 3, 0, 0, 0),
        record(SECOND | 5, 2, 3, 3, 0, 1),
        record(7, 3, 3, 6, 0, 2),
        record(SECOND | 5, 2, 3, 0, 1, 0),
        record(SECOND | 7, 4, 2, 3, 1, 1),
        record(5, 1, 3, 5, 1, 2),
    ];
    let grouped = Grouped::new(vec![Group::sorted(&records, vec![3, 3], Vec::new())], 2);
    let inputs = Inputs { name: &[0, 0], align: &[1, 4], data: &[b"ab\0cd\0ef\0", b"cd\0x\0ab\0"] };
    let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
    bald_test_support_par::install(&pool, |par| {
        let storage = LinkStorage::new();
        let (tables, shards) = dedup(par, &storage, &grouped, inputs, &[4], false);
        let rows: Vec<_> = tables
            .iter()
            .flat_map(|table| table.iter())
            .map(|row| (row.in_off, row.out_off, row.len, row.owned, row.shard))
            .collect();
        assert_eq!(
            rows,
            [
                (0, 0, 3, true, 0),
                (3, 0, 3, true, 1),
                (6, 3, 3, true, 0),
                (0, 0, 3, false, 1),
                (3, 4, 2, true, 1),
                (5, 0, 3, false, 0)
            ]
        );
        let sizes: Vec<_> = shards.iter().map(|shard| (shard.sizes[0], shard.aligns[0])).collect();
        assert_eq!(sizes[..2], [(6, 4), (6, 4)]);
        assert!(sizes[2..].iter().all(|&size| size == (0, 1)));
    });
}
