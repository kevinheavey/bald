use super::{Group, Grouped, Inputs, LinkStorage, Rec, SHARD_BITS, SHARDS, UninitVec, dedup, tables};
use rayon::prelude::*;

// One-byte fragments, one distinct byte in each active shard. Feed the
// publisher the same group shape as the proof, with the real worker pool,
// hash tables, result writer and final arena-backed fragment tables.
fn publish(par: &bald_par::Par, data: &[&[u8]]) -> Grouped {
    let merge_inputs = data;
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
            let group = Group::sorted(&records, vec![bytes.len() as u32]);
            for (&word, &byte) in group.meta.iter().zip(bytes.iter()) {
                assert_eq!(word, (1 << SHARD_BITS) | u32::from(byte));
            }
            for (shard, rec) in (0..SHARDS).flat_map(|shard| group.shard(shard).iter().map(move |rec| (shard, rec))) {
                assert_eq!(rec.h >> 32, shard as u64);
            }
            group
        })
        .collect();
    include!("publish.rs")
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
                    let (results, shards) = dedup(par, &grouped, inputs, &[2], keep);
                    let rows = tables(par, &storage, &grouped, &results);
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
fn split_tables_keep_input_offsets() {
    use super::TABLE_PIECE;
    // Inputs below, at and past the piece size, with a split input between
    // whole ones: every row's offset is the sum of the lengths before it.
    let sizes = [3, TABLE_PIECE * 2 + 5, 0, TABLE_PIECE, TABLE_PIECE + 1, 7];
    let bytes: Vec<Vec<u8>> =
        sizes.iter().enumerate().map(|(i, &n)| (0..n).map(|j| ((i * 7 + j) % SHARDS) as u8).collect()).collect();
    let data: Vec<&[u8]> = bytes.iter().map(Vec::as_slice).collect();
    for workers in [1, 4] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            let grouped = publish(par, &data);
            let inputs = Inputs { name: &[0; 6], align: &[1; 6], data: &data };
            let storage = LinkStorage::new();
            let (results, _) = dedup(par, &grouped, inputs, &[SHARDS], false);
            let rows = tables(par, &storage, &grouped, &results);
            for (i, input) in data.iter().enumerate() {
                assert_eq!(rows[i].len(), input.len());
                for (j, &byte) in input.iter().enumerate() {
                    let row = rows[i][j];
                    assert_eq!((row.in_off, row.len, row.shard), (j as u32, 1, byte));
                    let index = grouped.frag_start[i] + j;
                    assert_eq!(row.out_off, results[index] & !super::DEDUP_OWNED);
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
    let group = Group::sorted(&records, vec![3, 3, 2]);
    assert_eq!(group.records.len(), records.len());
    for shard in 0..SHARDS {
        let run: Vec<u64> = group.shard(shard).iter().map(|rec| rec.h2).collect();
        let expected: Vec<u64> = (0..shards.len() as u64).filter(|&i| shards[i as usize] == shard as u64).collect();
        assert_eq!(run, expected, "shard {shard}");
    }
    let words: Vec<u32> = (0..shards.len()).map(|i| (i as u32 + 1) << SHARD_BITS | shards[i] as u32).collect();
    assert_eq!(group.meta, words);
}
