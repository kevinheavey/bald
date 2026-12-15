use super::{Group, Grouped, Inputs, LinkStorage, Rec, Result, SHARD_BITS, SHARDS, UninitVec, dedup, tables};
use rayon::prelude::*;

// One-byte fragments, one distinct byte in each active shard. Feed the
// publisher the same group shape as the proof, with the real worker pool,
// hash tables, result writer and final arena-backed fragment tables.
fn publish(par: &bald_par::Par, data: &[&[u8]]) -> Result<Option<Grouped>> {
    let merge_inputs = data;
    let groups: Vec<Group> = data
        .iter()
        .enumerate()
        .map(|(input, bytes)| {
            let mut group = Group { shards: vec![vec![]; SHARDS], meta: vec![], counts: vec![bytes.len() as u32] };
            for (index, &byte) in bytes.iter().enumerate() {
                group.meta.push((1 << SHARD_BITS) | u32::from(byte));
                group.shards[usize::from(byte)].push(Rec {
                    h: u64::from(byte) << 32,
                    h2: u64::from(byte),
                    len: 1,
                    in_off: index as u32,
                    input: input as u32,
                    fragment: index as u32,
                });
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
                let grouped = publish(par, &data).unwrap().unwrap();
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
            let grouped = publish(par, &data).unwrap().unwrap();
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
