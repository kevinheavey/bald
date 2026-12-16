//! Exercise the real shard entry points and output encodings, including
//! collisions that would be infeasible to produce by searching for inputs.
use bald_layout_bin_merge_core::{
    DEDUP_OWNED, FragScan, FragmentId, LARGE_MERGE_SHARDS, SMALL_MERGE_SHARDS, dedup_fragment_slice,
    dedup_fragment_slice_long, long_table::Table, merge_hash2, shard_of,
};
use bald_parallel_write::SharedInit;
use hashbrown::HashTable;
use rustc_hash::FxHasher;
use std::hash::Hasher;
use std::mem::MaybeUninit;

fn hash(bytes: &[u8]) -> u64 {
    let mut h = FxHasher::default();
    h.write(bytes);
    h.finish()
}

fn main() {
    let exact = cfg!(exact_oracle);
    println!("exact {}", u8::from(exact));
    for k in 1u32..=91 {
        let bytes = k.to_le_bytes();
        let h = hash(&bytes);
        let h2 = merge_hash2(&bytes);
        let a = shard_of::<SMALL_MERGE_SHARDS>(h);
        let b = shard_of::<LARGE_MERGE_SHARDS>(h);
        println!("hash {k} {h} {h2} {a} {b}");
    }
    let data: Vec<_> = (0..149u8).map(|n| vec![n; usize::from(n % 7 + 1)]).collect();
    for mode in 0..3 {
        let mut direct = Table::with_capacity(1);
        let mut ordinary = HashTable::new();
        let mut end = 0u64;
        for i in 0..data.len() * 4 {
            let key = i * 73 % data.len();
            let bytes = &data[key];
            let (h, h2) = if mode == 2 { (15, 0) } else { (hash(bytes), merge_hash2(bytes)) };
            let exp = if mode == 2 && i / data.len() == 1 { 6 } else { key % 5 };
            let align = 1 << exp;
            let rec = [FragScan { h, h2, fi: FragmentId::from_usize_unchecked(0), in_off: 0, len: bytes.len() as u32 }];
            let (out, owned) = if mode == 0 {
                let mut row = [MaybeUninit::uninit()];
                let args = (SharedInit::new(&mut row), 0);
                if align == 1 {
                    dedup_fragment_slice::<false>(&rec, bytes, &mut ordinary, args, align, &mut end, None);
                } else {
                    dedup_fragment_slice::<true>(&rec, bytes, &mut ordinary, args, align, &mut end, None);
                }
                // SAFETY: the single input record writes row zero.
                let r = unsafe { row[0].assume_init() };
                assert_eq!(r.len as usize, bytes.len());
                assert_eq!((r.in_off, r.shard), (0, 0));
                (r.out_off, r.owned)
            } else {
                let mut row = [MaybeUninit::uninit()];
                let args = (SharedInit::new(&mut row), 0);
                if align == 1 {
                    dedup_fragment_slice_long::<false, true>(&rec, bytes, &mut direct, args, align, &mut end, None);
                } else {
                    dedup_fragment_slice_long::<true, true>(&rec, bytes, &mut direct, args, align, &mut end, None);
                }
                // SAFETY: result range starts at zero and contains one element.
                let word = unsafe { row[0].assume_init() };
                (word & !DEDUP_OWNED, word & DEDUP_OWNED != 0)
            };
            println!("row {mode} {key} {exp} {h} {h2} {out} {} {end}", u8::from(owned));
        }
    }
    // Two eligible copies straddle the end of the original table.
    let mut table = Table::with_capacity(1);
    let mut end = 1;
    let data: Vec<_> = (0..10u8).map(|i| [i; 3]).collect();
    for (i, align) in [(0, 1), (0, 8)].into_iter().chain((1..10).map(|i| (i, 1))) {
        let (_, own) = table.get_or_insert::<true>((15, i as u64), &data[i], align, &mut end);
        assert!(own);
    }
    let (pos, own) = table.get_or_insert::<true>((15, 0), &data[0], 1, &mut end);
    assert!(!own);
    println!("wrapped {pos} {end}");
}
