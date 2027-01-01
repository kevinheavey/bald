// All 64 shards are live. Four distinct records deliberately collide
// at each hash. Equal records at different addresses straddle input chunks.
use bald_par::Par;
use bald_pdb_index::index::first_occurrences;

fn main() {
    for workers in [1, 2, 4] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        Par::install(&pool, |par| {
            for count in [0, 1, 16383, 16384, 16385, 131111] {
                let mut storage = Vec::new();
                let mut input = Vec::new();
                for i in 0..count {
                    storage.push(((i % 8192) as u64).to_le_bytes());
                }
                for i in 0..count {
                    let key = (i % 8192) as u64;
                    let hash = ((key & 63) << 40) | (key / 256);
                    let bytes = if key == 0 { &storage[i][..0] } else { storage[i].as_slice() };
                    input.push((hash, bytes));
                }
                let first = first_occurrences(par, &input);
                assert_eq!(first.len(), count);
                for (i, owner) in first.iter().enumerate() {
                    assert_eq!(*owner as usize, i % 8192);
                }
            }
        });
    }
    println!("PDB first owners checked");
}
