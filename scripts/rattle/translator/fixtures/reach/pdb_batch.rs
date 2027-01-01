// The same caller is compiled by rustc and Rattle. The native operation
// owns the pool, the candidate views, and the hash tables.
unsafe extern "C" {
    fn bald_pdb_first(
        workers: usize,
        hashes: *const u64,
        ends: *const usize,
        count: usize,
        data: *const u8,
        bytes: usize,
        output: *mut u32,
        capacity: usize,
    ) -> u32;
}

#[inline(never)]
fn batch(workers: usize, hashes: &[u64], ends: &[usize], data: &[u8], output: &mut [u32]) -> u32 {
    assert_eq!(hashes.len(), ends.len());
    // SAFETY: slices remain live until the synchronous return. The output
    // is exclusive. The host validates offsets before constructing views.
    unsafe {
        bald_pdb_first(
            workers,
            hashes.as_ptr(),
            ends.as_ptr(),
            hashes.len(),
            data.as_ptr(),
            data.len(),
            output.as_mut_ptr(),
            output.len(),
        )
    }
}

const GUARD: u32 = 0xa5a5_5a5a;

fn inputs(count: usize) -> (Vec<u64>, Vec<usize>, Vec<u8>) {
    let mut data = vec![0xff];
    let mut hashes = Vec::new();
    let mut ends = Vec::new();
    for i in 0..count {
        // An odd multiplier permutes all 8192 keys. Four keys per hash,
        // all 64 shards, and repeated records at distinct addresses.
        let key = (i * 4051 % 8192) as u64;
        hashes.push(((key & 63) << 40) | (key / 256));
        if key != 0 {
            data.push(key as u8);
            data.push((key >> 8) as u8);
            for j in 0..key % 13 {
                data.push(j as u8);
            }
        }
        ends.push(data.len() - 1);
    }
    (hashes, ends, data)
}

fn verify(owners: &[u32], count: usize) {
    assert_eq!(owners.len(), count);
    for i in 0..count {
        assert_eq!(owners[i] as usize, i % 8192);
    }
}

fn workload() -> Option<(usize, usize)> {
    let mut args = std::env::args().skip(1);
    let workers = args.next()?.parse::<usize>().unwrap();
    let rounds = args.next().unwrap().parse::<usize>().unwrap();
    assert!(matches!(workers, 1 | 2 | 4) && rounds > 0 && args.next().is_none());
    Some((workers, rounds))
}

fn check(workers: usize, count: usize, rounds: usize) {
    let (hashes, ends, data) = inputs(count);
    let mut owners = vec![GUARD; count + 2];
    for _ in 0..rounds {
        assert_eq!(batch(workers, &hashes, &ends, &data[1..], &mut owners[1..]), 0);
        assert_eq!(owners[0], GUARD);
        assert_eq!(owners[count + 1], GUARD);
        verify(&owners[1..count + 1], count);
    }
}

fn main() {
    if let Some((workers, rounds)) = workload() {
        check(workers, 131111, rounds);
        println!("PDB timing workload checked");
        return;
    }
    let mut output = [GUARD; 3];
    let hashes = [1, 2, 3];
    assert_eq!(batch(0, &hashes, &[1, 2, 3], b"abc", &mut output), 1);
    assert_eq!(batch(1, &hashes, &[1, 2, 3], b"abc", &mut output[..2]), 1);
    for ends in [[1, 4, 3], [2, 1, 3], [1, 1, 2]] {
        assert_eq!(batch(2, &hashes, &ends, b"abc", &mut output), 2);
        assert_eq!(output, [GUARD; 3]);
    }
    for workers in [1, 2, 4] {
        // One shard and one hash. Mix repeats, empty records, and an
        // equal prefix with a different length. Use the exact capacity.
        let mut first = [GUARD; 8];
        assert_eq!(batch(workers, &[0; 8], &[0, 2, 3, 5, 5, 6, 7, 8], b"abaabbab", &mut first), 0);
        assert_eq!(first, [0, 1, 2, 1, 0, 5, 2, 5]);
        for count in [0, 1, 16383, 16384, 16385, 131111] {
            check(workers, count, 1);
        }
    }
    println!("PDB batches checked");
}
