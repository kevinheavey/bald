{
    let nb = (last.in_off as usize >> FRAG_BUCKET_SHIFT) + 1;
    // A large index is built in parallel ranges, each starting from a binary search.
    let workers = RadixWorkers::reserve(if nb >= 4 * RANGE { nb.div_ceil(RANGE) } else { 1 });
    let range =
        if workers.0 == 0 { RANGE } else { nb.div_ceil(workers.0 + 1).div_ceil(BLOCK_BUCKETS) * BLOCK_BUCKETS };
    if self.compact_bucket {
        let nc = nb.div_ceil(BLOCK_BUCKETS);
        let mut fine = vec![0u16; nb];
        let mut coarse = vec![0u32; nc];
        let fine_slots = fine.as_mut_slice();
        let coarse_slots = coarse.as_mut_slice();
        let fill = |first: usize, fine: &mut [u16], coarse: &mut [u32]| {
            let mut cursor = cursor(frags, first, frags.len() >= nb * 8);
            let mut base = 0usize;
            for (offset, slot) in fine.iter_mut().enumerate() {
                let bi = first + offset;
                let fi = cursor(bi);
                if bi.is_multiple_of(BLOCK_BUCKETS) {
                    base = fi;
                    coarse[offset / BLOCK_BUCKETS] = fi as u32;
                }
                let delta = fi - base;
                // Each bucket spans 64 input bytes and a block spans 256
                // buckets. Valid merge fragments start at distinct byte
                // offsets, so even one-byte fragments contribute at most
                // 16,384 indices within a block.
                debug_assert!(delta <= u16::MAX as usize);
                *slot = delta as u16;
            }
        };
        if workers.0 != 0 {
            std::thread::scope(|scope| {
                let mut chunks =
                    fine_slots.chunks_mut(range).zip(coarse_slots.chunks_mut(range / BLOCK_BUCKETS));
                let first = chunks.next().unwrap();
                for (index, (fine, coarse)) in chunks.enumerate() {
                    let fill = &fill;
                    scope.spawn(move || fill((index + 1) * range, fine, coarse));
                }
                fill(0, first.0, first.1);
            });
        } else {
            fill(0, fine_slots, coarse_slots);
        }
        let fine = storage.retain(fine).as_slice();
        let coarse = storage.retain(coarse).as_slice();
        return PreparedOffsetMap::compact(fine, coarse);
    }
    let mut bucket = vec![0u32; nb];
    let slots = bucket.as_mut_slice();
    let fill = |first: usize, slots: &mut [u32]| {
        let mut cursor = cursor(frags, first, frags.len() >= nb * 8);
        for (offset, slot) in slots.iter_mut().enumerate() {
            let fi = cursor(first + offset);
            *slot = fi as u32;
        }
    };
    if workers.0 != 0 {
        std::thread::scope(|scope| {
            let mut chunks = slots.chunks_mut(range);
            let first = chunks.next().unwrap();
            for (index, slots) in chunks.enumerate() {
                let fill = &fill;
                scope.spawn(move || fill((index + 1) * range, slots));
            }
            fill(0, first);
        });
    } else {
        fill(0, slots);
    }
    PreparedOffsetMap::wide(storage.retain(bucket).as_slice())
}
