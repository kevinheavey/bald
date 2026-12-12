{
    let nb = (last.in_off as usize >> FRAG_BUCKET_SHIFT) + 1;
    // A large index is built in parallel ranges, each starting from a binary search.
    let workers = RadixWorkers::reserve(if nb >= 4 * RANGE { nb.div_ceil(RANGE) } else { 1 });
    let range =
        if workers.0 == 0 { RANGE } else { nb.div_ceil(workers.0 + 1).div_ceil(BLOCK_BUCKETS) * BLOCK_BUCKETS };
    if self.compact_bucket {
        let nc = nb.div_ceil(BLOCK_BUCKETS);
        let mut fine: Vec<u16> = Vec::with_capacity(nb);
        let mut coarse: Vec<u32> = Vec::with_capacity(nc);
        let fine_slots = &mut fine.spare_capacity_mut()[..nb];
        let coarse_slots = &mut coarse.spare_capacity_mut()[..nc];
        let fill = |first: usize, fine: &mut [MaybeUninit<u16>], coarse: &mut [MaybeUninit<u32>]| {
            let mut fi = first_fragment(frags, first);
            let mut base = 0usize;
            for (offset, slot) in fine.iter_mut().enumerate() {
                let bi = first + offset;
                fi = advance_fragment(frags, fi, bi);
                if bi.is_multiple_of(BLOCK_BUCKETS) {
                    base = fi;
                    coarse[offset / BLOCK_BUCKETS].write(fi as u32);
                }
                let delta = fi - base;
                // Each bucket spans 64 input bytes and a block spans 256
                // buckets. Valid merge fragments start at distinct byte
                // offsets, so even one-byte fragments contribute at most
                // 16,384 indices within a block.
                debug_assert!(delta <= u16::MAX as usize);
                slot.write(delta as u16);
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
        // SAFETY: every fine and coarse slot was initialized above.
        unsafe {
            fine.set_len(nb);
            coarse.set_len(nc);
        }
        let fine = storage.retain(fine).as_slice();
        let coarse = storage.retain(coarse).as_slice();
        return PreparedOffsetMap::compact(fine, coarse);
    }
    // Every slot is assigned below. Write through spare capacity so
    // the allocator does not zero the index immediately before this
    // pass overwrites it.
    let mut bucket: Vec<u32> = Vec::with_capacity(nb);
    let slots = &mut bucket.spare_capacity_mut()[..nb];
    let fill = |first: usize, slots: &mut [MaybeUninit<u32>]| {
        let mut fi = first_fragment(frags, first);
        for (offset, slot) in slots.iter_mut().enumerate() {
            fi = advance_fragment(frags, fi, first + offset);
            slot.write(fi as u32);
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
    // SAFETY: the fills write each of the `nb` spare slots exactly once.
    unsafe { bucket.set_len(nb) };
    PreparedOffsetMap::wide(storage.retain(bucket).as_slice())
}
