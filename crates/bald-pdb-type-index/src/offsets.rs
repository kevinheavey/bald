/// Each record's offset in the stream, or none when the header or block
/// offsets don't describe the records exactly, or only one worker is available.
fn offsets(par: &bald_par::Par, bytes: &[u8], hashes: &[u8]) -> Option<Vec<u32>> {
    let field = |at| u32_at(bytes, at).ok();
    if field(4)? != 56 || field(8)? != FIRST || bytes.len() > u32::MAX as usize {
        return None;
    }
    let count = field(12)?.checked_sub(FIRST)? as usize;
    let payload = bytes.get(56..)?;
    if payload.len() != field(16)? as usize || count > payload.len() / 4 {
        return None;
    }
    // With one worker the serial walk avoids block setup and scheduling.
    if rayon::current_num_threads() == 1 {
        return None;
    }
    let (at, len) = (field(40)? as usize, field(44)? as usize);
    let pairs: Vec<(usize, usize)> = hashes
        .get(at..at.checked_add(len)?)?
        .as_chunks::<8>()
        .0
        .iter()
        .map(|pair| {
            let index = Le::get_at::<u32>(pair, 0);
            let offset = u32::from_le_bytes(pair[4..].try_into().unwrap());
            (index.wrapping_sub(FIRST) as usize, offset as usize)
        })
        .collect();
    // Blocks start at the first record and only move forward.
    if pairs.first() != Some(&(0, 0))
        || pairs.windows(2).any(|w| w[1].0 <= w[0].0 || w[1].1 <= w[0].1)
        || pairs.last()?.0 >= count.max(1)
        || pairs.last()?.1 >= payload.len().max(1)
    {
        return None;
    }
    let ends = pairs.iter().skip(1).copied().chain(std::iter::once((count, payload.len())));
    // Block record counts partition the final table. Lend each worker its
    // disjoint slice instead of allocating and concatenating per-block tables.
    let mut offsets = Vec::<u32>::with_capacity(count);
    let mut remaining = &mut offsets.spare_capacity_mut()[..count];
    #[cfg(kani)]
    for slot in remaining.iter_mut() {
        slot.write(u32::MAX);
    }
    let blocks: Vec<_> = pairs
        .iter()
        .copied()
        .zip(ends)
        .map(|((first, start), (next, end))| {
            let (block, rest) = std::mem::take(&mut remaining).split_at_mut(next - first);
            remaining = rest;
            (start, end, block)
        })
        .collect();
    par.into_iter(blocks).try_for_each(|(start, end, offsets)| fill_block(payload, start, end, offsets))?;
    #[cfg(kani)]
    for slot in &offsets.spare_capacity_mut()[..count] {
        // SAFETY: the proof poisons all three slots before dispatch.
        assert!(unsafe { slot.assume_init() } != u32::MAX);
    }
    // SAFETY: the monotonic pairs partition 0..count into disjoint slices.
    // Every worker filled its entire slice before returning Some(()), and
    // try_for_each joined all workers successfully before exposing the table.
    unsafe { offsets.set_len(count) };
    Some(offsets)
}

#[inline(always)]
fn fill_block(payload: &[u8], start: usize, end: usize, offsets: &mut [std::mem::MaybeUninit<u32>]) -> Option<()> {
    fill_lengths(start, end, offsets, record_iter(payload.get(start..end)?).map(|record| record.ok().map(<[u8]>::len)))
}
