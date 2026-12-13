/// Serve one merge section's scan from the warm-relink cache: walk the
/// file's blob for a record with this section index, and check the shard
/// count still matches. The tables are Pod slices into the cache mmap.
/// Also says whether the cached records carry their second hash.
fn cached_merge_scan<'link, const OFFSETS: usize>(
    cache_session: CacheRead<'link>,
    obj: &ObjectFile<'link>,
    section: SectionId,
) -> Option<(ScanSec<'link, OFFSETS>, bool)> {
    let blob = mergescan(cache_session, obj.name)?;
    let section_len = obj.section_bytes(section.index()).ok()?.len() as u64;
    if blob.len() < 8 {
        return None;
    }
    let rd = |offset: usize| bald_binary_read::read_u32_le(blob, offset).map(|value| value as usize);
    let nsecs = rd(0)?;
    // One bald binary can select either monomorphized shard width based on
    // the whole link's merge-byte volume. A cache recorded before an input
    // change may therefore carry the other width; reject it instead of
    // interpreting its first fragment bytes as additional offsets.
    let width = rd(4)?;
    let hashed2 = width & MERGE_SCAN_HASHED2 as usize != 0;
    if width & !(MERGE_SCAN_HASHED2 as usize) != OFFSETS * size_of::<u32>() {
        return None;
    }
    let mut off = 8usize;
    let owidth = OFFSETS * size_of::<u32>();
    for _ in 0..nsecs {
        let sx = rd(off)?;
        let nfrags = rd(off + 4)?;
        let obytes = (off + 8, off + 8 + owidth);
        let fstart = obytes.1.next_multiple_of(8);
        let fbytes = (fstart, fstart.checked_add(nfrags.checked_mul(size_of::<FragScan>())?)?);
        if fbytes.1 > blob.len() {
            return None;
        }
        if sx == section.index() {
            let offsets: &'link [u32] = bytemuck::cast_slice(&blob[obytes.0..obytes.1]);
            let offsets: &'link [u32; OFFSETS] = offsets.try_into().ok()?;
            let frags: &'link [FragScan] = bytemuck::cast_slice(&blob[fbytes.0..fbytes.1]);
            // Internal consistency: shard offsets partition the fragment
            // table, every byte range lies within its input section, and `fi`
            // is a permutation of 0..len. These uphold the unchecked reads and
            // parallel raw writes in dedup_frags.
            if offsets[0] != 0 || *offsets.last()? as usize != frags.len() || descending_offsets(offsets) {
                return None;
            }
            let mut seen = vec![0u64; frags.len().div_ceil(64)];
            for e in frags {
                let fi = e.fi.index();
                if fi >= frags.len() || e.in_off as u64 + e.len as u64 > section_len {
                    return None;
                }
                let bit = 1u64 << (fi & 63);
                let word = &mut seen[fi >> 6];
                if *word & bit != 0 {
                    return None;
                }
                *word |= bit;
            }
            // The scan read every string; its record reads none, which left
            // the first touch to the writers. Those copy a mapping's strings
            // in hash order from every worker at once and queued on its page
            // tables, costing more than the cached scan saved.
            if section_len >= 4096 {
                bald_memory_advice::pages::populate_read(obj.section_bytes(section.index()).ok()?);
            }
            return Some(((frags, offsets), hashed2));
        }
        off = fbytes.1;
    }
    None
}
