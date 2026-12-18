/// The fragment a walk of the buckets would reach just before bucket
/// `bucket`: the last starting at or before the previous bucket's start, or
/// the first fragment.
fn first_fragment(frags: &[MergeFrag], bucket: usize) -> usize {
    let Some(previous) = bucket.checked_sub(1) else {
        return 0;
    };
    let lim = (previous as u64) << FRAG_BUCKET_SHIFT;
    frags.partition_point(|f| u64::from(f.in_off) <= lim).saturating_sub(1)
}

/// Monotone cursor shared by the buckets in one output partition.
#[inline]
fn cursor(frags: &[MergeFrag], first: usize, dense: bool) -> impl FnMut(usize) -> usize + '_ {
    let mut fi = first_fragment(frags, first);
    let mut remaining = frags[fi + 1..].iter();
    // The sentinel lies above every bucket floor, including the last
    // bucket of a full-width input. A bucket with no new fragment only
    // has to compare its floor to this saved offset.
    let mut next = remaining.next().map_or(u64::MAX, |f| u64::from(f.in_off));
    move |bucket| {
        let lim = (bucket as u64) << FRAG_BUCKET_SHIFT;
        // For dense tables skip eight sorted offsets at once. The first
        // offset is already in next, so remaining[6] is the eighth.
        // nth(7) then loads the next candidate, if there is one.
        if dense {
            while remaining.as_slice().get(6).is_some_and(|f| u64::from(f.in_off) <= lim) {
                fi += 8;
                next = remaining.nth(7).map_or(u64::MAX, |f| u64::from(f.in_off));
            }
        }
        while next <= lim {
            fi += 1;
            next = remaining.next().map_or(u64::MAX, |f| u64::from(f.in_off));
        }
        fi
    }
}
