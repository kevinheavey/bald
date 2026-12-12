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

/// Advance `fi` to the last fragment starting at or before bucket
/// `bucket`'s first byte; it only ever moves forward.
#[inline]
fn advance_fragment(frags: &[MergeFrag], mut fi: usize, bucket: usize) -> usize {
    let lim = (bucket as u64) << FRAG_BUCKET_SHIFT;
    // SAFETY: `fi` is a fragment index, so one past it is at most len.
    let rest = unsafe { frags.get_unchecked(fi + 1..) };
    for f in rest {
        if u64::from(f.in_off) > lim {
            break;
        }
        fi += 1;
    }
    fi
}
