/// Copy the pending strings, each NUL-terminated, onto the end of `strtab`
/// on several threads: they are contiguous, and on a debug link they are
/// most of a 76 MB table.
fn commit_pending(par: &bald_par::Par, strtab: &mut Vec<u8>, pending: Batch<'_>) {
    use rayon::prelude::*;
    assert_eq!(strtab.len(), pending.committed, "pending strings must follow the committed prefix");
    let added = pending.end - pending.committed;
    strtab.reserve(added);
    let mut spare = &mut strtab.spare_capacity_mut()[..added];
    let copy = |chunk: &[(u32, &[u8])], mut remaining: &mut [Slot]| {
        for &(_, bytes) in chunk {
            assert!(bytes.len() < remaining.len());
            remaining[..bytes.len()].write_copy_of_slice(bytes);
            remaining[bytes.len()].write(0);
            remaining = &mut remaining[bytes.len() + 1..];
        }
        assert!(remaining.is_empty());
    };
    if added <= SERIAL_BYTES || rayon::current_num_threads() == 1 {
        copy(&pending.strings, spare);
    } else {
        // Four writers: the table's pages are new, and more threads faulting
        // them in at once contend in the kernel.
        const WRITERS: usize = 4;
        let group = pending.strings.len().div_ceil(WRITERS).max(1);
        let chunks = pending.strings.chunks(group);
        let count = chunks.len();
        let mut jobs: [_; WRITERS] = Default::default();
        for (job, chunk) in jobs.iter_mut().zip(chunks) {
            let &(last, name) = chunk.last().unwrap();
            let len = (last - chunk[0].0) as usize + name.len() + 1;
            let (out, rest) = spare.split_at_mut(len);
            *job = (chunk, out);
            spare = rest;
        }
        assert!(spare.is_empty());
        par.iter_mut(&mut jobs[..count]).for_each(|(chunk, out)| copy(chunk, out));
    }
    // SAFETY: the workers consumed the entire reserved suffix, initializing
    // each name and its NUL before the new length is published.
    unsafe { strtab.set_len(pending.end) };
}
