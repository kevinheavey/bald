/// Copy the pending strings, each NUL-terminated, onto the end of `strtab`
/// on several threads: they are contiguous, and on a debug link they are
/// most of a 76 MB table.
pub fn commit_pending(par: &bald_par::Par, strtab: &mut Vec<u8>, pending: Pending<'_>) {
    use rayon::prelude::*;
    use std::mem::MaybeUninit;
    assert_eq!(strtab.len(), pending.committed, "pending strings must follow the committed prefix");
    let added = pending.end - pending.committed;
    strtab.reserve(added);
    let base = strtab.len();
    let spare = &mut strtab.spare_capacity_mut()[..added];
    let shared = bald_parallel_write::SharedMut::new(spare);
    // Four writers: the table's pages are new, and more threads faulting
    // them in at once contend in the kernel.
    let group = pending.strings.len().div_ceil(4).max(1);
    par.chunks(&pending.strings, group).for_each(|chunk| {
        for &(offset, bytes) in chunk {
            let start = offset as usize - base;
            // SAFETY: pending strings tile `base..pending.end` exactly, each
            // with its NUL, and every one belongs to a single chunk.
            unsafe {
                shared.copy_from_nonoverlapping(start, bytes.as_ptr().cast::<MaybeUninit<u8>>(), bytes.len());
                shared.write(start + bytes.len(), MaybeUninit::new(0));
            }
        }
    });
    // SAFETY: every byte of `base..pending.end` was written above.
    unsafe { strtab.set_len(pending.end) };
}
