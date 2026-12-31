// SAFETY: each Work has exactly two initialized pointer fields with no
// padding. Speculative copies have no ownership and cannot be executed.
unsafe impl crossbeam_deque::JobWords for Work<'_> {}
const _: () = {
    assert!(std::mem::size_of::<Work<'static>>() == 16);
    assert!(std::mem::align_of::<Work<'static>>() == 8);
    assert!(std::mem::size_of::<unsafe fn(*const ())>() == 8);
    assert!(std::mem::size_of::<*const ()>() == 8);
};
