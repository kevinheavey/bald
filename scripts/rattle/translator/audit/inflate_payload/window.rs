// Access for private payload tests with initialized padding. The
// borrowed storage remains alive for the lifetime of this window.
pub(super) fn payload_window(area: &mut [u8], size: usize, next: usize, have: usize) -> Window<'_> {
    assert!(size <= 32768 && area.len() >= size + Window::padding());
    assert!(have <= size && next <= have && (have == size || next == have) && (size == 0 || next < size));
    let mut w = unsafe { Window::from_padded_raw_parts(area.as_mut_ptr(), area.len(), size) };
    w.have = have;
    w.next = next;
    w
}
