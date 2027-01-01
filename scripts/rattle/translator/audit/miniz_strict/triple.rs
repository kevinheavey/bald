// The sources may be destinations of earlier writes. Check all indices
// first, then load each byte immediately before writing its destination.
#[inline(always)]
pub(super) fn triple(data: &mut [u8], pos: usize, a: usize, b: usize, c: usize) {
    let size = data.len();
    if size >= 3 && pos <= size - 3 && a < size && b < size && c < size {
        data[pos] = data[a];
        data[pos + 1] = data[b];
        data[pos + 2] = data[c];
    }
}
