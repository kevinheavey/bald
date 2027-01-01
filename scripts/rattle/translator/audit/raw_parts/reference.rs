#[inline(never)]
pub fn roundtrip<T>(values: Vec<T>) -> Vec<T> {
    let (buffer, len, capacity) = values.into_raw_parts();
    // SAFETY: same type, allocation, initialized prefix and capacity.
    unsafe { Vec::from_raw_parts(buffer, len, capacity) }
}
