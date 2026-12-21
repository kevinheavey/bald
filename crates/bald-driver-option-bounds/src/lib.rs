//! Operand boundaries for the driver options' word scanner.
pub mod wasm;

// The next group starts at a known word boundary. Limit the range before
// adding its length, including when the final option is missing operands.
pub fn value_range(head: usize, end: usize, arity: usize) -> std::ops::Range<usize> {
    let start = head + 1;
    start..start + arity.min(end - start)
}

/// If this returns false, the cursor can restart at `cut`: even treating
/// every preceding word as a potential head, no owner could cover the cut.
pub fn may_be_owned(floor: usize, cut: usize, maximum: usize, arity: impl Fn(usize) -> usize) -> bool {
    (1..=maximum.min(cut - floor)).any(|distance| arity(cut - distance) >= distance)
}
