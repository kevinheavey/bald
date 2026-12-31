// Appended to the original and automatically translated callback fixtures.
// Each result feeds the next call. Check that both compilers kept the loop
// and the indirect dispatch before collecting any timings.
#[inline(never)]
pub fn measure(handle: Handle) -> u32 {
    let mut i = 0u32;
    let mut value = 0u32;
    while i < 10_000_000 {
        value = handle.apply(value);
        i += 1;
    }
    value
}

fn main() {
    assert_eq!(measure(Handle::forward::<u8>()), 10_000_000);
    assert_eq!(measure(Handle::backward::<u8>()), 0u32.wrapping_sub(10_000_000));
}
