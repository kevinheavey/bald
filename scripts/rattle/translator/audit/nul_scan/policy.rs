// The only export crosses the C ABI with no arguments and a u32 result.
// This is the exact CPU predicate used by bald-input-name's resolver.
#[unsafe(no_mangle)]
pub extern "C" fn use_wide_vectors() -> u32 {
    u32::from(bald_x86_features::has_avx2() && fearless_simd::Level::new().as_avx2().is_some())
}
