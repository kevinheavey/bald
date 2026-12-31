//! Pure Rust surface for the production optimized implementations. No C code.
pub fn find_byte(needle: u8, bytes: &[u8]) -> usize {
    bald_byte_search::find(needle, bytes).unwrap_or(bytes.len())
}

pub fn first_nul(bytes: &[u8]) -> usize {
    bald_input_name::find_nul(bytes).unwrap_or(bytes.len())
}

pub fn route(name: &[u8]) -> u64 {
    bald_input_name::name_bytes_hash(name)
}

pub fn checksum(bytes: &[u8]) -> u32 {
    crc32fast::hash(bytes)
}

pub fn record(bytes: &[u8]) -> u32 {
    bald_pdb_model::record_crc(bytes)
}

pub fn debug_symbol(bytes: &[u8]) -> u32 {
    bald_output_gdb_hash::symbol_hash(bytes)
}

pub fn standard_digest(bytes: &[u8], destination: &mut [u8]) -> bool {
    if destination.len() != 32 {
        return false;
    }
    destination.copy_from_slice(&bald_sha256::sha256(bytes));
    true
}

pub fn build_chunk(index: usize, bytes: &[u8], destination: &mut [u8]) -> bool {
    if destination.len() != size_of::<bald_output_digest::DigestPartial>() {
        return false;
    }
    let partial = bald_output_digest::digest_chunk_partial(index, bytes);
    destination.copy_from_slice(partial.as_flattened());
    true
}

pub fn stream(dst: &mut [u8], src: &[u8]) -> bool {
    if dst.len() != src.len() {
        return false;
    }
    bald_output_bytes::copy_streaming(dst, src);
    true
}

pub fn ordinary(dst: &mut [u8], src: &[u8]) -> bool {
    if dst.len() != src.len() {
        return false;
    }
    bald_output_bytes::copy_bytes(dst, src);
    true
}

pub fn detected() -> u32 {
    let wide = bald_x86_features::has_avx2() && fearless_simd::Level::new().as_avx2().is_some();
    u32::from(wide)
        | (u32::from(bald_x86_features::has_aes()) << 1)
        | (u32::from(bald_x86_features::has_avx2() && std::is_x86_feature_detected!("vaes")) << 2)
        | (u32::from(std::is_x86_feature_detected!("avx512f")) << 3)
        | (u32::from(
            std::is_x86_feature_detected!("pclmulqdq")
                && std::is_x86_feature_detected!("sse4.1")
                && std::is_x86_feature_detected!("sse2")
                && std::is_x86_feature_detected!("ssse3"),
        ) << 4)
        | (u32::from(bald_x86_features::has_sha256()) << 5)
        | (u32::from(bald_x86_features::has_popcnt()) << 6)
        | (u32::from(fearless_simd::Level::new().as_avx2().is_some()) << 7)
}
