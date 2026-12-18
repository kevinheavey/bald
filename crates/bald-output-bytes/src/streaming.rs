use std::arch::x86_64::{__m512i, _mm_sfence, _mm512_stream_si512};

/// The caller checks AVX-512F support and equal lengths.
#[target_feature(enable = "avx512f")]
pub(super) fn copy(dst: &mut [u8], src: &[u8]) {
    let (head, lines, tail) = bytemuck::pod_align_to_mut::<u8, __m512i>(dst);
    let (src_head, rest) = src.split_at(head.len());
    let (body, src_tail) = rest.split_at(size_of_val(lines));
    head.copy_from_slice(src_head);
    // Load four lines before the first store. Interleaving reads and
    // writes can stall when the destination is just ahead of the source
    // within their respective pages.
    let (dst_groups, dst_rest) = lines.as_chunks_mut::<4>();
    let (src_groups, src_rest) = body.as_chunks::<64>().0.as_chunks::<4>();
    for (dst, src) in dst_groups.iter_mut().zip(src_groups) {
        let values: [__m512i; 4] = bytemuck::cast(*src);
        for (to, value) in dst.iter_mut().zip(values) {
            // SAFETY: each exclusive __m512i is a complete, aligned cache line.
            unsafe { _mm512_stream_si512(to, value) };
        }
    }
    for (to, from) in dst_rest.iter_mut().zip(src_rest) {
        // SAFETY: each exclusive __m512i is a complete, aligned cache line.
        unsafe { _mm512_stream_si512(to, bytemuck::cast(*from)) };
    }
    // Finish streaming writes before ordinary stores or publication.
    _mm_sfence();
    tail.copy_from_slice(src_tail);
}
