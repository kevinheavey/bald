use fearless_simd::{Select, SimdBase, SimdCombine, SimdWiden, u8x16, u32x8, x86::Avx2};

// Cache the checked token so short hashes can tail-call the kernel without
// carrying the feature detector's initialization path in the hot function.
#[inline]
pub(super) fn token() -> Option<Avx2> {
    static TOKEN: bald_par::Once<Option<Avx2>> = bald_par::Once::new();
    *TOKEN.get_or_init(|| fearless_simd::Level::new().as_avx2())
}

const POWERS: [u32; 17] = {
    let mut a = [1u32; 17];
    let mut i = 1;
    while i < 17 {
        a[i] = a[i - 1].wrapping_mul(67);
        i += 1;
    }
    a
};
const BIAS: u32 = {
    let mut s = 0u32;
    let mut i = 0;
    while i < 16 {
        s = s.wrapping_add(POWERS[i]);
        i += 1;
    }
    s.wrapping_mul(113)
};

const fn weights(n: usize) -> [u32; 8] {
    let mut a = [0; 8];
    let mut i = 0;
    while i < 8 {
        a[i] = POWERS[n - i];
        i += 1;
    }
    a
}

#[inline(always)]
fn block(s: Avx2, input: &[u8; 16], lo: &[u32; 8], hi: &[u32; 8]) -> u32 {
    let v = u8x16::from_slice(s, input);
    let upper = v.simd_gt(64u8) & v.simd_lt(91u8);
    let b = upper.select(v | 32u8, v);
    let (l, h) = b.widen();
    let (l0, l1) = l.widen();
    let (h0, h1) = h.widen();
    let a = l0.combine(l1) * u32x8::from_slice(s, lo);
    let b = h0.combine(h1) * u32x8::from_slice(s, hi);
    (a + b).reduce_sum()
}

fearless_simd::kernel! {
    pub(super) fn hash(s: Avx2, name: &[u8]) -> u32 {
        const LO: [u32; 8] = weights(15);
        const HI: [u32; 8] = weights(7);
        let (chunks, tail) = name.as_chunks::<16>();
        let mut r = 0u32;
        for input in chunks {
            let sum = block(s, input, &LO, &HI);
            r = r.wrapping_mul(POWERS[16]).wrapping_add(sum.wrapping_sub(BIAS));
        }
        for &c in tail {
            r = r.wrapping_mul(67).wrapping_add(u32::from(c.to_ascii_lowercase()).wrapping_sub(113));
        }
        r
    }
}
