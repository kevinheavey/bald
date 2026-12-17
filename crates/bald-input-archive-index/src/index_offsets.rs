//! Skip identical GNU member offsets; equality does not depend on byte order.
pub(crate) fn end<const WIDTH: usize>(bytes: &[u8], first: usize) -> usize {
    const { assert!(WIDTH == 4 || WIDTH == 8, "GNU offsets are four or eight bytes") }
    let pattern = &bytes[first * WIDTH..(first + 1) * WIDTH];
    let mut at = (first + 1) * WIDTH;
    #[cfg(target_arch = "x86_64")]
    {
        use fearless_simd::{Bytes, Level, SimdBase, SimdMask, u8x16, u32x4, u64x2};
        let s = Level::baseline().as_sse2().expect("SSE2 is baseline on x86-64");
        let wanted = if WIDTH == 4 {
            u32x4::splat(s, u32::from_ne_bytes(pattern.try_into().expect("GNU offset width"))).to_bytes()
        } else {
            u64x2::splat(s, u64::from_ne_bytes(pattern.try_into().expect("GNU offset width"))).to_bytes()
        };
        while at + 16 <= bytes.len() {
            let equal = u8x16::from_slice(s, &bytes[at..at + 16]).simd_eq(wanted).to_bitmask();
            if equal != 0xffff {
                break;
            }
            at += 16;
        }
    }
    // This also handles the at most three matching words before a SIMD
    // mismatch, and is the complete implementation on other host targets.
    while at + WIDTH <= bytes.len() && &bytes[at..at + WIDTH] == pattern {
        at += WIDTH;
    }
    at / WIDTH
}

#[cfg(test)]
mod tests {
    use super::end;

    fn check<const WIDTH: usize>() {
        for first in 0..4 {
            for count in 1..=12 {
                let n = first + count;
                let mut bytes: Vec<_> = (0..n * WIDTH).map(|i| (i % WIDTH) as u8).collect();
                assert_eq!(end::<WIDTH>(&bytes, first), n);
                bytes.extend((0..4 * WIDTH).map(|i| (i % WIDTH) as u8));
                for lane in 0..WIDTH {
                    bytes[n * WIDTH + lane] ^= 0x80;
                    assert_eq!(end::<WIDTH>(&bytes, first), n, "width={WIDTH}, run={count}, lane={lane}");
                    bytes[n * WIDTH + lane] ^= 0x80;
                }
            }
        }
    }

    #[test]
    fn repeated_offsets_stop_at_the_first_different_word() {
        check::<4>();
        check::<8>();
    }
}
