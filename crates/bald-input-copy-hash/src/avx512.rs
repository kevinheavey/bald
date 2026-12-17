//! XXH3 stripe accumulation, block scrambling and default-secret finalization.

use crate::secret::SECRET;
use bald_binary_read::endian::{ByteOrder, Le};
use std::arch::x86_64::{__m512i, _mm_sfence, _mm512_loadu_si512, _mm512_stream_si512};

type Lanes = [u64; 8];

// Keep the eight independent lanes visible to LLVM inside the AVX-512F kernel.
#[inline(always)]
fn accumulate(acc: Lanes, data: Lanes, secret: Lanes) -> Lanes {
    std::array::from_fn(|i| {
        let keyed = data[i] ^ secret[i];
        let product = (keyed & 0xffff_ffff) * (keyed >> 32);
        // Each adjacent pair contributes its unkeyed words in reverse order.
        acc[i].wrapping_add(data[i ^ 1]).wrapping_add(product)
    })
}

#[inline(always)]
fn scramble(acc: Lanes, secret: Lanes) -> Lanes {
    std::array::from_fn(|i| (acc[i] ^ (acc[i] >> 47) ^ secret[i]).wrapping_mul(0x9e3779b1))
}

// Keep a single 512-bit accumulator across stripes. Carrying an array through
// the loop instead makes LLVM split the arithmetic into two 256-bit halves.
#[inline(always)]
fn lanes_of(vector: __m512i) -> Lanes {
    // SAFETY: both types are 64 bytes and admit every bit pattern.
    unsafe { std::mem::transmute(vector) }
}

#[inline(always)]
fn vector_of(lanes: Lanes) -> __m512i {
    // SAFETY: the inverse of lanes_of.
    unsafe { std::mem::transmute(lanes) }
}

#[derive(Clone, Copy)]
struct Copy {
    source: *const u8,
    dest: *mut u8,
    len: usize,
}

const P1: u64 = 0x9e3779b185ebca87;
const P2: u64 = 0xc2b2ae3d27d4eb4f;

#[inline]
#[target_feature(enable = "avx512f")]
unsafe fn stripe<const NT: bool>(acc: __m512i, data: *const u8, secret: *const u8, copy: Copy) -> __m512i {
    // SAFETY: the caller provides two readable 64-byte stripes.
    let data_pointer = data;
    let (data, secret) = unsafe { (_mm512_loadu_si512(data.cast()), _mm512_loadu_si512(secret.cast())) };
    // SAFETY: the subtraction rejects stripes before the source. Every
    // accepted 64-byte read/write is bounded; destination+at is 64-aligned.
    unsafe {
        let at = (data_pointer as usize).wrapping_sub(copy.source as usize) & !63;
        if NT && at <= copy.len.saturating_sub(64) && copy.len >= 64 {
            let bytes = _mm512_loadu_si512(copy.source.add(at).cast());
            _mm512_stream_si512(copy.dest.add(at).cast(), bytes);
        }
    }
    vector_of(accumulate(lanes_of(acc), lanes_of(data), lanes_of(secret)))
}

#[target_feature(enable = "avx512f")]
pub(super) unsafe fn copy_hash(data: &[u8], body: usize, output: &mut [u8]) -> u128 {
    assert!(data.len() > 240 && body + output.len() + 64 <= data.len());
    let leading = ((64 - (output.as_ptr() as usize & 63)) & 63).min(output.len());
    let copy = Copy {
        source: unsafe { data.as_ptr().add(body + leading) },
        dest: unsafe { output.as_mut_ptr().add(leading) },
        len: output.len() - leading,
    };
    let lanes: Lanes =
        [0xc2b2ae3d, P1, P2, 0x165667b19e3779f9, 0x85ebca77c2b2ae63, 0x85ebca77, 0x27d4eb2f165667c5, 0x9e3779b1];
    let mut acc = vector_of(lanes);
    // SAFETY: the last 64 bytes hold the scramble secret.
    let scramble_secret = lanes_of(unsafe { _mm512_loadu_si512(SECRET.as_ptr().add(128).cast()) });
    let blocks = (data.len() - 1) / 1024;
    for block in 0..blocks {
        for i in 0..16 {
            // SAFETY: a complete block supplies 16 stripes; secret offsets
            // 0..=120 each leave at least 64 readable bytes.
            acc = unsafe {
                stripe::<true>(acc, data.as_ptr().add(block * 1024 + i * 64), SECRET.as_ptr().add(i * 8), copy)
            };
        }
        acc = vector_of(scramble(lanes_of(acc), scramble_secret));
    }
    let at = blocks * 1024;
    for i in 0..(data.len() - 1 - at) / 64 {
        // SAFETY: these are the complete remaining stripes, bounded above
        // by 15; each secret offset leaves a complete 64-byte stripe.
        acc = unsafe { stripe::<true>(acc, data.as_ptr().add(at + i * 64), SECRET.as_ptr().add(i * 8), copy) };
    }
    // SAFETY: the input exceeds 240 bytes, and secret[121..185] is in bounds.
    acc = unsafe { stripe::<false>(acc, data.as_ptr().add(data.len() - 64), SECRET.as_ptr().add(121), copy) };
    let lanes = lanes_of(acc);
    _mm_sfence();
    output[..leading].copy_from_slice(&data[body..body + leading]);
    let tail = leading + (copy.len & !63);
    let end = body + output.len();
    output[tail..].copy_from_slice(&data[body + tail..end]);
    let low = merge::<11>(&lanes, (data.len() as u64).wrapping_mul(P1));
    let high = merge::<117>(&lanes, !(data.len() as u64).wrapping_mul(P2));
    u128::from(low) | (u128::from(high) << 64)
}

fn merge<const START: usize>(lanes: &[u64; 8], mut sum: u64) -> u64 {
    for i in 0..4 {
        let word = |offset| Le::get_at::<u64>(&SECRET, offset);
        let a = lanes[2 * i] ^ word(START + 16 * i);
        let b = lanes[2 * i + 1] ^ word(START + 16 * i + 8);
        let product = u128::from(a) * u128::from(b);
        sum = sum.wrapping_add(product as u64 ^ (product >> 64) as u64);
    }
    sum ^= sum >> 37;
    sum = sum.wrapping_mul(0x165667919e3779f9);
    sum ^ (sum >> 32)
}

// Exercise the arithmetic even when the runner cannot execute copy_hash.
#[test]
fn lane_arithmetic_matches_wide_reference() {
    let data = std::array::from_fn(|i| P1.wrapping_mul(i as u64 + 1));
    let secret = std::array::from_fn(|i| P2.rotate_right(7 * i as u32));
    let initial = [u64::MAX; 8];
    let accumulated = accumulate(initial, data, secret);
    let scrambled = scramble(accumulated, secret);
    for i in 0..8 {
        let keyed = data[i] ^ secret[i];
        let other = if i % 2 == 0 { i + 1 } else { i - 1 };
        let product = u128::from(keyed as u32) * u128::from(keyed >> 32);
        let sum = (u128::from(initial[i]) + u128::from(data[other]) + product) as u64;
        assert_eq!(accumulated[i], sum);
        let mixed = sum ^ (sum >> 47) ^ secret[i];
        assert_eq!(scrambled[i], (u128::from(mixed) * 0x9e3779b1) as u64);
    }
}
