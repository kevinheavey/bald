//! A small SHA-256 (FIPS 180-4) for Mach-O code signatures,
//! the dominant cost of a Mach-O link: fixed-size `[u8; 64]` blocks borrowed
//! from the input avoid copies and let the round loops' bounds checks go.

const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98,
    0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786,
    0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8,
    0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
    0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819,
    0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a,
    0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
    0xc67178f2,
];

const H0: [u32; 8] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];

/// The SHA-256 block compression: fold a 64-byte `block` into state `h`,
/// reusing the caller's message-schedule scratch `w`. Fixed-size arrays keep
/// every index provably in range, so no bounds checks land in the round loops.
fn compress(h: &mut [u32; 8], w: &mut [u32; 64], block: &[u8; 64]) {
    for i in 0..16 {
        w[i] = u32::from_be_bytes([block[i * 4], block[i * 4 + 1], block[i * 4 + 2], block[i * 4 + 3]]);
    }
    for i in 16..64 {
        let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
        let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
    }

    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = *h;
    // Iterate the round constants and message schedule together: the zipped
    // iterators carry no bounds checks, unlike `K[i]` / `w[i]` indexing.
    for (&ki, &wi) in K.iter().zip(w.iter()) {
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(ki).wrapping_add(wi);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);
        hh = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    }
    h[0] = h[0].wrapping_add(a);
    h[1] = h[1].wrapping_add(b);
    h[2] = h[2].wrapping_add(c);
    h[3] = h[3].wrapping_add(d);
    h[4] = h[4].wrapping_add(e);
    h[5] = h[5].wrapping_add(f);
    h[6] = h[6].wrapping_add(g);
    h[7] = h[7].wrapping_add(hh);
}

/// Portable scalar SHA-256 digest of `msg` (the fallback path).
fn sha256_scalar(msg: &[u8]) -> [u8; 32] {
    let mut h = H0;
    let mut w = [0u32; 64];

    for_each_block(msg, |block| compress(&mut h, &mut w, block));
    digest_bytes(&h)
}

/// Feed borrowed input blocks and the one or two padded final blocks to a
/// compressor. Inlining keeps each hardware implementation's state in registers.
#[inline(always)]
fn for_each_block(msg: &[u8], mut block: impl FnMut(&[u8; 64])) {
    for input in msg.as_chunks::<64>().0 {
        block(input);
    }
    let (tail, total) = padded_tail(msg);
    for input in tail[..total].as_chunks::<64>().0 {
        block(input);
    }
}

/// The tail (leftover bytes after the last full block) plus padding — 0x80,
/// zeros, then the 64-bit big-endian bit length — and its length: one block,
/// or two when the leftover leaves no room for the length.
#[inline]
fn padded_tail(msg: &[u8]) -> ([u8; 128], usize) {
    let rem = &msg[msg.len() & !63..];
    let mut tail = [0u8; 128];
    tail[..rem.len()].copy_from_slice(rem);
    tail[rem.len()] = 0x80;
    let total = if rem.len() >= 56 { 128 } else { 64 };
    let bitlen = (msg.len() as u64).wrapping_mul(8);
    tail[total - 8..total].copy_from_slice(&bitlen.to_be_bytes());
    (tail, total)
}

#[inline]
fn digest_bytes(h: &[u32; 8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (i, v) in h.iter().enumerate() {
        out[i * 4..i * 4 + 4].copy_from_slice(&v.to_be_bytes());
    }
    out
}

/// SHA-256 digest of `msg`, using x86 SHA-NI or the ARMv8 crypto extensions
/// when the host has them.
pub fn sha256(msg: &[u8]) -> [u8; 32] {
    #[cfg(any(target_arch = "x86_64", target_arch = "x86"))]
    {
        if bald_x86_features::has_sha256() {
            // SAFETY: the required features are all confirmed present above.
            return unsafe { sha256_shani([msg]) }[0];
        }
    }
    #[cfg(target_arch = "aarch64")]
    {
        if std::arch::is_aarch64_feature_detected!("sha2") {
            // SAFETY: the `sha2` feature is confirmed present above.
            return unsafe { sha256_arm([msg]) }[0];
        }
    }
    sha256_scalar(msg)
}

/// `sha256` of each message. Two of one length are hashed together where that
/// is faster.
pub fn sha256_pair(msgs: [&[u8]; 2]) -> [[u8; 32]; 2] {
    #[cfg(any(target_arch = "x86_64", target_arch = "x86"))]
    {
        if msgs[0].len() == msgs[1].len() && bald_x86_features::has_sha256() {
            // SAFETY: the required features are all confirmed present above.
            return unsafe { sha256_shani(msgs) };
        }
    }
    #[cfg(target_arch = "aarch64")]
    {
        if msgs[0].len() == msgs[1].len() && std::arch::is_aarch64_feature_detected!("sha2") {
            // SAFETY: the `sha2` feature is confirmed present above.
            return unsafe { sha256_arm(msgs) };
        }
    }
    msgs.map(sha256)
}

/// SHA-256 of `N` messages of one length via the Intel SHA extensions, their
/// blocks interleaved. `sha256rnds2` performs two rounds,
/// `sha256msg1`/`sha256msg2` build the message schedule; state is held in the
/// {a,b,e,f} / {c,d,g,h} lane layout those instructions expect. The 16 round
/// groups follow the standard SHA-NI schedule (msg1 in groups 1..=12, msg2 in
/// groups 3..=14). The rounds of one message each wait for the last: on Zen 4,
/// two together hash 1.7 times as fast. Padding matches the scalar path.
#[cfg(any(target_arch = "x86_64", target_arch = "x86"))]
#[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
fn sha256_shani<const N: usize>(msgs: [&[u8]; N]) -> [[u8; 32]; N] {
    #[cfg(target_arch = "x86")]
    use std::arch::x86::{__m128i, _mm_add_epi32, _mm_sha256msg1_epu32, _mm_sha256msg2_epu32, _mm_sha256rnds2_epu32};
    #[cfg(target_arch = "x86_64")]
    use std::arch::x86_64::{
        __m128i, _mm_add_epi32, _mm_sha256msg1_epu32, _mm_sha256msg2_epu32, _mm_sha256rnds2_epu32,
    };

    // The round instructions expect ABEF and CDGH, with A and C in the high lanes.
    let k: [__m128i; 16] = bytemuck::cast(K);
    let [a, b, c, d, e, f, g, h] = H0;
    let abef: __m128i = bytemuck::cast([f, e, b, a]);
    let cdgh: __m128i = bytemuck::cast([h, g, d, c]);
    let whole = msgs.map(|msg| msg.as_chunks::<64>().0);
    let tails = msgs.map(padded_tail);
    let whole_count = whole.iter().map(|blocks| blocks.len()).min().unwrap_or(0);
    let tail_count = tails.iter().map(|&(_, total)| total / 64).min().unwrap_or(0);
    let mut state0 = [abef; N];
    let mut state1 = [cdgh; N];
    for index in 0..whole_count + tail_count {
        let (save0, save1) = (state0, state1);
        let mut m = [[abef; 4]; N];
        for lane in 0..N {
            let block = match whole[lane].get(index) {
                Some(block) => block,
                None => &tails[lane].0.as_chunks::<64>().0[index - whole_count],
            };
            // Decode four big-endian words per vector. LLVM combines each group into one PSHUFB.
            let groups: [[[u8; 4]; 4]; 4] = bytemuck::cast(*block);
            m[lane] = groups.map(|words| bytemuck::cast(words.map(u32::from_be_bytes)));
        }
        // Expand the fixed schedule so lane indices and scheduling guards are
        // constants. A runtime group loop spills the rolling message vectors
        // and tests the schedule ranges for every four rounds of every block.
        macro_rules! schedule {
            (msg1, $c:expr, $m:expr) => {{
                let prev = ($c + 3) & 3;
                $m[prev] = _mm_sha256msg1_epu32($m[prev], $m[$c]);
            }};
            (msg2, $c:expr, $m:expr) => {{
                let prev = ($c + 3) & 3;
                let nxt = ($c + 1) & 3;
                // Continue the four-word window one word into the previous group.
                let [_, w1, w2, w3]: [u32; 4] = bytemuck::cast($m[prev]);
                let [w4, ..]: [u32; 4] = bytemuck::cast($m[$c]);
                let t = bytemuck::cast([w1, w2, w3, w4]);
                $m[nxt] = _mm_add_epi32($m[nxt], t);
                $m[nxt] = _mm_sha256msg2_epu32($m[nxt], $m[$c]);
            }};
            (none, $c:expr, $m:expr) => {};
        }
        macro_rules! group {
            ($g:literal, $msg2:ident, $msg1:ident) => {{
                let c = $g & 3;
                for lane in 0..N {
                    let msg = _mm_add_epi32(m[lane][c], k[$g]);
                    state1[lane] = _mm_sha256rnds2_epu32(state1[lane], state0[lane], msg);
                    schedule!($msg2, c, m[lane]);
                    // SHA256RNDS2 reads only the low pair. Move the upper words there.
                    let [w0, _, w2, w3]: [u32; 4] = bytemuck::cast(msg);
                    let msg = bytemuck::cast([w2, w3, w0, w0]);
                    state0[lane] = _mm_sha256rnds2_epu32(state0[lane], state1[lane], msg);
                    schedule!($msg1, c, m[lane]);
                }
            }};
        }
        group!(0, none, none);
        group!(1, none, msg1);
        group!(2, none, msg1);
        group!(3, msg2, msg1);
        group!(4, msg2, msg1);
        group!(5, msg2, msg1);
        group!(6, msg2, msg1);
        group!(7, msg2, msg1);
        group!(8, msg2, msg1);
        group!(9, msg2, msg1);
        group!(10, msg2, msg1);
        group!(11, msg2, msg1);
        group!(12, msg2, msg1);
        group!(13, msg2, none);
        group!(14, msg2, none);
        group!(15, none, none);
        for lane in 0..N {
            state0[lane] = _mm_add_epi32(state0[lane], save0[lane]);
            state1[lane] = _mm_add_epi32(state1[lane], save1[lane]);
        }
    }
    std::array::from_fn(|lane| {
        let [f, e, b, a]: [u32; 4] = bytemuck::cast(state0[lane]);
        let [h, g, d, c]: [u32; 4] = bytemuck::cast(state1[lane]);
        digest_bytes(&[a, b, c, d, e, f, g, h])
    })
}

/// SHA-256 of `N` messages of one length via the ARMv8 crypto extensions,
/// their blocks interleaved. `sha256h`/`sha256h2` advance a state four rounds
/// at a time; `sha256su0`/`sha256su1` build the message schedule. The rounds
/// of one message each wait for the last, so one message leaves the unit idle
/// half the time: on an Apple M4, two together hash 1.5 times as fast.
/// State is `{a,b,c,d}` / `{e,f,g,h}` directly. Groups 0..12 schedule the next
/// words; the last four just run the rounds. Padding matches the scalar path.
#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "sha2,neon")]
fn sha256_arm<const N: usize>(msgs: [&[u8]; N]) -> [[u8; 32]; N] {
    use std::arch::aarch64::{
        uint8x16_t, uint32x4_t, vaddq_u32, vreinterpretq_u32_u8, vrev32q_u8, vsha256h2q_u32, vsha256hq_u32,
        vsha256su0q_u32, vsha256su1q_u32,
    };

    let [abcd, efgh]: [uint32x4_t; 2] = bytemuck::cast(H0);
    let k: [uint32x4_t; 16] = bytemuck::cast(K);
    let whole = msgs.map(|msg| msg.as_chunks::<64>().0);
    let tails = msgs.map(padded_tail);
    let whole_count = whole.iter().map(|blocks| blocks.len()).min().unwrap_or(0);
    let tail_count = tails.iter().map(|&(_, total)| total / 64).min().unwrap_or(0);
    let mut state0 = [abcd; N];
    let mut state1 = [efgh; N];
    // One loop with everything in it: states a closure captures stay in
    // memory, which halves the speed.
    for index in 0..whole_count + tail_count {
        let (save0, save1) = (state0, state1);
        let mut m = [[abcd; 4]; N];
        for lane in 0..N {
            let block = match whole[lane].get(index) {
                Some(block) => block,
                None => &tails[lane].0.as_chunks::<64>().0[index - whole_count],
            };
            let words: [uint8x16_t; 4] = bytemuck::cast(*block);
            for (m, words) in m[lane].iter_mut().zip(words) {
                *m = vreinterpretq_u32_u8(vrev32q_u8(words));
            }
        }
        // Constant group numbers leave no index or range to test at run time.
        macro_rules! group {
            ($g:literal) => {
                for lane in 0..N {
                    const C: usize = $g & 3;
                    let m = &mut m[lane];
                    let t = vaddq_u32(m[C], k[$g]);
                    if $g < 12 {
                        m[C] = vsha256su1q_u32(vsha256su0q_u32(m[C], m[(C + 1) & 3]), m[(C + 2) & 3], m[(C + 3) & 3]);
                    }
                    let abcd = state0[lane];
                    state0[lane] = vsha256hq_u32(abcd, state1[lane], t);
                    state1[lane] = vsha256h2q_u32(state1[lane], abcd, t);
                }
            };
        }
        group!(0);
        group!(1);
        group!(2);
        group!(3);
        group!(4);
        group!(5);
        group!(6);
        group!(7);
        group!(8);
        group!(9);
        group!(10);
        group!(11);
        group!(12);
        group!(13);
        group!(14);
        group!(15);
        for lane in 0..N {
            state0[lane] = vaddq_u32(state0[lane], save0[lane]);
            state1[lane] = vaddq_u32(state1[lane], save1[lane]);
        }
    }
    std::array::from_fn(|lane| digest_bytes(&bytemuck::cast([state0[lane], state1[lane]])))
}

/// Lowercase hex for a digest or a prefix of one.
pub fn hex(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut result = String::with_capacity(bytes.len() * 2);
    for &byte in bytes {
        result.push(char::from(DIGITS[usize::from(byte >> 4)]));
        result.push(char::from(DIGITS[usize::from(byte & 15)]));
    }
    result
}

pub fn sha256_hex(bytes: &[u8]) -> String {
    hex(&sha256(bytes))
}

#[cfg(test)]
mod tests {
    use super::{hex, sha256, sha256_hex, sha256_pair, sha256_scalar};

    #[test]
    fn known_vectors() {
        assert_eq!(hex(&sha256(b"")), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
        assert_eq!(sha256_hex(b"abc"), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
        assert_eq!(
            hex(&sha256(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
    }

    #[test]
    fn multi_block() {
        // 1,000,000 'a' → known digest, exercises many blocks.
        let a = vec![b'a'; 1_000_000];
        assert_eq!(hex(&sha256(&a)), "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0");
    }

    // The scalar fallback must match the known vectors independently of which
    // path `sha256` dispatches to on the test host.
    #[test]
    fn scalar_known_vectors() {
        assert_eq!(hex(&sha256_scalar(b"")), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
        assert_eq!(hex(&sha256_scalar(b"abc")), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
    }

    // Whichever path `sha256` picks must agree with the scalar reference at
    // every length, exercising all one/two-block padding boundaries.
    #[test]
    fn dispatch_matches_scalar() {
        for n in 0..=200usize {
            let msg: Vec<u8> = (0..n).map(|i| (i as u8).wrapping_mul(31).wrapping_add(7)).collect();
            assert_eq!(sha256(&msg), sha256_scalar(&msg), "mismatch at len {n}");
        }
    }

    #[test]
    fn multi_block_dispatch_matches_scalar_for_unaligned_pages() {
        let lengths: Vec<_> = (0..=1024).chain([4095, 4096, 4097, 8191, 8192, 8193, 16_384]).collect();
        let bytes: Vec<_> = (0..16_400).map(|i| (i * 73 + i / 64 + 19) as u8).collect();
        for length in lengths {
            for offset in 0..16 {
                let msg = &bytes[offset..offset + length];
                assert_eq!(sha256(msg), sha256_scalar(msg), "len {length}, offset {offset}");
            }
        }
    }

    #[test]
    fn pairs_match_single_messages() {
        let bytes: Vec<_> = (0..9000).map(|i| (i * 73 + i / 64 + 19) as u8).collect();
        for length in (0..=200).chain([4095, 4096, 4097]) {
            for other in [length, length + 1, length + 64] {
                let pair = [&bytes[3..3 + length], &bytes[4500..4500 + other]];
                assert_eq!(sha256_pair(pair), pair.map(sha256_scalar), "lengths {length} and {other}");
            }
        }
    }

    // `cargo test -p bald-sha256 --release throughput -- --ignored --nocapture`
    #[test]
    #[ignore = "component performance measurement"]
    fn throughput() {
        use std::time::Instant;
        let buf = vec![0x61u8; 16 << 20];
        for _ in 0..2 {
            std::hint::black_box(sha256(&buf));
            std::hint::black_box(sha256_scalar(&buf));
        }
        let bench = |f: fn(&[u8]) -> [u8; 32]| {
            let t = Instant::now();
            let mut acc = 0u8;
            for _ in 0..20 {
                acc ^= f(&buf)[0];
            }
            std::hint::black_box(acc);
            (16.0 * 20.0) / t.elapsed().as_secs_f64()
        };
        println!("dispatch (SHA-NI): {:.0} MiB/s", bench(sha256));
        println!("scalar:            {:.0} MiB/s", bench(sha256_scalar));
    }
}
