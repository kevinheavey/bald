//! Scalar specification of Bald's content ID. Unlike the style names,
//! fast, md5, sha1 and tree request prefixes of one Bald-specific digest.
//! Each lane sees every eighth block in one MiB, with a zero-padded tail.

const PI: [u64; 3] = [0x243f_6a88_85a3_08d3, 0x1319_8a2e_0370_7344, 0xa409_3822_299f_31d0];
const STEP: u64 = 0x9e37_79b9_7f4a_7c15;
const A: u64 = 0xbf58_476d_1ce4_e5b9;
const B: u64 = 0x94d0_49bb_1331_11eb;

fn mix(word: u64) -> u64 {
    let a = (word ^ (word >> 30)).wrapping_mul(A);
    let b = (a ^ (a >> 27)).wrapping_mul(B);
    b ^ (b >> 31)
}

// Polynomial product modulo x^8+x^4+x^3+x+1, as in FIPS 197.
fn product(mut a: u8, mut b: u8) -> u8 {
    let mut result = 0;
    while b != 0 {
        if b & 1 != 0 {
            result ^= a;
        }
        a = (a << 1) ^ if a >= 128 { 0x1b } else { 0 };
        b >>= 1;
    }
    result
}

fn substitute(index: usize) -> u8 {
    // Seven square-and-multiply steps give x^127. Square once more for
    // the field inverse (or zero), then apply the AES affine transform.
    let mut power = 1;
    for _ in 0..7 {
        power = product(product(power, power), index as u8);
    }
    let x = product(power, power);
    (0..5).fold(0x63, |byte, bits| byte ^ x.rotate_left(bits))
}

// A substituted byte's contribution to one MixColumns output. Its
// coefficients [2,1,1,3] rotate by one row per successive input row.
fn column(index: usize) -> u32 {
    let x = substitute(index);
    u32::from_le_bytes([product(x, 2), x, x, product(x, 3)])
}

fn round(state: [u8; 16], key: &[u8], table: &[u32; 256]) -> [u8; 16] {
    let mut out = [0; 16];
    out[..key.len()].copy_from_slice(key);
    for (col, word) in out.as_chunks_mut::<4>().0.iter_mut().enumerate() {
        // ShiftRows chooses one byte from each column before mixing.
        let [a, b, c, d] = [0, 5, 10, 15].map(|i| table[state[(4 * col + i) % 16] as usize]);
        *word =
            (u32::from_le_bytes(*word) ^ a ^ b.rotate_left(8) ^ c.rotate_left(16) ^ d.rotate_left(24)).to_le_bytes();
    }
    out
}

pub(super) fn digest(data: &[u8], descriptor: std::ops::Range<usize>) -> [u8; 20] {
    let table = std::array::from_fn(column);
    let mut acc = PI;
    const CHUNK: usize = 1 << 20;
    for (number, chunk) in data.chunks(CHUNK).enumerate() {
        // Only a chunk intersecting the descriptor needs a temporary
        // copy. A descriptor can cross the boundary between two chunks.
        let mut chunk = std::borrow::Cow::Borrowed(chunk);
        let start = descriptor.start.saturating_sub(number * CHUNK);
        let end = descriptor.end.saturating_sub(number * CHUNK).min(chunk.len());
        if start < end {
            chunk.to_mut()[start..end].fill(0);
        }
        let seed = STEP.wrapping_mul(number as u64);
        for lane in 0..8u32 {
            let lo = PI[0] ^ A.wrapping_mul(lane.into()) ^ seed.rotate_left(7 * lane);
            let hi = PI[1] ^ B.wrapping_mul(lane.into()) ^ seed.rotate_right(9 * lane);
            let start = ((u128::from(hi) << 64) | u128::from(lo)).to_le_bytes();
            let blocks = chunk.chunks(16).skip(lane as usize).step_by(8);
            let value = u128::from_le_bytes(blocks.fold(start, |state, key| round(state, key, &table)));
            let tag = STEP.wrapping_mul(lane.into()) ^ ((number as u64) << 32);
            let halves = [value as u64 ^ tag, (value >> 64) as u64 ^ tag.rotate_left(29)];
            for (i, half) in halves.into_iter().enumerate() {
                let slot = &mut acc[(lane as usize + i) % 3];
                *slot = (*slot ^ mix(half)).wrapping_mul(0x100_0000_01b3).rotate_left([17, 23][i]);
            }
        }
    }
    let salt = data.len() as u64 ^ acc[0] ^ acc[1].rotate_left(21) ^ acc[2].rotate_left(43);
    let words = [0, 1, 2].map(|i| mix(acc[i] ^ salt.rotate_left(19 * i as u32)).to_le_bytes());
    std::array::from_fn(|i| words[i / 8][i % 8])
}

#[test]
fn first_round_from_fips_197_aes128_example() {
    let state = 0x00102030405060708090a0b0c0d0e0f0u128;
    let key = 0xd6aa74fdd2af72fadaa678f1d6ab76feu128;
    let expected = 0x89d810e8855ace682d1843d8cb128fe4u128;
    let result = round(state.to_be_bytes(), &key.to_be_bytes(), &std::array::from_fn(column));
    assert_eq!(u128::from_be_bytes(result), expected);
}

#[test]
fn lane_and_chunk_boundaries() {
    // Independent AES-NI vectors. The one-byte spill starts a new chunk,
    // with its own lane seeds and a final partially populated key.
    let bytes = (0..=1_048_576).map(|i| (17 * i + (i >> 5) + 19) as u8).collect::<Vec<_>>();
    for (n, hex) in [
        (0, "32a65decde2ca5699fba3ccceba7cc2b95219ecf"),
        (15, "502b1fc14f5840e4352442dd300a2fe2fbadad65"),
        (16, "1bc2470c7a9b8f61cfeae8872c818b99b3f99044"),
        (17, "ee6f77cce1c70fa4a0d35f3d7064fdf3231b02bb"),
        (127, "a7553d92c7c2d7e9c30d8aa0c57aeadebbdea11e"),
        (128, "d55f1597593f402d7ed62cd3fd099ae681709dd1"),
        (129, "c41d0c7142fe3fbe8dabd99f5ccd4c37dd4c5b58"),
        (1_048_577, "e09a62c4081a307bc76e10b095bc501d432f8c5d"),
    ] {
        let expected = std::array::from_fn(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap());
        assert_eq!(digest(&bytes[..n], 0..0), expected, "{n} bytes");
    }
}

#[test]
fn each_input_row_agrees_with_the_fips_mix_columns_matrix() {
    // All four rotations, all 256 field elements. Every other term in
    // the column is combined solely by XOR.
    let matrix = [[2, 3, 1, 1], [1, 2, 3, 1], [1, 1, 2, 3], [3, 1, 1, 2]];
    for index in 0..256 {
        let x = substitute(index);
        for row in 0..4 {
            let expected = matrix.map(|coefficients| product(x, coefficients[row]));
            assert_eq!(column(index).rotate_left(8 * row as u32).to_le_bytes(), expected);
        }
    }
}

#[test]
fn masking_across_a_chunk_boundary_preserves_both_neighbors() {
    let edge = 1 << 20;
    let descriptor = edge - 12..edge + 8;
    let mut image = vec![0x5a; edge + 9];
    let actual = digest(&image, descriptor.clone());
    image[descriptor.clone()].fill(0);
    assert_eq!(actual, digest(&image, 0..0));
    for at in [descriptor.start - 1, descriptor.end] {
        image[at] ^= 1;
        assert_ne!(actual, digest(&image, descriptor.clone()));
        image[at] ^= 1;
    }
}
