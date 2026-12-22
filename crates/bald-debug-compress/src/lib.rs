//! Parallel, deterministic compression for `--compress-debug-sections`.
//!
//! Sections are cut into fixed 256 KiB shards and each shard is compressed
//! on its own worker, as lld and Mold do with 1 MiB shards. Fixed boundaries
//! keep the output identical from run to run and at any thread count.
//!
//! - zlib: each shard is raw deflate ending in a sync flush (the last one
//!   finishes the stream), so the shards concatenate into one deflate
//!   stream inside one zlib header; the Adler-32 trailer combines the
//!   shards' checksums.
//! - zstd: each shard is an independent frame. Final DWARF sections up
//!   to 2 MiB use a single segment for readers such as GCC's libbacktrace.

pub mod reuse;
mod store;
mod stored;

use miniz_oxide::deflate::core::{
    CompressorOxide, TDEFLFlush, TDEFLStatus, compress_to_output, create_comp_flags_from_zip_params,
};
use rayon::prelude::*;

/// lld and Mold use 1 MiB. A quarter of that compresses as fast and as small
/// (the deflate window is 32 KiB), and a section of a few megabytes then
/// still spreads over several workers.
const SHARD: usize = 256 << 10;

/// The zlib level every link compresses at: `Z_BEST_SPEED`, as in ld.lld and
/// Mold. GNU ld uses zlib's default level 6, which on Rust's
/// librustc_driver.so took four times as long for 0.2% smaller output; the
/// level is no part of what the output means, so GNU mode does not copy it.
pub const ZLIB_LEVEL: u8 = 1;

/// A zlib stream (RFC 1950) of `data` at deflate `level`.
pub fn zlib(par: &bald_par::Par, data: &[u8], level: u8) -> Vec<u8> {
    if data.len() <= SHARD {
        let capacity = if level == 0 { stored::finished_size(data.len()) } else { data.len() / 2 + 64 };
        let mut out = Vec::with_capacity(capacity + 6);
        out.extend_from_slice(&zlib_header(level));
        if data.is_empty() && level != 0 {
            // Final fixed-Huffman block containing only end-of-block (256).
            out.extend_from_slice(&[3, 0]);
        } else {
            raw_deflate_into(data, level, true, &mut out);
        }
        out.extend_from_slice(&adler2::adler32_slice(data).to_be_bytes());
        out.shrink_to_fit();
        return out;
    }
    zlib_parts(par, data, level).concat()
}

// A multi-shard stream can go straight from the workers to the final image.
// Include the wrapper in the first and last shards.
fn zlib_parts(par: &bald_par::Par, data: &[u8], level: u8) -> Vec<Vec<u8>> {
    debug_assert!(data.len() > SHARD);
    let count = data.len().div_ceil(SHARD);
    let pieces: Vec<_> = par
        .chunks(data, SHARD)
        .enumerate()
        .map(|(i, shard)| {
            let mut part = Vec::with_capacity(shard.len() / 2 + 70);
            if i == 0 {
                part.extend_from_slice(&zlib_header(level));
            }
            raw_deflate_into(shard, level, i + 1 == count, &mut part);
            (part, adler2::adler32_slice(shard))
        })
        .collect();
    let mut adler = 1u32;
    let mut parts = Vec::with_capacity(count);
    for ((part, shard_adler), shard) in pieces.into_iter().zip(data.chunks(SHARD)) {
        adler = adler32_combine(adler, shard_adler, shard.len());
        parts.push(part);
    }
    parts.last_mut().unwrap().extend_from_slice(&adler.to_be_bytes());
    parts
}

/// A zstd stream of `data` with one checksummed frame per shard.
pub fn zstd(par: &bald_par::Par, data: &[u8]) -> Vec<u8> {
    // A single frame already owns the final stream. Return its allocation
    // directly instead of scheduling shards and copying it through concat.
    if data.len() <= SHARD {
        let mut frame = compress_frame(data);
        // Match concat's exact retained capacity without a second buffer.
        frame.shrink_to_fit();
        return frame;
    }
    zstd_parts(par, data).concat()
}

fn zstd_parts(par: &bald_par::Par, data: &[u8]) -> Vec<Vec<u8>> {
    par.chunks(data, SHARD).map(compress_frame).collect()
}

fn compress_frame(shard: &[u8]) -> Vec<u8> {
    if shard.is_empty() {
        // The encoder's empty frame, including its content checksum. Avoid
        // initializing a full compressor when there are no input bytes.
        return vec![40, 181, 47, 253, 4, 56, 1, 0, 0, 153, 233, 216, 81];
    }
    #[cfg(feature = "native-zstd")]
    if shard.len() >= 128 << 10 {
        // Keep the frame header recognized by bald-input-decompress for
        // parallel decoding. On shorter tails libzstd can shrink the window
        // below 128 KiB, so those still use ruzstd.
        return native_frame(shard, false);
    }
    ruzstd::encoding::compress_to_vec(shard, ruzstd::encoding::CompressionLevel::Fastest)
}

// GNU ld 2.47 writes a single segment through 2 MiB. Its larger
// frames have an explicit window and fall outside libbacktrace's subset.
const SEGMENT_LOG: u32 = 21;

#[cfg(feature = "native-zstd")]
fn native_frame(data: &[u8], single: bool) -> Vec<u8> {
    use zstd_safe::CParameter;
    let mut ctx = zstd_safe::CCtx::create();
    for setting in [
        CParameter::CompressionLevel(1),
        CParameter::WindowLog(if single { SEGMENT_LOG } else { 17 }),
        CParameter::ContentSizeFlag(single),
        CParameter::ChecksumFlag(true),
    ] {
        ctx.set_parameter(setting).expect("zstd frame parameter");
    }
    let mut out = Vec::with_capacity(zstd_safe::compress_bound(data.len()));
    ctx.compress2(&mut out, data).expect("zstd frame within compress_bound");
    out
}

#[cfg(feature = "native-zstd")]
fn single_segment(data: &[u8]) -> Vec<u8> {
    native_frame(data, true)
}

#[cfg(not(feature = "native-zstd"))]
fn single_segment(data: &[u8]) -> Vec<u8> {
    // ruzstd streams to an unknown length. Replace its window byte with
    // the content size. Leave room up front so the blocks never move.
    let len = data.len();
    let (descriptor, width, size) = match len {
        0..=255 => (0x24, 1, len as u32),
        256..=65_791 => (0x64, 2, len as u32 - 256),
        _ => (0xa4, 4, len as u32),
    };
    let mut out = vec![0; width - 1];
    ruzstd::encoding::compress(data, &mut out, ruzstd::encoding::CompressionLevel::Fastest);
    assert!(out[width - 1..].starts_with(b"\x28\xb5\x2f\xfd\x04\x38"));
    out[..5].copy_from_slice(&[0x28, 0xb5, 0x2f, 0xfd, descriptor]);
    out[5..5 + width].copy_from_slice(&size.to_le_bytes()[..width]);
    out
}

/// Raw deflate of one shard: a sync flush leaves it byte-aligned with no
/// final block, so the next shard's blocks may follow it directly.
fn raw_deflate_into(shard: &[u8], level: u8, finish: bool, out: &mut Vec<u8>) {
    if level == 0 {
        stored::encode_into(shard, finish, out);
        return;
    }
    let flags = create_comp_flags_from_zip_params(level.into(), -15, 0);
    let mut compressor = CompressorOxide::new(flags);
    let flush = if finish { TDEFLFlush::Finish } else { TDEFLFlush::Sync };
    let (status, consumed) = compress_to_output(&mut compressor, shard, flush, |bytes| {
        out.extend_from_slice(bytes);
        true
    });
    debug_assert_eq!(consumed, shard.len());
    debug_assert!(matches!(status, TDEFLStatus::Okay | TDEFLStatus::Done));
}

/// CMF 0x78 (deflate, 32 KiB window) and an FLG whose FLEVEL matches zlib's
/// mapping of `level`, padded so the pair is a multiple of 31.
fn zlib_header(level: u8) -> [u8; 2] {
    let flevel: u16 = match level {
        0 | 1 => 0,
        2..=5 => 1,
        6 => 2,
        _ => 3,
    };
    let cmf = 0x78u16;
    let flg = flevel << 6;
    let flg = flg + (31 - (cmf << 8 | flg) % 31) % 31;
    [cmf as u8, flg as u8]
}

/// zlib's `adler32_combine`: the checksum of A followed by B from the
/// checksums of A and B and B's length.
fn adler32_combine(first: u32, second: u32, second_len: usize) -> u32 {
    const BASE: u64 = 65521;
    let rem = second_len as u64 % BASE;
    let mut sum1 = u64::from(first & 0xffff);
    let mut sum2 = rem * sum1 % BASE;
    sum1 += u64::from(second & 0xffff) + BASE - 1;
    sum2 += u64::from(first >> 16) + u64::from(second >> 16) + BASE - rem;
    if sum1 >= BASE {
        sum1 -= BASE;
    }
    if sum1 >= BASE {
        sum1 -= BASE;
    }
    if sum2 >= BASE << 1 {
        sum2 -= BASE << 1;
    }
    if sum2 >= BASE {
        sum2 -= BASE;
    }
    (sum1 | sum2 << 16) as u32
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample(len: usize) -> Vec<u8> {
        // Compressible but not trivial: repeated words with a counter.
        let mut out = Vec::with_capacity(len);
        let mut i = 0u32;
        while out.len() < len {
            out.extend_from_slice(format!("debug_info entry {} ", i % 977).as_bytes());
            i += 1;
        }
        out.truncate(len);
        out
    }

    #[test]
    fn zlib_round_trips_across_shards() {
        for len in [0, 1, 1000, SHARD, SHARD + 1, 3 * SHARD + 12345] {
            let data = sample(len);
            let stream = bald_test_support_par::par(|par| zlib(par, &data, 6));
            assert_eq!(&stream[..2], &[0x78, 0x9c]);
            let decoded =
                miniz_oxide::inflate::decompress_to_vec_zlib(&stream).unwrap_or_else(|e| panic!("len {len}: {e:?}"));
            assert_eq!(decoded, data, "len {len}");
        }
    }

    #[test]
    fn zstd_round_trips_across_frames() {
        use std::io::Read as _;
        for len in [0, 1, 1000, SHARD - 1, SHARD, SHARD + 1, 2 * SHARD + 7] {
            let data = sample(len);
            let stream = bald_test_support_par::par(|par| zstd(par, &data));
            let expected = if data.is_empty() {
                compress_frame(&data)
            } else {
                data.chunks(SHARD).map(compress_frame).collect::<Vec<_>>().concat()
            };
            assert_eq!(stream, expected, "len {len}");
            let mut source = &stream[..];
            let mut decoded = Vec::new();
            while !source.is_empty() {
                let mut frame = ruzstd::decoding::StreamingDecoder::new(&mut source).unwrap();
                frame.read_to_end(&mut decoded).unwrap();
            }
            assert_eq!(decoded, data, "len {len}");
        }
    }

    #[test]
    fn adler_combine_matches_whole_checksum() {
        let data = sample(3 * SHARD + 99);
        let (a, b) = data.split_at(SHARD + 5);
        let combined = adler32_combine(adler2::adler32_slice(a), adler2::adler32_slice(b), b.len());
        assert_eq!(combined, adler2::adler32_slice(&data));
    }

    #[test]
    fn output_is_deterministic() {
        let data = sample(2 * SHARD + 3);
        assert_eq!(
            bald_test_support_par::par(|par| zlib(par, &data, 6)),
            bald_test_support_par::par(|par| zlib(par, &data, 6))
        );
        assert_eq!(
            bald_test_support_par::par(|par| zstd(par, &data)),
            bald_test_support_par::par(|par| zstd(par, &data))
        );
    }
}

#[cfg(kani)]
mod proofs;
