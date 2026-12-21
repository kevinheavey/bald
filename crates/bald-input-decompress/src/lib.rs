use bald_binary_read::endian::{ByteOrder, Le};
pub mod sections;

use anyhow::{Context, Result};
use bald_elf_abi::Shdr;
use bald_elf_types::{ELFCOMPRESS_ZLIB, ELFCOMPRESS_ZSTD, SHF_COMPRESSED, SHT_NOBITS};
use bald_error::implementation::{literal, message as msg};
use bald_input_storage::LinkStorage;

/// Decompress one section's raw file contents. Modern form: an Elf64_Chdr
/// (ch_type/ch_reserved/ch_size/ch_addralign) followed by a zlib or zstd
/// stream, or in a file widened from ELFCLASS32 (`elf32`) the Elf32_Chdr it
/// kept (ch_type/ch_size/ch_addralign, all 32-bit). Legacy .zdebug_* form:
/// "ZLIB" + big-endian u64 size + zlib stream.
pub fn decompress_section<'link>(
    storage: &'link LinkStorage,
    raw: &[u8],
    shdr: &Shdr,
    legacy_zdebug: bool,
    elf32: bool,
    lld: bool,
) -> Result<(&'link [u8], u64)> {
    let (stream, align) = compressed_stream(raw, shdr, legacy_zdebug, elf32, lld)?;
    Ok((storage.retain(stream.decode()?), align))
}

/// Logical size and alignment are available without reading the stream.
#[derive(Debug)]
struct Stream<'a> {
    ch_type: u32,
    size: u64,
    bytes: &'a [u8],
    lld: bool,
}

impl Stream<'_> {
    /// Apply the decoder's existing size limit before exposing geometry
    /// to layout, even when it never requests the underlying bytes.
    fn check_size(&self) -> Result<()> {
        if !self.lld && self.ch_type == ELFCOMPRESS_ZLIB {
            check_zlib_size(self.size, self.bytes)
        } else {
            check_size(self.size)
        }
    }

    /// Keep candidates for block or frame parallelism in expansion,
    /// where the decoder can use the current pool.
    fn can_overlap_layout(&self) -> bool {
        let ratio = match self.ch_type {
            ELFCOMPRESS_ZLIB if !self.bytes.starts_with(b"\x78\x01") => 8,
            ELFCOMPRESS_ZSTD if cfg!(feature = "native-zstd") && !self.bytes.starts_with(ZSTD_SHARD_HEADER) => {
                if self.size <= 128 << 20 { 16 } else { 8 }
            }
            _ => return false,
        };
        self.size <= (self.bytes.len() as u64).saturating_mul(ratio)
    }

    fn decode_eager(&self, par: &bald_par::Par) -> Result<Vec<u8>> {
        let sharded = match self.ch_type {
            ELFCOMPRESS_ZSTD => sharded_zstd(par, self.size, self.bytes),
            ELFCOMPRESS_ZLIB => sharded_zlib(par, self.size, self.bytes),
            _ => None,
        };
        sharded.map_or_else(|| self.decode(), Ok)
    }

    fn decode(&self) -> Result<Vec<u8>> {
        if !self.lld && self.ch_type == ELFCOMPRESS_ZLIB {
            inflate_zlib(self.size, self.bytes)
        } else {
            inflate(self.ch_type, self.size, self.bytes)
        }
    }
}

// Both debug encoders start an independent piece after this much input.
const SHARD: usize = 256 << 10;

fn shard_output_size(size: u64, compressed: usize, min_workers: usize) -> Option<usize> {
    if !(4 << 20..=1 << 32).contains(&size) || rayon::current_num_threads() < min_workers {
        return None;
    }
    let size = usize::try_from(size).ok()?;
    (size <= compressed.saturating_mul(8)).then_some(size)
}

const ZSTD_SHARD_HEADER: &[u8] = b"\x28\xb5\x2f\xfd\x04\x38";

/// Bald's parallel encoder emits one independent frame per 256 KiB,
/// each with no dictionary or content size, a 128 KiB window and a
/// checksum. Walk block sizes to find frame boundaries. Magic bytes
/// inside compressed blocks are ordinary payload.
fn zstd_frame_len(stream: &[u8]) -> Option<usize> {
    let mut rest = stream.strip_prefix(ZSTD_SHARD_HEADER)?;
    loop {
        let [a, b, c] = *rest.first_chunk::<3>()?;
        let header = u32::from_le_bytes([a, b, c, 0]);
        let len = match (header >> 1) & 3 {
            0 | 2 => (header >> 3) as usize,
            1 => 1,
            _ => return None,
        };
        rest = rest.get(3 + len..)?;
        if header & 1 != 0 {
            rest = rest.get(4..)?;
            return Some(stream.len() - rest.len());
        }
    }
}

/// Sizes are only a prediction. Require an exact decode of each frame.
/// Any other shape or error goes to the ordinary streaming decoder.
fn sharded_zstd(par: &bald_par::Par, size: u64, mut stream: &[u8]) -> Option<Vec<u8>> {
    use rayon::prelude::{IndexedParallelIterator as _, ParallelIterator as _};
    let size = shard_output_size(size, stream.len(), 2)?;
    let count = size.div_ceil(SHARD);
    let mut frames = Vec::with_capacity(count);
    for _ in 0..count {
        let (frame, tail) = stream.split_at(zstd_frame_len(stream)?);
        frames.push(frame);
        stream = tail;
    }
    if !stream.is_empty() {
        return None;
    }
    let mut out = vec![0u8; size];
    let valid = par.chunks_mut(&mut out, SHARD).zip(par.into_iter(frames)).all(|(bytes, frame)| {
        #[cfg(feature = "native-zstd")]
        if zstd_safe::decompress(&mut *bytes, frame).ok() == Some(bytes.len()) {
            return true;
        }
        ruzstd::decoding::FrameDecoder::new().decode_all(frame, bytes).ok() == Some(bytes.len())
    });
    valid.then_some(out)
}

/// Decode a raw deflate prefix ending exactly at a byte-aligned non-final
/// block boundary, or the rest of the stream. Each worker starts with an
/// empty dictionary. Any reference to earlier output rejects the split.
fn deflate_piece(mut bytes: &[u8], out: &mut [u8], last: bool) -> Option<u32> {
    use miniz_oxide::inflate::TINFLStatus;
    use miniz_oxide::inflate::core::{DecompressorOxide, decompress, inflate_flags};
    const FLAGS: u32 =
        inflate_flags::TINFL_FLAG_STOP_ON_BLOCK_BOUNDARY | inflate_flags::TINFL_FLAG_USING_NON_WRAPPING_OUTPUT_BUF;
    let mut dec = DecompressorOxide::default();
    let mut written = 0;
    loop {
        let (status, used, produced) = decompress(&mut dec, bytes, out, written, FLAGS);
        if used == 0 {
            return None;
        }
        bytes = &bytes[used..];
        written += produced;
        if status == TINFLStatus::BlockBoundary && !bytes.is_empty() {
            continue;
        }
        let complete = if last {
            status == TINFLStatus::Done && bytes.is_empty()
        } else {
            status == TINFLStatus::BlockBoundary && dec.block_boundary_state()?.num_bits == 0
        };
        if !complete {
            return None;
        }
        break;
    }
    (written == out.len()).then(|| zlib_rs::adler32::adler32(1, out))
}

/// Our parallel encoder sync-flushes the deflate stream every 256 KiB.
/// Treat the empty stored block marker as a hint only. Validate every
/// split with the decoder and check the whole member's trailer.
fn sharded_zlib(par: &bald_par::Par, size: u64, stream: &[u8]) -> Option<Vec<u8>> {
    use rayon::prelude::{IndexedParallelIterator as _, ParallelIterator as _};
    // At two workers, stopping at every block costs more than splitting saves.
    let size = shard_output_size(size, stream.len(), 4)?;
    let (mut raw, trailer) = stream.strip_prefix(b"\x78\x01")?.split_last_chunk::<4>()?;
    let count = size.div_ceil(SHARD);
    let mut pieces = Vec::with_capacity(count);
    let marker = memchr::memmem::Finder::new(b"\0\0\xff\xff");
    for _ in 1..count {
        let index = marker.find(&raw[..raw.len().min(2 * SHARD)])? + 4;
        let (piece, tail) = raw.split_at(index);
        pieces.push(piece);
        raw = tail;
    }
    if raw.len() > 2 * SHARD {
        return None;
    }
    pieces.push(raw);
    let mut out = vec![0u8; size];
    let sums: Option<Vec<_>> = par
        .chunks_mut(&mut out, SHARD)
        .zip(par.into_iter(pieces))
        .enumerate()
        .map(|(i, (bytes, piece))| deflate_piece(piece, bytes, i + 1 == count))
        .collect();
    let sum = sums?
        .into_iter()
        .zip(out.chunks(SHARD))
        .fold(1, |a, (b, chunk)| zlib_rs::adler32::adler32_combine(a, b, chunk.len() as u64));
    (sum == u32::from_be_bytes(*trailer)).then_some(out)
}

fn compressed_stream<'a>(
    raw: &'a [u8],
    shdr: &Shdr,
    legacy_zdebug: bool,
    elf32: bool,
    lld: bool,
) -> Result<(Stream<'a>, u64)> {
    if shdr.sh_type == SHT_NOBITS {
        return Err(literal("NOBITS sections cannot be compressed"));
    }
    let (ch_type, size, align, stream) = if shdr.sh_flags & SHF_COMPRESSED != 0 && elf32 {
        let header = bald_binary_read::FixedRecord::<12>::at(raw, 0).context("truncated compression header")?;
        (header.u32_le::<0>(), u64::from(header.u32_le::<4>()), u64::from(header.u32_le::<8>()), &raw[12..])
    } else if shdr.sh_flags & SHF_COMPRESSED != 0 {
        let header = bald_binary_read::FixedRecord::<24>::at(raw, 0).context("truncated compression header")?;
        // ch_reserved (bytes 4..8) is ignored, as LLD and GNU ld ignore it:
        // some producers leave it nonzero (gold PR 19060).
        (header.u32_le::<0>(), header.u64_le::<8>(), header.u64_le::<16>(), &raw[24..])
    } else {
        debug_assert!(legacy_zdebug);
        let Some(header) =
            bald_binary_read::FixedRecord::<12>::at(raw, 0).filter(|header| &header.bytes()[..4] == b"ZLIB")
        else {
            return Err(literal("legacy .zdebug section without ZLIB header"));
        };
        (ELFCOMPRESS_ZLIB, header.u64_be::<4>(), shdr.sh_addralign, &raw[12..])
    };
    if align > u64::from(u32::MAX) || (align != 0 && !align.is_power_of_two()) {
        return Err(msg(format!("invalid decompressed section alignment {align}")));
    }
    if !matches!(ch_type, ELFCOMPRESS_ZLIB | ELFCOMPRESS_ZSTD) {
        return Err(msg(format!("unknown compression type {ch_type}")));
    }
    Ok((Stream { ch_type, size, bytes: stream, lld }, align))
}

fn check_size(size: u64) -> Result<()> {
    if size > 1 << 32 {
        return Err(msg(format!("implausible decompressed size {size}")));
    }
    Ok(())
}

/// Decode highly compressed streams incrementally. Never reserve a large
/// destination based only on the ELF size or trust a frame to fill it.
#[cfg(feature = "native-zstd")]
fn streaming_zstd(len: usize, stream: &[u8]) -> Option<Vec<u8>> {
    use zstd_safe::{DCtx, DParameter, InBuffer, OutBuffer};

    let mut decoder = DCtx::try_create()?;
    decoder.init().ok()?;
    // Limit the native streaming window to 8 MiB even for a large declared size.
    decoder.set_parameter(DParameter::WindowLogMax(23)).ok()?;
    let mut input = InBuffer::around(stream);
    let mut out = Vec::<u8>::new();
    loop {
        let written = out.len();
        if written == out.capacity() && written < len {
            out.try_reserve_exact((len - written).min(written.max(128 << 10))).ok()?;
            if out.capacity() > len {
                return None;
            }
        }
        let start = input.pos;
        let remaining = decoder.decompress_stream(&mut OutBuffer::around_pos(&mut out, written), &mut input).ok()?;
        if remaining == 0 && input.pos == stream.len() {
            return (out.len() == len).then_some(out);
        }
        if input.pos == start && out.len() == written {
            return None;
        }
    }
}

/// Decode all frames into a bounded destination. Keep incremental growth for
/// high expansion ratios and the existing diagnostics on any decoder error.
#[cfg(feature = "native-zstd")]
fn native_zstd(size: u64, stream: &[u8]) -> Option<Vec<u8>> {
    let len = usize::try_from(size).ok()?;
    if len < 4096 {
        return None;
    }
    if len > stream.len().saturating_mul(8) {
        return if len >= 128 << 10 { streaming_zstd(len, stream) } else { None };
    }
    let mut out = Vec::with_capacity(len);
    (zstd_safe::decompress(&mut out, stream).ok()? == len).then_some(out)
}

/// Like [`inflate`], with independent blocks and frames decoded by the caller's pool.
pub fn inflate_in(par: &bald_par::Par, ch_type: u32, size: u64, bytes: &[u8]) -> Result<Vec<u8>> {
    Stream { ch_type, size, bytes, lld: true }.decode_eager(par)
}

/// Decompress an `ELFCOMPRESS_*` stream that must inflate to exactly `size`
/// bytes.
pub fn inflate(ch_type: u32, size: u64, stream: &[u8]) -> Result<Vec<u8>> {
    check_size(size)?;
    let bytes = match ch_type {
        ELFCOMPRESS_ZLIB => {
            // Keep incremental buffer growth for unusually high ratios. A
            // corrupt size alone must not trigger a multi-GiB allocation.
            if let Ok(len) = usize::try_from(size)
                && (FAST_ZLIB_MIN..=stream.len().saturating_mul(8)).contains(&len)
            {
                let mut out = vec![0; len];
                #[cfg(feature = "native-zlib")]
                if native_zlib(stream, &mut out) {
                    return Ok(out);
                }
                if let Some((_, written)) = fast_zlib_member(stream, &mut out)
                    && written == len
                {
                    return Ok(out);
                }
            }
            miniz_oxide::inflate::decompress_to_vec_zlib_with_limit(stream, size as usize)
                .map_err(|e| msg(format!("zlib: {e}")))?
        }
        ELFCOMPRESS_ZSTD => {
            if stream.is_empty() {
                return Err(literal("missing zstd frame"));
            }
            #[cfg(feature = "native-zstd")]
            if let Some(out) = native_zstd(size, stream) {
                return Ok(out);
            }
            // Large single frames can grow the streaming decoder's vector
            // several times. Let it decode into the exact destination when
            // the compressed size supports that allocation.
            if let Ok(len) = usize::try_from(size)
                && (4 << 20..=stream.len().saturating_mul(8)).contains(&len)
            {
                let mut out = vec![0; len];
                if ruzstd::decoding::FrameDecoder::new().decode_all(stream, &mut out).ok() == Some(len) {
                    return Ok(out);
                }
            }
            use std::io::Read;
            let mut out = Vec::new();
            // A stream may hold several frames (a parallel compressor writes
            // one per chunk); lld and binutils decode them all.
            let mut rest = stream;
            while !rest.is_empty() && out.len() as u64 <= size {
                if let Some(header) = rest.get(..8)
                    && Le::get_at::<u32>(header, 0) & !0xf == 0x184d2a50
                {
                    let length = Le::get_at::<u32>(header, 4) as usize;
                    rest = rest
                        .get(8..)
                        .and_then(|bytes| bytes.get(length..))
                        .context("truncated zstd skippable frame")?;
                    continue;
                }
                let dec = ruzstd::decoding::StreamingDecoder::new(&mut rest).map_err(|e| msg(format!("zstd: {e}")))?;
                // Stop one byte beyond the declared size. `read_to_end`
                // without this bound lets a malformed stream expand without
                // limit before the size-mismatch check below rejects it.
                dec.take(size + 1 - out.len() as u64).read_to_end(&mut out).map_err(|e| msg(format!("zstd: {e}")))?;
            }
            out
        }
        other => return Err(msg(format!("unknown compression type {other}"))),
    };
    if bytes.len() as u64 != size {
        return Err(msg(format!("decompressed size {} does not match header's {size}", bytes.len())));
    }
    Ok(bytes)
}

pub fn section_data<'link>(data: &'link [u8], sections: &[Shdr], idx: usize, name: &str) -> Result<&'link [u8]> {
    if idx >= sections.len() {
        return Err(msg(format!("{name}: section index {idx} out of range")));
    }
    let shdr = &sections[idx];
    if shdr.sh_type == SHT_NOBITS {
        return Ok(&[]);
    }
    bald_binary_read::slice_u64(data, shdr.sh_offset, shdr.sh_size)
        .with_context(|| format!("{name}: section {idx} data out of bounds"))
}

#[cfg(all(test, feature = "native-zstd"))]
mod native_zstd_tests {
    use super::{ELFCOMPRESS_ZSTD, inflate, native_zstd};
    use ruzstd::encoding::{CompressionLevel, compress_to_vec};

    #[test]
    fn native_zstd_requires_the_entire_stream_and_exact_size() {
        let large = vec![0; (256 << 10) + 1];
        let packed = compress_to_vec(large.as_slice(), CompressionLevel::Fastest);
        assert!(native_zstd(large.len() as u64, &packed).unwrap() == large);
        let data: Vec<_> = (0..2048u32).flat_map(|i| i.wrapping_mul(123_456_789).to_le_bytes()).collect();
        let frame = compress_to_vec(data.as_slice(), CompressionLevel::Fastest);
        let mut input = frame.clone();
        input.extend_from_slice(&[0x5a, 0x2a, 0x4d, 0x18, 3, 0, 0, 0, 1, 2, 3]);
        input.extend_from_slice(&frame);
        let size = (2 * data.len()) as u64;
        let expected = data.repeat(2);
        assert!(native_zstd(size, &input).unwrap() == expected);
        assert!(inflate(ELFCOMPRESS_ZSTD, size, &input).unwrap() == expected);
        for wrong in [size - 1, size + 1, 1 << 32] {
            assert!(native_zstd(wrong, &input).is_none());
        }
        input.pop();
        assert!(native_zstd(size, &input).is_none());
        assert!(inflate(ELFCOMPRESS_ZSTD, size, &input).is_err());
        assert!(
            native_zstd(size, &compress_to_vec(vec![0; size as usize].as_slice(), CompressionLevel::Fastest)).is_none()
        );
    }
}

fn check_zlib_size(size: u64, stream: &[u8]) -> Result<()> {
    // Deflate expands at most about 1032:1, so no stream fills more than
    // this: refuse a size it cannot reach before allocating it.
    if size > (stream.len() as u64).saturating_mul(1032).saturating_add(64) {
        return Err(literal("implausible decompressed size"));
    }
    Ok(())
}

const FAST_ZLIB_MIN: usize = 4096;

/// The native decoder returns the size of the first member, without its
/// input length. Accept it only if that member fills the entire section.
/// Otherwise the member loop still needs its input cursor for BFD.
#[cfg(feature = "native-zlib")]
fn native_zlib(stream: &[u8], out: &mut [u8]) -> bool {
    out.len() >= FAST_ZLIB_MIN && libdeflater::Decompressor::new().zlib_decompress(stream, out).ok() == Some(out.len())
}

// Use zlib-rs for substantial streams. Require a complete member, including
// the checksum. On any failure let miniz handle the original diagnostics.
fn fast_zlib_member(stream: &[u8], out: &mut [u8]) -> Option<(usize, usize)> {
    let mut decoder = zlib_rs::Inflate::new(true, 15);
    let status = decoder.decompress(stream, out, zlib_rs::InflateFlush::Finish).ok()?;
    (status == zlib_rs::Status::StreamEnd && decoder.total_in() != 0)
        .then(|| (decoder.total_in() as usize, decoder.total_out() as usize))
}

fn zlib_member(stream: &[u8], out: &mut [u8]) -> Result<(usize, usize)> {
    use miniz_oxide::inflate::TINFLStatus;
    use miniz_oxide::inflate::core::{DecompressorOxide, decompress, inflate_flags};
    if out.len() >= FAST_ZLIB_MIN
        && let Some(counts) = fast_zlib_member(stream, out)
    {
        return Ok(counts);
    }
    let mut state = DecompressorOxide::default();
    let (status, consumed, produced) = decompress(
        &mut state,
        stream,
        out,
        0,
        inflate_flags::TINFL_FLAG_PARSE_ZLIB_HEADER | inflate_flags::TINFL_FLAG_USING_NON_WRAPPING_OUTPUT_BUF,
    );
    if status != TINFLStatus::Done || consumed == 0 {
        return Err(literal("invalid or truncated zlib stream"));
    }
    Ok((consumed, produced))
}

/// BFD accepts a sequence of complete zlib members within one section.
fn inflate_zlib(size: u64, mut stream: &[u8]) -> Result<Vec<u8>> {
    check_zlib_size(size, stream)?;
    let mut out = vec![0; size as usize];
    #[cfg(feature = "native-zlib")]
    if native_zlib(stream, &mut out) {
        return Ok(out);
    }
    let mut written = 0;
    loop {
        let (consumed, produced) = zlib_member(stream, &mut out[written..])?;
        written += produced;
        stream = &stream[consumed..];
        if written == out.len() || stream.is_empty() {
            break;
        }
    }
    if written != out.len() {
        return Err(literal("decompressed size does not match header"));
    }
    Ok(out)
}

#[cfg(test)]
mod zlib_tests {
    #[cfg(feature = "native-zlib")]
    #[test]
    fn native_zlib_requires_one_complete_member_of_the_requested_size() {
        use super::{ELFCOMPRESS_ZLIB, inflate, inflate_zlib, native_zlib};
        let data: Vec<_> = (0..4096u32).flat_map(|i| i.wrapping_mul(123_456_789).to_le_bytes()).collect();
        let mut member = miniz_oxide::deflate::compress_to_vec_zlib(&data, 6);
        let mut buf = vec![0; data.len()];
        let size = data.len() as u64;
        assert!(native_zlib(&member, &mut buf));
        assert_eq!(buf, data);
        assert_eq!(inflate(ELFCOMPRESS_ZLIB, size, &member).unwrap(), data);
        assert_eq!(inflate_zlib(size, &member).unwrap(), data);
        for n in [data.len() - 1, data.len() + 1] {
            assert!(!native_zlib(&member, &mut vec![0; n]));
            assert!(inflate(ELFCOMPRESS_ZLIB, n as u64, &member).is_err());
            assert!(inflate_zlib(n as u64, &member).is_err());
        }

        // libdeflate stops at the first member. BFD must still consume
        // subsequent members if the first one did not fill the section.
        let both = member.repeat(2);
        assert!(!native_zlib(&both, &mut vec![0; 2 * data.len()]));
        assert_eq!(inflate_zlib(2 * size, &both).unwrap(), data.repeat(2));
        assert!(inflate(ELFCOMPRESS_ZLIB, 2 * size, &both).is_err());
        assert_eq!(inflate_zlib(size, &both).unwrap(), data);
        assert_eq!(inflate(ELFCOMPRESS_ZLIB, size, &both).unwrap(), data);

        *member.last_mut().unwrap() ^= 1;
        for bad in [&member[..], &member[..member.len() - 1]] {
            assert!(!native_zlib(bad, &mut buf));
            assert!(inflate_zlib(size, bad).is_err());
            assert!(inflate(ELFCOMPRESS_ZLIB, size, bad).is_err());
        }
    }

    #[test]
    fn bounded_complete_zlib_members() {
        let a = miniz_oxide::deflate::compress_to_vec_zlib(b"first", 6);
        let b = miniz_oxide::deflate::compress_to_vec_zlib(b"second", 6);
        let stream = [a, b].concat();
        assert_eq!(super::inflate_zlib(11, &stream).unwrap(), b"firstsecond");
        assert!(super::inflate_zlib(12, &stream).is_err());
        assert!(super::inflate_zlib(10, &stream).is_err());
        assert!(super::inflate_zlib(11, &stream[..stream.len() - 1]).is_err());
    }

    #[test]
    fn zlib_refuses_a_size_the_stream_cannot_reach_before_allocating() {
        // zlib output for "hello".
        let stream = [0x78, 0x9c, 0xcb, 0x48, 0xcd, 0xc9, 0xc9, 0x07, 0x00, 0x06, 0x2c, 0x02, 0x15];
        assert_eq!(super::inflate_zlib(5, &stream).unwrap(), b"hello");
        assert!(super::inflate_zlib(1 << 40, &stream).is_err());
    }
}

#[cfg(test)]
mod frame_tests {
    use super::{SHARD, Stream, sharded_zstd, zstd_frame_len};
    use bald_elf_types::ELFCOMPRESS_ZSTD;
    use ruzstd::encoding::{CompressionLevel, compress_to_vec};

    #[test]
    fn block_sizes_delimit_frames_even_with_embedded_magic() {
        let header = b"\x28\xb5\x2f\xfd\x04\x38";
        let mut frame = header.to_vec();
        // Raw block of six bytes containing the header, then an RLE
        // block of eight copies of a byte and the four checksum bytes.
        frame.extend_from_slice(&[6 << 3, 0, 0]);
        frame.extend_from_slice(header);
        frame.extend_from_slice(&[(8 << 3) | 3, 0, 0, 42, 0, 0, 0, 0]);
        assert_eq!(zstd_frame_len(&frame.repeat(2)), Some(frame.len()));
        for cut in 0..frame.len() {
            assert!(zstd_frame_len(&frame[..cut]).is_none());
        }
        frame[6] |= 6; // Reserved block type.
        assert!(zstd_frame_len(&frame).is_none());
    }

    #[test]
    fn eager_frames_require_the_expected_size_at_every_split() {
        let data: Vec<_> = (0..SHARD as u32 / 4).flat_map(|i| i.wrapping_mul(123_456_789).to_le_bytes()).collect();
        let encode = |bytes: &[u8]| compress_to_vec(bytes, CompressionLevel::Fastest);
        let full = encode(&data);
        let part = encode(&data[..1234]);
        let raw = [data.repeat(16), data[..1234].to_vec()].concat();
        let size = raw.len() as u64;
        let packed = [full.repeat(16), part.clone()].concat();
        let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            assert!(sharded_zstd(par, size, &packed).unwrap() == raw);
            assert!(super::inflate_in(par, ELFCOMPRESS_ZSTD, size, &packed).unwrap() == raw);
            assert!(sharded_zstd(par, size + 1, &packed).is_none());
            assert!(sharded_zstd(par, size - 1, &packed).is_none());
            assert!(sharded_zstd(par, size, &packed[..packed.len() - 1]).is_none());
            assert!(sharded_zstd(par, 1 << 33, &packed).is_none());
            // Same frame count and total size but the short frame
            // comes first. The ordinary decoder still accepts this.
            let uneven = [part, full.repeat(16)].concat();
            assert!(sharded_zstd(par, size, &uneven).is_none());
            let stream = Stream { ch_type: ELFCOMPRESS_ZSTD, size, bytes: &uneven, lld: false };
            assert!(stream.decode_eager(par).unwrap() == [data[..1234].to_vec(), data.repeat(16)].concat());
            let mut skipped = 0x184d2a50u32.to_le_bytes().to_vec();
            skipped.extend_from_slice(&0u32.to_le_bytes());
            skipped.extend_from_slice(&packed);
            let stream = Stream { bytes: &skipped, ..stream };
            assert!(sharded_zstd(par, size, &skipped).is_none());
            assert!(stream.decode_eager(par).unwrap() == raw);
        });
    }
}

#[cfg(test)]
mod deflate_tests {
    use super::{Stream, deflate_piece, sharded_zlib};
    use bald_elf_types::ELFCOMPRESS_ZLIB;
    use zlib_rs::adler32::adler32;

    #[test]
    fn splits_require_byte_alignment_and_independent_history() {
        // Empty non-final fixed block with six bits left over.
        assert!(deflate_piece(&[2, 0], &mut [], false).is_none());
        // Final blocks are valid only at the end of the last piece.
        assert_eq!(deflate_piece(&[3, 0], &mut [], true), Some(1));
        assert!(deflate_piece(&[3, 0], &mut [], false).is_none());
        assert!(deflate_piece(&[3, 0, 0], &mut [], true).is_none());
        // Stored A, empty stored block, then a length-three match
        // at distance one. The second piece needs the first one's A.
        let first = [0, 1, 0, 254, 255, b'A', 0, 0, 0, 255, 255];
        let last = [3, 2, 0];
        let all = [&first[..], &last].concat();
        assert_eq!(miniz_oxide::inflate::decompress_to_vec(&all).unwrap(), b"AAAA");
        assert!(deflate_piece(&first, &mut [0], false).is_some());
        assert!(deflate_piece(&last, &mut [0; 3], true).is_none());
    }

    fn stored(data: &[u8]) -> Vec<u8> {
        let mut bytes = vec![0x78, 1];
        for (i, piece) in data.chunks(256 << 10).enumerate() {
            if i != 0 {
                bytes.extend_from_slice(&[0, 0, 0, 255, 255]);
            }
            for (j, block) in piece.chunks(32 << 10).enumerate() {
                let len = block.len() as u16;
                let end = (i * (256 << 10)) + j * (32 << 10) + block.len();
                bytes.push(u8::from(end == data.len()));
                bytes.extend_from_slice(&len.to_le_bytes());
                bytes.extend_from_slice(&(!len).to_le_bytes());
                bytes.extend_from_slice(block);
            }
        }
        bytes.extend_from_slice(&adler32(1, data).to_be_bytes());
        bytes
    }

    #[test]
    fn sharded_zlib_checks_sizes_boundaries_and_whole_checksum() {
        let mut raw = vec![42; (4 << 20) + 37];
        let size = raw.len() as u64;
        let mut packed = stored(&raw);
        let small = rayon::ThreadPoolBuilder::new().num_threads(3).build().unwrap();
        bald_test_support_par::install(&small, |par| {
            assert!(sharded_zlib(par, size, &packed).is_none());
            let stream = Stream { ch_type: ELFCOMPRESS_ZLIB, size, bytes: &packed, lld: false };
            assert!(stream.decode_eager(par).unwrap() == raw);
        });
        let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            assert!(sharded_zlib(par, size, &packed).unwrap() == raw);
            assert!(super::inflate_in(par, ELFCOMPRESS_ZLIB, size, &packed).unwrap() == raw);
            assert!(sharded_zlib(par, size + 1, &packed).is_none());
            assert!(sharded_zlib(par, size - 1, &packed).is_none());
            assert!(sharded_zlib(par, size, &packed[..packed.len() - 1]).is_none());
            *packed.last_mut().unwrap() ^= 1;
            assert!(sharded_zlib(par, size, &packed).is_none());
            for lld in [false, true] {
                let stream = Stream { ch_type: ELFCOMPRESS_ZLIB, size, bytes: &packed, lld };
                assert_eq!(stream.decode_eager(par).unwrap_err().to_string(), stream.decode().unwrap_err().to_string());
            }
            // An apparent sync marker lies inside a stored block.
            raw[317..322].copy_from_slice(&[0, 0, 0, 255, 255]);
            let packed = stored(&raw);
            assert!(sharded_zlib(par, size, &packed).is_none());
            let stream = Stream { ch_type: ELFCOMPRESS_ZLIB, size, bytes: &packed, lld: false };
            assert!(stream.decode_eager(par).unwrap() == raw);
        });
    }
}
