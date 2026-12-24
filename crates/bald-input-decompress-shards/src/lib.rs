//! Decode streams that a parallel encoder cut into independent pieces.

// Both debug encoders start an independent piece after this much input.
pub const SHARD: usize = 256 << 10;

fn shard_output_size(size: u64, compressed: usize, min_workers: usize) -> Option<usize> {
    if size < 4 << 20 || rayon::current_num_threads() < min_workers {
        return None;
    }
    let size = usize::try_from(size).ok()?;
    (size <= compressed.saturating_mul(8)).then_some(size)
}

pub const ZSTD_SHARD_HEADER: &[u8] = b"\x28\xb5\x2f\xfd\x04\x38";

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
pub fn sharded_zstd(par: &bald_par::Par, size: u64, mut stream: &[u8]) -> Option<Vec<u8>> {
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
    let mut out = zeroed(size)?;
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
pub fn sharded_zlib(par: &bald_par::Par, size: u64, stream: &[u8]) -> Option<Vec<u8>> {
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
    let mut out = zeroed(size)?;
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

/// Zeros for a section, or `None` if a header asks for more than there is.
pub fn zeroed(len: usize) -> Option<Vec<u8>> {
    if len as u64 > 1 << 32 {
        let mut probe = Vec::<u8>::new();
        probe.try_reserve_exact(len).ok()?;
        // Used, or the compiler may drop the allocation as needless.
        std::hint::black_box(&probe);
    }
    Some(vec![0; len])
}

#[cfg(test)]
mod tests {
    use super::{deflate_piece, zstd_frame_len};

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
}
