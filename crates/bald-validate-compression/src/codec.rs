//! Decode ELF64 compressed DWARF. Bound the aggregate allocation by the
//! original inputs, independently of the output's compression headers.
use bald_validate_bindings::debug::is_debug;
use bald_validate_elf::{ReadError, Section};
use miniz_oxide::inflate::{
    TINFLStatus,
    core::{
        DecompressorOxide, decompress,
        inflate_flags::{TINFL_FLAG_PARSE_ZLIB_HEADER, TINFL_FLAG_USING_NON_WRAPPING_OUTPUT_BUF},
    },
};

pub(crate) const COMPRESSED: u64 = 0x800;

pub fn expand<'a>(
    sections: &mut [Section<'a>],
    storage: &'a mut Vec<Vec<u8>>,
    mut budget: u64,
    alignment: u64,
    codec: Codec,
) -> Result<usize, ReadError> {
    storage.clear();
    let bad = |why: &str| ReadError::Malformed(why.into());
    for s in sections.iter_mut().filter(|s| s.flags & COMPRESSED != 0) {
        let Some((head, stream)) = s.data.split_at_checked(24) else {
            return Err(bad("truncated compression header"));
        };
        let size = u64::from_le_bytes(head[8..16].try_into().unwrap());
        let align = u64::from_le_bytes(head[16..].try_into().unwrap());
        if head[..8] != (codec as u64).to_le_bytes() || s.align != alignment || !align.is_power_of_two() || size == 0 {
            return Err(bad("invalid compression header or alignment"));
        }
        budget = budget.checked_sub(size).ok_or_else(|| bad("expanded DWARF exceeds input size"))?;
        let mut data = vec![0; usize::try_from(size).map_err(|_| bad("expanded size overflow"))?];
        if !codec.decode(stream, &mut data) {
            return Err(bad(match codec {
                Codec::Zlib => "invalid or incomplete zlib stream",
                Codec::Zstd => "invalid or incomplete zstd stream",
            }));
        }
        s.size = size;
        s.align = align;
        storage.push(data);
    }
    let count = storage.len();
    for (s, bytes) in sections.iter_mut().filter(|s| s.flags & COMPRESSED != 0).zip(storage) {
        s.flags &= !COMPRESSED;
        s.data = bytes;
        if !is_debug(s) {
            return Err(bad("invalid expanded DWARF section"));
        }
    }
    Ok(count)
}

#[derive(Clone, Copy)]
pub enum Codec {
    Zlib = 1,
    Zstd = 2,
}

impl Codec {
    fn decode(self, stream: &[u8], data: &mut [u8]) -> bool {
        match self {
            Self::Zstd => zstd(stream, data),
            Self::Zlib => {
                let flags = TINFL_FLAG_PARSE_ZLIB_HEADER | TINFL_FLAG_USING_NON_WRAPPING_OUTPUT_BUF;
                decompress(&mut DecompressorOxide::new(), stream, data, 0, flags)
                    == (TINFLStatus::Done, stream.len(), data.len())
            }
        }
    }

    /// Only the keep-or-shrink decision depends on encoder size. Count
    /// frames without constructing a second ELF image.
    pub(super) fn shrinks(self, data: &[u8]) -> Result<bool, ReadError> {
        use miniz_oxide::deflate::core::{
            CompressorOxide, TDEFLFlush, TDEFLStatus, compress_to_output, create_comp_flags_from_zip_params,
        };
        let mut bytes = 24 + if matches!(self, Self::Zlib) { 6 } else { 0 };
        let single = matches!(self, Self::Zstd) && data.len() <= 2 << 20;
        let mut blocks = data.chunks(if single { 2 << 20 } else { 256 << 10 });
        while let Some(block) = blocks.next() {
            if bytes >= data.len() {
                return Ok(false);
            }
            match self {
                Self::Zstd => bytes += zstd_size(block, single)?,
                Self::Zlib => {
                    let mut state = CompressorOxide::new(create_comp_flags_from_zip_params(1, -15, 0));
                    let end = if blocks.len() == 0 { TDEFLFlush::Finish } else { TDEFLFlush::Sync };
                    let (status, n) = compress_to_output(&mut state, block, end, |buf| {
                        bytes += buf.len();
                        true
                    });
                    if n != block.len() || !matches!(status, TDEFLStatus::Done | TDEFLStatus::Okay) {
                        return Err(ReadError::Unsupported("cannot measure compressed DWARF".into()));
                    }
                }
            }
        }
        Ok(bytes < data.len())
    }
}

// Measure only raw sections. The Rust reader below checks all compressed output.
fn zstd_size(block: &[u8], single: bool) -> Result<usize, ReadError> {
    #[cfg(all(feature = "native-zstd", target_os = "linux", target_env = "gnu"))]
    if single || block.len() >= 131_072 {
        use zstd_safe::CParameter::{ChecksumFlag, CompressionLevel, ContentSizeFlag, WindowLog};
        let window = WindowLog(if single { 21 } else { 17 });
        let unsupported = || ReadError::Unsupported("cannot measure native zstd".into());
        let mut encoder = zstd_safe::CCtx::try_create().ok_or_else(unsupported)?;
        for param in [CompressionLevel(1), ContentSizeFlag(single), window, ChecksumFlag(true)] {
            encoder.set_parameter(param).map_err(|_| unsupported())?;
        }
        let mut buffer = Vec::with_capacity(zstd_safe::compress_bound(block.len()));
        return encoder.compress2(&mut buffer, block).map_err(|_| unsupported());
    }
    // The Rust encoder's one-byte window is replaced by a 1, 2 or 4 byte size.
    let extra = match (single, block.len()) {
        (false, _) | (true, ..=255) => 0,
        (true, ..=65_791) => 1,
        _ => 3,
    };
    Ok(ruzstd::encoding::compress_to_vec(block, ruzstd::encoding::CompressionLevel::Fastest).len() + extra)
}

fn zstd(mut stream: &[u8], mut data: &mut [u8]) -> bool {
    use std::io::Read;
    while !stream.is_empty() {
        // Bound the decoder window before allocation. Single-segment
        // frames encode their window in the frame content size.
        let Some((&descriptor, rest)) = stream.get(4..).and_then(|s| s.split_first()) else { return false };
        if descriptor & 0x20 != 0 {
            let dict = [0, 1, 2, 4][(descriptor & 3) as usize];
            let width = 1usize << (descriptor >> 6);
            let Some(size) = rest.get(dict..dict + width) else { return false };
            let mut encoded = [0; 8];
            encoded[..width].copy_from_slice(size);
            if u64::from_le_bytes(encoded) + u64::from(width == 2) * 256 > data.len() as u64 {
                return false;
            }
        } else if rest.first().is_none_or(|&window| window > 13 << 3) {
            return false;
        }
        let Ok(mut frame) = ruzstd::decoding::StreamingDecoder::new(&mut stream) else { return false };
        let before = data.len();
        while !data.is_empty() {
            let Ok(n) = frame.read(data) else { return false };
            if n == 0 {
                break;
            }
            data = &mut data[n..];
        }
        if before == data.len()
            || !matches!(frame.read(&mut [0]), Ok(0))
            || frame
                .decoder
                .get_checksum_from_data()
                .is_some_and(|v| Some(v) != frame.decoder.get_calculated_checksum())
        {
            return false;
        }
    }
    data.is_empty()
}
