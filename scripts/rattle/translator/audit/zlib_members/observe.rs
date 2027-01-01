// Log the entire destination, including speculative writes and spare
// capacity inherited by a retry. Positions below are relative to the
// remaining slices at entry to each decoder.
fn record_member(
    log: &mut Vec<u8>,
    stream: &[u8],
    out: &[u8],
    result: (u8, u8, usize, usize),
    id: u32,
    message: Option<&str>,
) {
    let (tag, code, consumed, produced) = result;
    assert!(consumed <= stream.len() && produced <= out.len());
    log.push(tag);
    log.push(code);
    for n in [stream.len(), out.len(), consumed, produced] {
        log.extend_from_slice(&n.to_le_bytes());
    }
    log.extend_from_slice(&id.to_le_bytes());
    if let Some(s) = message {
        log.extend_from_slice(&(s.len() as u32 + 1).to_le_bytes());
        log.extend_from_slice(s.as_bytes());
    } else {
        log.extend_from_slice(&0u32.to_le_bytes());
    }
    log.extend_from_slice(out);
}

fn observe_native(log: &mut Vec<u8>, stream: &[u8], out: &mut [u8]) -> bool {
    use libdeflater::DecompressionError;
    if out.len() < FAST_ZLIB_MIN {
        return false;
    }
    let (code, n) = match libdeflater::Decompressor::new().zlib_decompress(stream, out) {
        Ok(n) => (0, n),
        Err(DecompressionError::BadData) => (1, 0),
        Err(DecompressionError::InsufficientSpace) => (2, 0),
    };
    record_member(log, stream, out, (0, code, 0, n), 0, None);
    code == 0 && n == out.len()
}

fn record_fast(
    log: &mut Vec<u8>,
    stream: &[u8],
    out: &[u8],
    z: &zlib_rs::Inflate,
    result: core::result::Result<zlib_rs::Status, zlib_rs::InflateError>,
) {
    use zlib_rs::{InflateError, Status};
    let (code, dict) = match result {
        Ok(Status::Ok) => (0, 0),
        Ok(Status::BufError) => (1, 0),
        Ok(Status::StreamEnd) => (2, 0),
        Err(InflateError::NeedDict { dict_id }) => (3, dict_id),
        Err(InflateError::StreamError) => (4, 0),
        Err(InflateError::DataError) => (5, 0),
        Err(InflateError::MemError) => (6, 0),
    };
    let step = (1, code, z.total_in() as usize, z.total_out() as usize);
    record_member(log, stream, out, step, dict, z.error_message());
}

fn observed_bfd(size: u64, stream: &[u8]) -> Reply {
    let mut log = Vec::new();
    let mut r = answer(observe_inflate_zlib(&mut log, size, stream));
    r.bytes = log;
    r
}
