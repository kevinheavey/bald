//! The runner adds Bald's original decoder functions and the same
//! deterministic input generator as the native compression audit.
use std::io::Write;

fn frame(src: &[u8]) -> Vec<u8> {
    let mut encoded = Vec::with_capacity(zstd_safe::compress_bound(src.len()));
    let capacity = encoded.capacity();
    let address = encoded.as_slice().as_ptr();
    let size = zstd_safe::compress(&mut encoded, src, 3).unwrap();
    assert_eq!(size, encoded.len());
    assert_eq!(encoded.capacity(), capacity);
    assert_eq!(encoded.as_slice().as_ptr(), address);

    let mut repeated = Vec::with_capacity(capacity);
    let mut handle = &mut repeated;
    let n = zstd_safe::compress(&mut handle, src, 3).unwrap();
    assert_eq!(n, size);
    assert_eq!(repeated, encoded);
    encoded
}

fn dictionary(src: &[u8], dict: &[u8]) -> Vec<u8> {
    let mut encoder = zstd_safe::CCtx::create();
    let mut decoder = zstd_safe::DCtx::create();
    let cdict = zstd_safe::create_cdict(dict, 5);
    let ddict = zstd_safe::create_ddict(dict);
    let n = zstd_safe::compress_bound(src.len());
    let mut dst = vec![0x5a; n + 2];
    let w = zstd_safe::compress_using_cdict(&mut encoder, &mut dst[1..=n], src, &cdict).unwrap();
    assert_eq!(dst[0], 0x5a);
    assert_eq!(dst[n + 1], 0x5a);
    let mut decoded = vec![0x77; src.len() + 2];
    let coded = &dst[1..1 + w];
    let out = &mut decoded[1..1 + src.len()];
    let size = zstd_safe::decompress_using_ddict(&mut decoder, out, coded, &ddict).unwrap();
    assert_eq!(size, src.len());
    assert_eq!(out, src);
    if !src.is_empty() {
        assert!(zstd_safe::decompress_using_ddict(&mut decoder, &mut out[..src.len() - 1], coded, &ddict).is_err());
    }
    assert!(zstd_safe::decompress_using_ddict(&mut decoder, out, &coded[..w - 1], &ddict).is_err());
    assert_eq!(decoded[0], 0x77);
    assert_eq!(decoded[src.len() + 1], 0x77);
    assert!(zstd_safe::compress_using_cdict(&mut encoder, &mut [0u8; 1][..], src, &cdict).is_err());
    coded.to_vec()
}

fn check_frames(src: &[u8], coded: &[u8]) -> (bool, bool) {
    let n = src.len();
    let one = native_zstd(n as u64, coded);
    assert_eq!(one.is_some(), n >= 4096 && (n >= 128 << 10 || n <= coded.len() * 8));
    if let Some(ref bytes) = one {
        assert_eq!(bytes.as_slice(), src);
    }
    for wrong in [(n + 1) as u64, 1u64 << 32] {
        assert!(native_zstd(wrong, coded).is_none());
    }
    assert_eq!(streaming_zstd(n, coded).unwrap().as_slice(), src);
    assert!(streaming_zstd(n + 1, coded).is_none());
    if n != 0 {
        assert!(streaming_zstd(n - 1, coded).is_none());
        assert!(native_zstd((n - 1) as u64, coded).is_none());
    }
    let mut stream = coded.to_vec();
    stream.extend_from_slice(&[0x5a, 0x2a, 0x4d, 0x18, 3, 0, 0, 0, 1, 2, 3]);
    stream.extend_from_slice(coded);
    let mut both = src.to_vec();
    both.extend_from_slice(src);
    let two = native_zstd((2 * n) as u64, &stream);
    assert_eq!(two.is_some(), 2 * n >= 4096 && (2 * n >= 128 << 10 || 2 * n <= stream.len() * 8));
    if let Some(ref bytes) = two {
        assert_eq!(bytes, &both);
    }
    assert_eq!(streaming_zstd(n * 2, &stream).unwrap(), both);
    stream.pop();
    assert!(streaming_zstd(n * 2, &stream).is_none());
    assert!(native_zstd((2 * n) as u64, &stream).is_none());
    (one.is_some(), two.is_some())
}

fn zlib(c: &mut libdeflater::Compressor, src: &[u8]) -> Vec<u8> {
    let n = src.len();
    let mut coded = vec![0u8; c.zlib_compress_bound(n)];
    let count = c.zlib_compress(src, &mut coded).unwrap();
    coded.truncate(count);
    let mut storage = vec![0x27; n + 2];
    let out = &mut storage[1..1 + n];
    assert_eq!(native_zlib(&coded, out), n >= FAST_ZLIB_MIN);
    if n >= FAST_ZLIB_MIN {
        assert_eq!(out, src);
    }
    assert!(!native_zlib(&coded[..count - 1], out));
    if n != 0 {
        assert!(!native_zlib(&coded, &mut out[..n - 1]));
    }
    assert_eq!(storage[0], 0x27);
    assert_eq!(storage[n + 1], 0x27);
    assert!(!native_zlib(&coded, &mut vec![0u8; n + 1]));
    let mut two = coded.clone();
    two.extend_from_slice(&coded);
    assert!(!native_zlib(&two, &mut vec![0u8; 2 * n]));
    coded
}

fn main() {
    let mut output = std::io::stdout();
    let mut compressor = libdeflater::Compressor::new(libdeflater::CompressionLvl::new(6).unwrap());
    for n in [
        0usize, 1, 7, 63, 1023, 2048, 4095, 4096, 4097, 8192, 65535, 65536, 65537, 131071, 131072, 131073, 262145,
        819201,
    ] {
        for pattern in 0..3u32 {
            let src = input(n, pattern);
            let plain = frame(&src);
            let (single, multi) = check_frames(&src, &plain);
            let with_dict = dictionary(&src, &src[..n.min(256)]);
            let deflated = zlib(&mut compressor, &src);
            for word in [
                n as u32,
                pattern,
                single as u32,
                multi as u32,
                plain.len() as u32,
                with_dict.len() as u32,
                deflated.len() as u32,
            ] {
                output.write_all(&word.to_le_bytes()).unwrap();
            }
            output.write_all(&plain).unwrap();
            output.write_all(&with_dict).unwrap();
            output.write_all(&deflated).unwrap();
        }
    }
}
