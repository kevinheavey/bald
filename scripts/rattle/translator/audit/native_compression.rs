//! One source for rustc and Rattle. Emit every compressed member for a
//! separate decoder. Assert outcomes and guard bytes in the client too.
use libdeflater::{CompressionLvl, Compressor, DecompressionError, Decompressor};
use std::ffi::c_void;
use std::io::Write;
use std::sync::atomic::{AtomicUsize, Ordering};
use zstd_sys as zs;

static REQUEST: AtomicUsize = AtomicUsize::new(0);

unsafe extern "C" fn reject(size: usize) -> *mut c_void {
    REQUEST.store(size, Ordering::SeqCst);
    std::ptr::null_mut()
}

unsafe extern "C" fn unused(_: *mut c_void) {
    REQUEST.store(usize::MAX, Ordering::SeqCst);
}

fn signatures() {
    let mut options =
        libdeflate_sys::libdeflate_options { sizeof_options: 0, malloc_func: Some(reject), free_func: Some(unused) };
    unsafe {
        assert!(libdeflate_sys::libdeflate_alloc_decompressor_ex(&options).is_null());
        assert_eq!(REQUEST.load(Ordering::SeqCst), 0);
        options.sizeof_options = std::mem::size_of::<libdeflate_sys::libdeflate_options>();
        assert!(libdeflate_sys::libdeflate_alloc_decompressor_ex(&options).is_null());
        let allocation = REQUEST.load(Ordering::SeqCst);
        assert!(allocation > 0 && allocation != usize::MAX);
        let c = zs::ZSTD_cParam_getBounds(zs::ZSTD_cParameter::ZSTD_c_compressionLevel);
        assert_eq!(c.error, 0);
        assert_eq!(c.lowerBound, zs::ZSTD_minCLevel());
        assert_eq!(c.upperBound, zs::ZSTD_maxCLevel());
        let d = zs::ZSTD_dParam_getBounds(zs::ZSTD_dParameter::ZSTD_d_windowLogMax);
        assert_eq!(d.error, 0);
        assert!(d.lowerBound > 0 && d.lowerBound <= 23 && d.upperBound >= 23 && d.upperBound <= 31);
    }
}

fn input(length: usize, pattern: u32) -> Vec<u8> {
    let mut data = Vec::with_capacity(length);
    let mut state = 0x32c417e5u32;
    for i in 0..length {
        state ^= state << 13;
        state ^= state >> 17;
        state ^= state << 5;
        data.push(match pattern {
            0 => 0,
            1 => (i * 17 + (i >> 7) * 31) as u8,
            _ => state as u8,
        });
    }
    data
}

fn deflate(d: &mut Decompressor, mode: u32, bytes: &[u8], out: &mut [u8]) -> Result<usize, DecompressionError> {
    match mode {
        0 => d.deflate_decompress(bytes, out),
        1 => d.zlib_decompress(bytes, out),
        _ => d.gzip_decompress(bytes, out),
    }
}

fn zstd(bytes: &[u8], out: &mut [u8]) -> usize {
    unsafe { zs::ZSTD_decompress(out.as_mut_ptr().cast(), out.len(), bytes.as_ptr().cast(), bytes.len()) }
}

fn check(d: &mut Decompressor, mode: u32, bytes: &[u8], original: &[u8]) -> u32 {
    let n = original.len();
    let mut scratch = vec![0xa7u8; n + 2];
    let out = &mut scratch[1..n + 1];
    let short = &bytes[..bytes.len() - 1];
    let status;
    if mode == 3 {
        unsafe {
            assert_eq!(zs::ZSTD_getFrameContentSize(bytes.as_ptr().cast(), bytes.len()), n as u64);
            assert_eq!(zstd(bytes, out), n);
            assert_eq!(&*out, original);
            let truncated = zstd(short, out);
            assert_ne!(zs::ZSTD_isError(truncated), 0);
            status = zs::ZSTD_getErrorCode(truncated) as u32;
            if n > 0 {
                out[n - 1] = 0xba;
                let fail = zstd(bytes, &mut out[..n - 1]);
                assert_ne!(zs::ZSTD_isError(fail), 0);
                assert_eq!(zs::ZSTD_getErrorCode(fail) as u32, zs::ZSTD_ErrorCode::ZSTD_error_dstSize_tooSmall as u32);
                assert_eq!(out[n - 1], 0xba);
            }
        }
    } else {
        assert!(matches!(deflate(d,mode,bytes,out),Ok(done) if done==n));
        assert_eq!(&*out, original);
        status = match deflate(d, mode, short, out) {
            Err(DecompressionError::BadData) => 1,
            Err(DecompressionError::InsufficientSpace) => 2,
            Ok(_) => panic!("accepted a truncated compressed stream"),
        };
        if n > 0 {
            out[n - 1] = 0xba;
            assert!(matches!(deflate(d, mode, bytes, &mut out[..n - 1]), Err(DecompressionError::InsufficientSpace)));
            assert_eq!(out[n - 1], 0xba);
        }
    }
    assert_eq!(scratch[0], 0xa7);
    assert_eq!(scratch[n + 1], 0xa7);
    status
}

fn main() {
    signatures();
    let mut output = std::io::stdout();
    let mut d = Decompressor::new();
    for level in [0, 1, 6, 12] {
        let mut c = Compressor::new(CompressionLvl::new(level).unwrap());
        for n in [
            0usize, 1, 2, 3, 7, 8, 9, 16, 31, 32, 33, 63, 64, 65, 255, 256, 1023, 4096, 32768, 65536, 131071, 131072,
            131073, 262144,
        ] {
            for pattern in 0..3u32 {
                let plain = input(n, pattern);
                let crc = libdeflater::crc32(&plain);
                let adler = libdeflater::adler32(&plain);
                for mode in 0..4u32 {
                    let bound = match mode {
                        0 => c.deflate_compress_bound(n),
                        1 => c.zlib_compress_bound(n),
                        2 => c.gzip_compress_bound(n),
                        _ => unsafe { zs::ZSTD_compressBound(n) },
                    };
                    assert!(bound > 0 && bound < 2 * n + 4096);
                    let mut store = vec![0xa5u8; bound + 2];
                    let out = &mut store[1..bound + 1];
                    let written = match mode {
                        0 => c.deflate_compress(&plain, out).unwrap(),
                        1 => c.zlib_compress(&plain, out).unwrap(),
                        2 => c.gzip_compress(&plain, out).unwrap(),
                        _ => unsafe {
                            zs::ZSTD_compress(out.as_mut_ptr().cast(), bound, plain.as_ptr().cast(), plain.len(), level)
                        },
                    };
                    assert!(written > 0 && written <= bound);
                    assert_eq!(store[0], 0xa5);
                    assert_eq!(store[bound + 1], 0xa5);
                    let bytes = &store[1..written + 1];
                    let status = check(&mut d, mode, bytes, &plain);
                    for word in
                        [level as u32, n as u32, pattern, mode, crc, adler, status, bound as u32, written as u32]
                    {
                        output.write_all(&word.to_le_bytes()).unwrap();
                    }
                    output.write_all(bytes).unwrap();
                }
            }
        }
    }
}
