//! Highly compressed sections decode into one buffer of the declared size.
use bald_elf_types::{ELFCOMPRESS_ZLIB, ELFCOMPRESS_ZSTD};
use bald_input_decompress::inflate;
use bald_test_support_alloc::Requests;

#[global_allocator]
static ALLOCATOR: Requests<true> = Requests::<true>::new();

const SIZE: usize = 16 << 20;

#[test]
fn high_ratios_do_not_grow_and_copy_the_contents() {
    let raw = vec![0; SIZE];
    let zlib = miniz_oxide::deflate::compress_to_vec_zlib(&raw, 6);
    let zstd = ruzstd::encoding::compress_to_vec(raw.as_slice(), ruzstd::encoding::CompressionLevel::Fastest);
    for (kind, stream) in [(ELFCOMPRESS_ZLIB, zlib), (ELFCOMPRESS_ZSTD, zstd)] {
        assert!(stream.len() * 100 < SIZE, "{} bytes", stream.len());
        let (out, counts) = ALLOCATOR.count(|| inflate(kind, SIZE as u64, &stream));
        assert!(out.unwrap() == raw);
        // Doubling a buffer asked for twice the size in all. The zstd decoder
        // written in Rust also has a window, here as large as the contents.
        let windowed = kind == ELFCOMPRESS_ZSTD && !cfg!(feature = "native-zstd");
        assert!(windowed || counts.bytes < SIZE + SIZE / 4, "type {kind}: {} bytes", counts.bytes);
    }
}

#[test]
fn a_size_that_no_zlib_stream_reaches_is_not_allocated() {
    let stream = miniz_oxide::deflate::compress_to_vec_zlib(&[0; 4096], 6);
    let (out, counts) = ALLOCATOR.count(|| inflate(ELFCOMPRESS_ZLIB, 1 << 32, &stream));
    assert!(out.is_err());
    assert!(counts.bytes < 1 << 20, "{} bytes", counts.bytes);
}
