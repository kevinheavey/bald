use bald_debug_compress::reuse::Cache;
use bald_env::CacheMode;
use bald_input_cache_state::{CacheHandles, open_for_output};
use bald_input_storage::LinkStorage;
use std::io::Read as _;

const SHARD: usize = 256 << 10;
const MAX_SEGMENT: usize = 2 << 20;

// Mirror GCC libbacktrace's framing requirements before decoding the blocks.
fn check_frame(bytes: &[u8], data: &[u8]) {
    assert_eq!(&bytes[..4], b"\x28\xb5\x2f\xfd");
    assert_eq!(bytes[4] & 0x3f, 0x24, "expected a checksummed single segment without a dictionary");
    let width = 1 << (bytes[4] >> 6);
    let mut encoded_size = [0; 8];
    encoded_size[..width].copy_from_slice(&bytes[5..5 + width]);
    let size = u64::from_le_bytes(encoded_size) + if width == 2 { 256 } else { 0 };
    assert_eq!(size, data.len() as u64);
    let mut rest = bytes;
    let mut decoded = Vec::new();
    let mut frame = ruzstd::decoding::StreamingDecoder::new(&mut rest).unwrap();
    frame.read_to_end(&mut decoded).unwrap();
    assert_eq!(frame.decoder.get_checksum_from_data(), frame.decoder.get_calculated_checksum());
    assert!(decoded == data);
    assert!(rest.is_empty(), "libbacktrace rejects a second frame");
    #[cfg(feature = "native-zstd")]
    {
        let mut native = Vec::with_capacity(data.len());
        zstd_safe::decompress(&mut native, bytes).unwrap();
        assert!(native == data);
    }
}

#[test]
fn dwarf_has_one_sized_frame_through_the_gnu_window() {
    let cache = Cache::disabled();
    for len in [1, 255, 256, 65_791, 65_792, 128 << 10, SHARD - 1, SHARD, SHARD + 1, MAX_SEGMENT] {
        let data: Vec<_> = (0..len).map(|i| (i / 9 + i / 473) as u8).collect();
        let frames = bald_test_support_par::par(|par| cache.zstd_debug_parts(par, &data));
        assert_eq!(frames.len(), 1);
        check_frame(&frames[0], &data);
    }
}

#[test]
fn a_cached_segment_and_a_parallel_shard_do_not_alias() {
    let temp = tempfile::tempdir().unwrap();
    let storage = LinkStorage::new();
    let data = vec![3; MAX_SEGMENT + 1];
    let section = &data[..SHARD];
    let uncached = Cache::disabled();
    let expected = bald_test_support_par::par(|par| uncached.zstd_parts(par, &data));
    assert_eq!(expected.len(), 9);
    assert_eq!(bald_test_support_par::par(|par| uncached.zstd_debug_parts(par, &data)), expected);
    for _ in 0..2 {
        let session = open_for_output(
            &storage,
            &CacheMode::Path(temp.path().join("cache")),
            &temp.path().join("out"),
            1,
            1,
            1,
            true,
        )
        .unwrap();
        let cache = Cache::new(
            CacheHandles::new(Some(&session)).recorder().read(),
            false,
            bald_relink_reuse::ReuseStore::Scratch("segment-test"),
            true,
        );
        let single = bald_test_support_par::par(|par| cache.zstd_debug_parts(par, section));
        assert_eq!(single.len(), 1);
        check_frame(&single[0], section);
        let sharded = bald_test_support_par::par(|par| cache.zstd_debug_parts(par, &data));
        assert!(sharded.concat() == expected.concat());
    }
}
