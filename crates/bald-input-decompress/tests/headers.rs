use bald_elf_abi::Shdr;
use bald_elf_types::{ELFCOMPRESS_ZLIB, ELFCOMPRESS_ZSTD, SHF_COMPRESSED, SHT_NOBITS};
use bald_input_decompress::{decompress_section, inflate, inflate_in};
use bald_input_storage::LinkStorage;

#[test]
fn parallel_inflate_keeps_the_single_stream_fallback_and_errors() {
    let first = miniz_oxide::deflate::compress_to_vec_zlib(b"first", 6);
    let second = miniz_oxide::deflate::compress_to_vec_zlib(b"second", 6);
    let both = [first, second].concat();
    bald_test_support_par::par(|par| {
        let check = |kind, size, stream: &[u8]| {
            let expected = inflate(kind, size, stream).map_err(|error| error.to_string());
            let actual = inflate_in(par, kind, size, stream).map_err(|error| error.to_string());
            assert_eq!(actual, expected);
        };
        check(ELFCOMPRESS_ZLIB, 5, &both);
        check(ELFCOMPRESS_ZLIB, 11, &both);
        check(ELFCOMPRESS_ZLIB, 1 << 33, &both);
        check(ELFCOMPRESS_ZSTD, 5, &[]);
        check(ELFCOMPRESS_ZSTD, 5, &both);
        check(99, 5, &both);
    });
}

fn raw(size: u64, align: u64, reserved: u32) -> Vec<u8> {
    let mut raw = Vec::new();
    raw.extend_from_slice(&ELFCOMPRESS_ZLIB.to_le_bytes());
    raw.extend_from_slice(&reserved.to_le_bytes());
    raw.extend_from_slice(&size.to_le_bytes());
    raw.extend_from_slice(&align.to_le_bytes());
    raw.extend_from_slice(&[0x78, 0x9c, 0x03, 0x00, 0x00, 0x00, 0x00, 0x01]);
    raw
}
fn rejected(raw: &[u8], section: Shdr) {
    assert!(decompress_section(&LinkStorage::new(), raw, &section, false, false, true).is_err());
}
fn section() -> Shdr {
    let mut section = Shdr {
        sh_name: 0,
        sh_type: 0,
        sh_flags: 0,
        sh_addr: 0,
        sh_offset: 0,
        sh_size: 0,
        sh_link: 0,
        sh_info: 0,
        sh_addralign: 0,
        sh_entsize: 0,
    };
    section.sh_type = 1;
    section.sh_flags = SHF_COMPRESSED;
    section
}
#[test]
fn compression_reserved_field_is_ignored() {
    // LLD and GNU ld ignore ch_reserved; some producers leave it nonzero
    // (gold PR 19060).
    let storage = LinkStorage::new();
    let (data, align) = decompress_section(&storage, &raw(0, 1, 1), &section(), false, false, true).unwrap();
    assert!(data.is_empty());
    assert_eq!(align, 1);
}
#[test]
fn decompressed_alignment_must_be_a_power_of_two() {
    rejected(&raw(0, 3, 0), section());
}
#[test]
fn decompressed_alignment_cannot_exceed_the_linkers_limit() {
    rejected(&raw(0, 1 << 32, 0), section());
}
#[test]
fn nobits_sections_cannot_carry_compressed_bytes() {
    let mut section = section();
    section.sh_type = SHT_NOBITS;
    rejected(&raw(0, 1, 0), section);
}
#[test]
fn zstd_needs_a_frame_even_for_empty_output() {
    assert!(inflate(ELFCOMPRESS_ZSTD, 0, &[]).is_err());
}
#[test]
fn zero_and_unit_alignment_preserve_valid_empty_streams() {
    for align in [0, 1] {
        let storage = LinkStorage::new();
        let raw = raw(0, align, 0);
        let (data, actual) = decompress_section(&storage, &raw, &section(), false, false, true).unwrap();
        assert!(data.is_empty());
        assert_eq!(actual, align);
    }
}

/// A file widened from ELFCLASS32 keeps its Elf32_Chdr: type, size and
/// alignment as 32-bit words, the stream at byte 12.
#[test]
fn elf32_compression_header_is_twelve_bytes() {
    let mut raw = Vec::new();
    for word in [ELFCOMPRESS_ZLIB, 0, 4] {
        raw.extend_from_slice(&word.to_le_bytes());
    }
    raw.extend_from_slice(&[0x78, 0x9c, 0x03, 0x00, 0x00, 0x00, 0x00, 0x01]);
    let storage = LinkStorage::new();
    let (data, align) = decompress_section(&storage, &raw, &section(), false, true, true).unwrap();
    assert!(data.is_empty());
    assert_eq!(align, 4);
    // Read as an Elf64_Chdr, the size word lands in ch_reserved.
    raw[4] = 1;
    assert!(decompress_section(&storage, &raw, &section(), false, false, true).is_err());
    assert!(decompress_section(&storage, &raw, &section(), false, true, true).is_err());
}

#[test]
fn large_zlib_sections_check_sizes_checksums_and_member_boundaries() {
    let payload: Vec<u8> = (0..4096u32).flat_map(u32::to_le_bytes).collect();
    let member = miniz_oxide::deflate::compress_to_vec_zlib(&payload, 6);
    let joined = [member.as_slice(), member.as_slice()].concat();
    let mut damaged = member.clone();
    *damaged.last_mut().unwrap() ^= 1;
    let storage = LinkStorage::new();
    let decode = |stream: &[u8], size: usize, lld| {
        let mut bytes = raw(size as u64, 8, 0);
        bytes.truncate(24);
        bytes.extend_from_slice(stream);
        decompress_section(&storage, &bytes, &section(), false, false, lld)
    };
    for lld in [false, true] {
        assert_eq!(decode(&member, payload.len(), lld).unwrap(), (payload.as_slice(), 8));
        assert!(decode(&member, payload.len() - 1, lld).is_err());
        assert!(decode(&member, payload.len() + 1, lld).is_err());
        assert!(decode(&damaged, payload.len(), lld).is_err());
        assert!(decode(&member[..member.len() - 1], payload.len(), lld).is_err());
    }
    let both = payload.repeat(2);
    assert_eq!(decode(&joined, both.len(), false).unwrap().0, both);
    assert!(decode(&joined, both.len(), true).is_err());
}

#[test]
fn large_zstd_frames_require_exact_output_and_a_complete_stream() {
    use ruzstd::encoding::{CompressionLevel, compress_to_vec};

    let bytes: Vec<_> = (0..(1u32 << 20) + 71).flat_map(|i| i.wrapping_mul(123_456_789).to_le_bytes()).collect();
    let frame = compress_to_vec(&bytes[..], CompressionLevel::Fastest);
    assert!(frame.len() * 8 >= bytes.len());
    let size = bytes.len() as u64;
    let decode = |size, input: &[u8]| inflate(ELFCOMPRESS_ZSTD, size, input);
    assert!(decode(size, &frame).unwrap() == bytes);
    assert!(decode(size - 1, &frame).is_err());
    assert!(decode(size + 1, &frame).is_err());
    assert!(decode(size, &frame[..frame.len() - 3]).is_err());

    let mut stream = frame;
    stream.extend_from_slice(&0x184d2a50u32.to_le_bytes());
    stream.extend_from_slice(&3u32.to_le_bytes());
    stream.extend_from_slice(b"pad");
    assert!(decode(size, &stream).unwrap() == bytes);
    stream.extend_from_slice(&compress_to_vec(&b"tail"[..], CompressionLevel::Fastest));
    assert!(decode(size, &stream).is_err());
    let actual = decode(size + 4, &stream).unwrap();
    assert!(actual[..bytes.len()] == bytes);
    assert_eq!(&actual[bytes.len()..], b"tail");
}

#[test]
fn an_eager_error_cannot_hide_a_bad_stream_queued_for_layout() {
    use bald_input_decompress::sections::{Inputs, parse_for_link};

    let mut bytes = vec![0; 128 << 20];
    // Two streams with plausible headers but shorter than their declared sizes.
    let large = raw(8 << 20, 1, 0);
    let small = raw(100, 1, 0);
    bytes[..large.len()].copy_from_slice(&large);
    let end = 24 + (1 << 20);
    bytes[end..end + small.len()].copy_from_slice(&small);
    let headers = [
        Shdr { sh_size: end as u64, ..section() },
        Shdr { sh_name: 12, sh_offset: end as u64, sh_size: small.len() as u64, ..section() },
    ];
    let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
    bald_test_support_par::install(&pool, |par| {
        let storage = LinkStorage::new();
        storage.set_overlap_debug(true);
        let parse = |count, expansion| {
            let inputs = Inputs {
                data: &bytes,
                headers: &headers[..count],
                names: b".debug_info\0.debug_line\0",
                elf32: false,
                lld: false,
                has_rewrites: true,
            };
            parse_for_link(par, &storage, "bad.o", inputs, expansion)
        };
        let pending = parse(1, true).unwrap().unwrap();
        assert_eq!(pending.deferred_sections(), [0]);
        assert!(pending.bytes(0).unwrap().is_err());
        for (count, expansion) in [(1, false), (2, false), (2, true)] {
            let error = parse(count, expansion).unwrap_err();
            assert_eq!(error.to_string(), "bad.o: cannot decompress section .debug_info");
        }
    });
}

#[test]
fn zstd_streams_decode_every_frame() {
    // `zstd` output for "hello " and "world!", concatenated; each frame
    // carries a content checksum.
    let frames = [
        0x28, 0xb5, 0x2f, 0xfd, 0x04, 0x58, 0x31, 0x00, 0x00, 0x68, 0x65, 0x6c, 0x6c, 0x6f, 0x20, 0xd2, 0x3b, 0xe1,
        0xa9, 0x28, 0xb5, 0x2f, 0xfd, 0x04, 0x58, 0x31, 0x00, 0x00, 0x77, 0x6f, 0x72, 0x6c, 0x64, 0x21, 0x26, 0x27,
        0xbb, 0xcc,
    ];
    assert_eq!(inflate(ELFCOMPRESS_ZSTD, 12, &frames).unwrap(), b"hello world!");
    assert!(inflate(ELFCOMPRESS_ZSTD, 6, &frames).is_err());
    assert!(inflate(ELFCOMPRESS_ZSTD, 13, &frames).is_err());
}

#[test]
fn zstd_skips_every_magic_and_checks_the_payload_length() {
    let frame =
        [0x28, 0xb5, 0x2f, 0xfd, 0x04, 0x58, 0x31, 0, 0, b'h', b'e', b'l', b'l', b'o', b' ', 0xd2, 0x3b, 0xe1, 0xa9];
    for magic in 0x184d2a50u32..=0x184d2a5f {
        let mut stream = magic.to_le_bytes().to_vec();
        stream.extend_from_slice(&4u32.to_le_bytes());
        stream.extend_from_slice(b"skip");
        stream.extend_from_slice(&frame);
        stream.extend_from_slice(&magic.to_le_bytes());
        stream.extend_from_slice(&0u32.to_le_bytes());
        assert_eq!(inflate(ELFCOMPRESS_ZSTD, 6, &stream).unwrap(), b"hello ");
        stream.pop();
        assert!(inflate(ELFCOMPRESS_ZSTD, 6, &stream).is_err());
    }
}

#[cfg(feature = "native-zstd")]
#[test]
fn high_ratio_zstd_requires_every_frame_and_the_exact_size() {
    let data = vec![b'x'; (128 << 10) + 1];
    let mut frame = Vec::with_capacity(4096);
    zstd_safe::compress(&mut frame, &data, 1).unwrap();
    let size = (2 * data.len()) as u64;
    let mut input = frame.repeat(2);
    input.extend_from_slice(&[0x5a, 0x2a, 0x4d, 0x18, 1, 0, 0, 0, 42]);
    assert!(inflate(ELFCOMPRESS_ZSTD, size, &input).unwrap() == data.repeat(2));
    for wrong in [size - 1, size + 1, 1 << 32] {
        assert!(inflate(ELFCOMPRESS_ZSTD, wrong, &input).is_err());
    }
    input.pop();
    assert!(inflate(ELFCOMPRESS_ZSTD, size, &input).is_err());
}

#[test]
fn layout_takes_single_zstd_streams_and_leaves_possible_shards_in_expansion() {
    use bald_input_decompress::sections::{Inputs, parse_for_link};

    let mut bytes = vec![0; 128 << 20];
    bytes[..4].copy_from_slice(&ELFCOMPRESS_ZSTD.to_le_bytes());
    bytes[8..16].copy_from_slice(&(8u64 << 20).to_le_bytes());
    bytes[16..24].copy_from_slice(&1u64.to_le_bytes());
    let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
    // Incomplete frames suffice to check which path reports the error.
    let single = b"\x28\xb5\x2f\xfd\x00\x38";
    let sharded = b"\x28\xb5\x2f\xfd\x04\x38";
    for (header, compressed, deferred) in [
        (single, 1 << 20, true),
        (single, 512 << 10, true),
        (single, (512 << 10) - 1, false),
        (sharded, 1 << 20, false),
    ] {
        let headers = [Shdr { sh_size: 24 + compressed, ..section() }];
        bytes[24..30].copy_from_slice(header);
        bytes[30] = 7; // Reserved block type.
        bald_test_support_par::install(&pool, |par| {
            let storage = LinkStorage::new();
            storage.set_overlap_debug(true);
            let inputs = Inputs {
                data: &bytes,
                headers: &headers,
                names: b".debug_info\0",
                elf32: false,
                lld: false,
                has_rewrites: true,
            };
            let parsed = parse_for_link(par, &storage, "bad.o", inputs, true);
            if deferred && cfg!(feature = "native-zstd") {
                let pending = parsed.unwrap().unwrap();
                assert_eq!(pending.deferred_sections(), [0]);
                assert!(pending.bytes(0).unwrap().is_err());
            } else {
                assert_eq!(parsed.unwrap_err().to_string(), "bad.o: cannot decompress section .debug_info");
            }
        });
    }
}

/// What bfd's rules make of a zlib section of `size` bytes.
fn bfd_zlib(size: u64, stream: &[u8]) -> Option<Vec<u8>> {
    let mut contents = raw(size, 1, 0);
    contents.truncate(24);
    contents.extend_from_slice(stream);
    let storage = LinkStorage::new();
    let section = decompress_section(&storage, &contents, &section(), false, false, false);
    section.ok().map(|(bytes, _)| bytes.to_vec())
}

#[test]
fn bounded_complete_zlib_members() {
    let a = miniz_oxide::deflate::compress_to_vec_zlib(b"first", 6);
    let b = miniz_oxide::deflate::compress_to_vec_zlib(b"second", 6);
    let stream = [a, b].concat();
    assert_eq!(bfd_zlib(11, &stream).unwrap(), b"firstsecond");
    assert!(bfd_zlib(12, &stream).is_none());
    assert!(bfd_zlib(10, &stream).is_none());
    assert!(bfd_zlib(11, &stream[..stream.len() - 1]).is_none());
}

#[test]
fn zlib_refuses_a_size_the_stream_cannot_reach_before_allocating() {
    // zlib output for "hello".
    let stream = [0x78, 0x9c, 0xcb, 0x48, 0xcd, 0xc9, 0xc9, 0x07, 0x00, 0x06, 0x2c, 0x02, 0x15];
    assert_eq!(bfd_zlib(5, &stream).unwrap(), b"hello");
    assert!(bfd_zlib(1 << 40, &stream).is_none());
}
