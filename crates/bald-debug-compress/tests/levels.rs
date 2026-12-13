use bald_debug_compress::{zlib, zstd};
use std::io::Read as _;

const MIB: usize = 1 << 20;
const SHARD: usize = 256 << 10;

fn data(len: usize, random: bool) -> Vec<u8> {
    let mut state = 0x123456789abcdef0u64;
    (0..len)
        .map(|i| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            if random { state as u8 } else { b"debug_info entry "[i % 17] }
        })
        .collect()
}

#[test]
fn every_level_round_trips_at_block_and_shard_edges_on_any_thread_count() {
    for workers in [1, 4] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        for len in [0, 1, 31744, 31745, 65536, MIB, MIB + 1, 2 * MIB + 17] {
            for random in [false, true] {
                let data = data(len, random);
                for (level, header) in [(0, [0x78, 0x01]), (1, [0x78, 0x01]), (6, [0x78, 0x9c]), (9, [0x78, 0xda])] {
                    let stream = bald_test_support_par::install(&pool, |_| {
                        bald_test_support_par::par(|par| zlib(par, &data, level))
                    });
                    assert_eq!(stream[..2], header, "level {level}");
                    if level == 0 {
                        // Stored blocks only add framing.
                        assert!(stream.len() > data.len() + 6);
                    }
                    let decoded = miniz_oxide::inflate::decompress_to_vec_zlib(&stream).unwrap();
                    assert!(decoded == data, "zlib: workers={workers}, len={len}, random={random}, level={level}");
                }
                let stream = bald_test_support_par::install(&pool, |par| zstd(par, &data));
                let (mut source, mut decoded) = (&stream[..], Vec::new());
                while !source.is_empty() {
                    let mut frame = ruzstd::decoding::StreamingDecoder::new(&mut source).unwrap();
                    frame.read_to_end(&mut decoded).unwrap();
                }
                assert!(decoded == data, "zstd: workers={workers}, len={len}, random={random}");
            }
        }
    }
}

#[test]
fn empty_zlib_streams_are_valid_at_every_level() {
    for level in 0..=255 {
        let stream = bald_test_support_par::par(|par| zlib(par, &[], level));
        assert!(miniz_oxide::inflate::decompress_to_vec_zlib(&stream).unwrap().is_empty(), "level {level}");
    }
    // Header, one empty final stored block, and Adler-32 of nothing.
    assert_eq!(
        bald_test_support_par::par(|par| zlib(par, &[], 0)),
        [0x78, 0x01, 0x01, 0x00, 0x00, 0xff, 0xff, 0x00, 0x00, 0x00, 0x01]
    );
}

// The in-process checks use ruzstd for both encoding and decoding.
// Exercise the emitted stream with the independent reference decoder.
#[test]
fn reference_zstd_decodes_every_shard_and_detects_damaged_frames() {
    use std::io::{ErrorKind, Seek, Write};
    use std::process::{Command, Output};

    fn decode(stream: &[u8]) -> Output {
        let mut input = tempfile::tempfile().unwrap();
        input.write_all(stream).unwrap();
        input.rewind().unwrap();
        Command::new("zstd").args(["-qdc"]).stdin(input).output().unwrap()
    }

    fn reject(stream: &[u8], damage: &str) {
        let status = decode(stream).status;
        assert!(status.code().is_some_and(|code| code != 0), "{damage}, {} bytes: {status}", stream.len());
    }

    match Command::new("zstd").arg("--version").output() {
        Ok(output) => assert!(output.status.success(), "zstd failed: {output:?}"),
        Err(error) if error.kind() == ErrorKind::NotFound => {
            eprintln!("skipping: zstd unavailable");
            return;
        }
        Err(error) => panic!("cannot run zstd: {error}"),
    }

    let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
    let encode = |bytes: &[u8]| bald_test_support_par::install(&pool, |par| zstd(par, bytes));
    for len in [0, SHARD - 1, SHARD, SHARD + 1, 2 * SHARD + 17] {
        let bytes = data(len, len == SHARD || len > 2 * SHARD);
        let mut stream = encode(&bytes);
        let result = decode(&stream);
        assert!(result.status.success(), "len {len}: {}", String::from_utf8_lossy(&result.stderr));
        assert!(result.stdout == bytes, "len {len}");
        reject(&stream[..stream.len() - 1], "truncated frame");
        // Each frame carries a content checksum, including the empty frame.
        let last = stream.len() - 1;
        stream[last] ^= 1;
        reject(&stream, "corrupt final checksum");
        stream[last] ^= 1;

        // Damage the second frame if present. Accepting the first frame
        // alone would leave a plausible, incomplete debug section.
        let at = if len > SHARD { encode(&bytes[..SHARD]).len() } else { 0 };
        assert_eq!(stream[at..at + 4], [0x28, 0xb5, 0x2f, 0xfd]);
        stream[at] ^= 1;
        reject(&stream, "corrupt magic");
    }
}
