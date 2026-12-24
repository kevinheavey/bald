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
fn zstd_frames_keep_the_parallel_decoder_header_at_the_window_boundary() {
    let window = 128 << 10;
    let (one, four) = (pool(1), pool(4));
    for len in [window - 1, window, window + 1, SHARD, SHARD + 1, SHARD + window - 1, SHARD + window] {
        for random in [false, true] {
            let bytes = data(len, random);
            let stream = bald_test_support_par::install(&four, |par| zstd(par, &bytes));
            let mut rest = &stream[..];
            for shard in bytes.chunks(SHARD) {
                let frame = bald_test_support_par::install(&one, |par| zstd(par, shard));
                // No dictionary or content size, a checksum and a 128 KiB window.
                assert!(frame.starts_with(b"\x28\xb5\x2f\xfd\x04\x38"), "shard size {}", shard.len());
                rest = rest.strip_prefix(&frame[..]).expect("worker-dependent zstd frame");
                let mut decoded = Vec::new();
                ruzstd::decoding::StreamingDecoder::new(&frame[..]).unwrap().read_to_end(&mut decoded).unwrap();
                assert!(decoded == shard, "shard size {}", shard.len());
                #[cfg(feature = "native-zstd")]
                {
                    let mut native = Vec::with_capacity(shard.len());
                    zstd_safe::decompress(&mut native, &frame).unwrap();
                    assert!(native == shard, "shard size {}", shard.len());
                }
            }
            assert!(rest.is_empty());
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

// Cover block and shard boundaries plus reproducible, irregular lengths.
// Every full shard is distinct, even for mostly repetitive input.
fn samples() -> impl Iterator<Item = Vec<u8>> {
    let edges = [0, 1, 31744, 31745, 31746, 65535, 65536, SHARD - 1, SHARD, SHARD + 1, 2 * SHARD, 3 * SHARD + 17];
    let mut seed = 0x14f09a3cu32;
    let irregular = (0..6).map(move |_| {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        seed as usize % (3 * SHARD)
    });
    edges.into_iter().chain(irregular).enumerate().map(|(case, len)| {
        let mut bytes = data(len, case % 2 == 0);
        for (index, shard) in bytes.chunks_mut(SHARD).enumerate() {
            shard[0] ^= index as u8;
        }
        bytes
    })
}

fn pool(workers: usize) -> rayon::ThreadPool {
    rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap()
}

fn available(tool: &str) -> bool {
    match std::process::Command::new(tool).arg("--version").output() {
        Ok(output) => {
            assert!(output.status.success(), "{tool} failed: {output:?}");
            true
        }
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
            eprintln!("skipping: independent decoder: {tool} unavailable");
            false
        }
        Err(error) => panic!("cannot run {tool}: {error}"),
    }
}

// Python's system zlib is independent of miniz_oxide. Send all pairs to
// one process so the cost of starting Python is independent of case count.
#[test]
fn reference_zlib_checks_the_complete_stream() {
    use std::io::{Seek, Write};
    if !available("python3") {
        return;
    }
    let (one, four) = (pool(1), pool(4));
    let mut pairs = tempfile::tempfile().unwrap();
    for bytes in samples() {
        for level in [0, 1, 6, 9] {
            let encode = |pool| bald_test_support_par::install(pool, |par| zlib(par, &bytes, level));
            let stream = encode(&four);
            assert!(stream == encode(&one), "worker-dependent zlib stream, len {}, level {level}", bytes.len());
            for part in [&bytes, &stream] {
                pairs.write_all(&(part.len() as u64).to_le_bytes()).unwrap();
                pairs.write_all(part).unwrap();
            }
        }
    }
    pairs.rewind().unwrap();
    let result = std::process::Command::new("python3")
        .args(["-I", "-c", include_str!("reference_zlib.py")])
        .stdin(pairs)
        .output()
        .unwrap();
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
}

// Decoding a prefix of whole frames can succeed. Require the complete
// original bytes as well as successful decompression.
#[test]
fn reference_zstd_decodes_every_shard_and_detects_damaged_frames() {
    use std::io::{Seek, Write};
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

    if !available("zstd") {
        return;
    }
    let (one, four) = (pool(1), pool(4));
    for bytes in samples() {
        let len = bytes.len();
        let encode = |data: &[u8]| bald_test_support_par::install(&one, |par| zstd(par, data));
        let mut stream = bald_test_support_par::install(&four, |par| zstd(par, &bytes));
        assert!(stream == encode(&bytes), "worker-dependent zstd stream, len {len}");
        let result = decode(&stream);
        assert!(result.status.success(), "len {len}: {}", String::from_utf8_lossy(&result.stderr));
        assert!(result.stdout == bytes, "len {len}");

        let mut start = 0;
        for offset in (0..len.max(1)).step_by(SHARD) {
            let shard = &bytes[offset..len.min(offset + SHARD)];
            let end = if len <= SHARD { stream.len() } else { start + encode(shard).len() };
            let frame = decode(&stream[start..end]);
            assert!(frame.status.success() && frame.stdout == shard, "bad frame at {offset}, len {len}");
            reject(&stream[..end - 1], "truncated frame");
            for (at, damage) in [(start, "corrupt magic"), (end - 1, "corrupt checksum")] {
                stream[at] ^= 1;
                reject(&stream, damage);
                stream[at] ^= 1;
            }
            start = end;
        }
        assert_eq!(start, stream.len());
    }
}
