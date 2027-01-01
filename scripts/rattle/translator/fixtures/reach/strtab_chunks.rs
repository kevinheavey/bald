use bald_elf_abi::Sym;
use bald_output_digest::{DIGEST_CHUNK, digest_chunk_partial};
use bald_output_strtab::write;
use bald_par::Par;
use bytemuck::Zeroable;

fn main() {
    let mut storage = Vec::new();
    for i in 0..4096usize {
        let n = if i == 1024 { DIGEST_CHUNK + 23 } else { (i * 379) % 1511 };
        storage.push(vec![(i % 255 + 1) as u8; n]);
    }
    let mut entries = Vec::new();
    let mut expected = vec![0u8];
    let mut offsets = Vec::new();
    for name in &storage {
        offsets.push(expected.len());
        entries.push((Sym::zeroed(), name.as_slice()));
        expected.extend_from_slice(name);
        expected.push(0);
    }
    let mut units = Vec::new();
    for (i, part) in entries.chunks(257).enumerate() {
        units.push((offsets[i * 257], part));
    }
    for workers in [1, 2, 4] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        // Aligned output, unaligned output, and a split at the end of a name.
        for (offset, shift) in [(0usize, 0usize), (17, 1), (DIGEST_CHUNK - 1, 15)] {
            for hash in [false, true] {
                let mut region = vec![u128::MAX; expected.len().div_ceil(16) + 4];
                let bytes: &mut [u8] = bytemuck::cast_slice_mut(&mut region);
                let start = 16 + shift;
                let end = start + expected.len();
                let (chunks, partials) =
                    Par::install(&pool, |par| write(par, &units, &mut bytes[start..end], offset, hash));
                assert_eq!(&bytes[start..end], expected.as_slice());
                assert!(bytes[..start].iter().chain(&bytes[end..]).all(|&b| b == 255));
                assert_eq!(chunks.start, offset.div_ceil(DIGEST_CHUNK));
                assert_eq!(chunks.end, (offset + expected.len()) / DIGEST_CHUNK);
                assert_eq!(partials.len(), if hash { chunks.len() } else { 0 });
                for (i, partial) in partials.iter().enumerate() {
                    let rank = chunks.start + i;
                    let at = rank * DIGEST_CHUNK - offset;
                    assert_eq!(*partial, digest_chunk_partial(rank, &expected[at..at + DIGEST_CHUNK]));
                }
            }
        }
    }
    println!("units {} bytes {}", units.len(), expected.len());
}
