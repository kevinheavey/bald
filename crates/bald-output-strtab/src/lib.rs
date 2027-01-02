//! A large `.strtab` assembled one digest chunk at a time.
//!
//! Symbol units copied each name straight into the output mapping: every
//! store missed the cache, read its line for ownership, and the digest then
//! read all of it back. Here each 1 MiB digest chunk of the table gathers
//! its names into a cache-resident staging buffer, is hashed there, and is
//! copied out with non-temporal stores. The units write only the entries.
#[cfg(test)]
use bald_elf_abi::Sym;
use bald_layout_locals::LocalChunk;
use bald_output_digest::{DIGEST_CHUNK, DigestPartial, digest_chunk_partial};
use rayon::prelude::*;

/// A symbol unit's names: where they start in `.strtab`, and the entries.
pub type NameUnit<'link> = (usize, LocalChunk<'link>);

thread_local! {
    static STAGING: std::cell::RefCell<Vec<u128>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// Write `.strtab` (the `strings` bytes at file offset `offset`) from
/// `units`. Returns the digest chunks wholly inside it, and their partials
/// when `hash`; the rest of the table is written with ordinary stores.
pub fn write(
    par: &bald_par::Par,
    units: &[NameUnit<'_>],
    strings: &mut [u8],
    offset: usize,
    hash: bool,
) -> (std::ops::Range<usize>, Vec<DigestPartial>) {
    let end = offset + strings.len();
    let chunks = offset.div_ceil(DIGEST_CHUNK)..end / DIGEST_CHUNK;
    // Pieces of the table, as (start, end) table offsets: the partial chunk
    // at each end, then every whole chunk.
    let head = (chunks.start * DIGEST_CHUNK).min(end) - offset;
    let tail = (chunks.end * DIGEST_CHUNK).max(offset + head) - offset;
    for (lo, hi) in [(0, head), (tail, strings.len())] {
        if lo < hi {
            gather(units, lo, &mut strings[lo..hi]);
        }
    }
    let partials = par
        .chunks_exact_mut(&mut strings[head..tail], DIGEST_CHUNK)
        .enumerate()
        .map(|(index, out)| {
            let chunk = chunks.start + index;
            let lo = head + index * DIGEST_CHUNK;
            STAGING.with(|cell| {
                let mut staging = cell.borrow_mut();
                staging.resize(DIGEST_CHUNK / 16, 0);
                let bytes: &mut [u8] = bytemuck::cast_slice_mut(staging.as_mut_slice());
                gather(units, lo, bytes);
                let partial = hash.then(|| digest_chunk_partial(chunk, bytes));
                stream(out, bytes);
                partial
            })
        })
        .collect::<Vec<_>>();
    (chunks, partials.into_iter().flatten().collect())
}

/// Fill `out` with the table bytes from table offset `lo`: each entry's
/// name and NUL, the leading NUL at offset zero.
fn gather(units: &[NameUnit<'_>], lo: usize, out: &mut [u8]) {
    let hi = lo + out.len();
    let mut at = 0;
    if lo == 0 && !out.is_empty() {
        out[0] = 0;
        at = 1;
    }
    // The last unit starting at or before the first byte wanted.
    let first = units.partition_point(|&(start, _)| start <= lo + at).saturating_sub(1);
    for &(start, entries) in &units[first..] {
        if start >= hi {
            break;
        }
        let mut position = start;
        for index in 0..entries.len() {
            let name = entries.name(index).unwrap();
            let next = position + name.len() + 1;
            if next > lo + at {
                if let Some(ahead) = entries.name(index + 16) {
                    bald_parallel_write::prefetch_read(ahead);
                }
                // The overlap of this entry's bytes with what is still wanted.
                let from = (lo + at).max(position);
                let to = next.min(hi);
                let name_to = to.min(position + name.len());
                if from < name_to {
                    out[from - lo..name_to - lo].copy_from_slice(&name[from - position..name_to - position]);
                }
                if to == next {
                    out[next - 1 - lo] = 0;
                }
                at = to - lo;
                if at == out.len() {
                    return;
                }
            }
            position = next;
        }
    }
}

/// Write the staged chunk without allocating cache lines for the output.
fn stream(out: &mut [u8], bytes: &[u8]) {
    assert_eq!(out.len(), bytes.len());
    #[cfg(target_arch = "x86_64")]
    {
        use core::arch::x86_64::{__m128i, _mm_sfence, _mm_stream_si128};
        if let Ok(words) = bytemuck::try_cast_slice_mut::<u8, __m128i>(out) {
            for (to, from) in words.iter_mut().zip(bytes.as_chunks::<16>().0) {
                // SAFETY: SSE2 is baseline on x86-64. Each destination is
                // exclusively borrowed and aligned for a full vector.
                unsafe { _mm_stream_si128(to, bytemuck::cast(*from)) };
            }
            // SAFETY: SSE is baseline on x86-64. Finish writes before publication.
            unsafe { _mm_sfence() };
            return;
        }
    }
    out.copy_from_slice(bytes);
}

/// A string table at least this large is hashed and discarded by one
/// background thread once written: its dirty pages then leave the mapping
/// without the workers contending on the file's page-cache lock.
pub const MIN: u64 = 64 << 20;

/// Run the rest of the writer alongside the pass over the complete
/// digest chunks of a shared file mapping. The worker cannot outlive
/// `bytes`, even when the writer returns an error or unwinds.
pub fn with_background<T>(
    bytes: &[u8],
    first: usize,
    pages: Option<bald_output_unmap::pages::FilePages<'_>>,
    hash: bool,
    write: impl FnOnce() -> T,
) -> std::thread::Result<(T, Vec<DigestPartial>)> {
    assert!(bytes.len().is_multiple_of(DIGEST_CHUNK));
    alongside(write, || {
        let mut partials = Vec::with_capacity(if hash { bytes.len() / DIGEST_CHUNK } else { 0 });
        for (i, chunk) in bytes.as_chunks::<DIGEST_CHUNK>().0.iter().enumerate() {
            if hash {
                partials.push(digest_chunk_partial(first + i, chunk));
            }
            if let Some(pages) = pages {
                pages.discard(chunk);
            }
        }
        partials
    })
}

fn alongside<T, U: Send>(write: impl FnOnce() -> T, worker: impl FnOnce() -> U + Send) -> std::thread::Result<(T, U)> {
    std::thread::scope(|scope| {
        let handle = bald_execution::threads::spawn_scoped(scope, worker);
        let result = write();
        handle.join().map(|output| (result, output))
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use bytemuck::Zeroable;

    #[test]
    fn streaming_respects_slice_edges_at_every_alignment() {
        let bytes: [u8; 112] = std::array::from_fn(|i| (i * 73 + 17) as u8);
        let mut out = [91; 128];
        for offset in 0..16 {
            for len in 0..=80 {
                let start = 16 + offset;
                let src = &bytes[15 - offset..][..len];
                out.fill(91);
                stream(&mut out[start..start + len], src);
                assert_eq!(&out[start..start + len], src);
                assert!(out[..start].iter().chain(&out[start + len..]).all(|&b| b == 91));
            }
        }
    }

    #[test]
    fn worker_finishes_on_an_early_error_or_unwind() {
        for unwind in [false, true] {
            let mut finished = false;
            let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let (send, receive) = std::sync::mpsc::channel::<()>();
                alongside(
                    move || {
                        let _release_on_exit = send;
                        assert!(!unwind, "writer panicked");
                        Err::<(), _>("writer failed")
                    },
                    || {
                        // Wait for the foreground closure to exit.
                        assert!(receive.into_iter().next().is_none());
                        finished = true;
                    },
                )
                .unwrap()
                .0
            }));
            assert!(finished);
            if unwind {
                assert!(result.is_err());
            } else {
                assert_eq!(result.unwrap(), Err("writer failed"));
            }
        }
    }

    #[test]
    fn worker_panic_is_reported() {
        assert!(alongside(|| (), || panic!("worker failed")).is_err());
    }

    #[test]
    fn partial_chunks_leave_the_surrounding_file_untouched() {
        let entries = [(Sym::zeroed(), b"abc".as_slice()), (Sym::zeroed(), b"def".as_slice())];
        let units = [(1, LocalChunk::Full(&entries))];
        for offset in [0, 17, DIGEST_CHUNK - 9, DIGEST_CHUNK - 3, DIGEST_CHUNK] {
            let mut image = [0xaa; 11];
            let (chunks, partials) =
                bald_test_support_par::par(|par| write(par, &units, &mut image[1..10], offset, true));
            assert!(chunks.is_empty());
            assert!(partials.is_empty());
            assert_eq!(&image, b"\xaa\0abc\0def\0\xaa");
        }
    }

    #[test]
    fn staged_table_matches_the_plain_concatenation_and_its_digest() {
        // Names of varied lengths, in units of varied sizes, spanning several
        // digest chunks from an unaligned file offset.
        let names: Vec<Vec<u8>> =
            (0..90_000u32).map(|i| format!("_ZN{}name{}E", "x".repeat((i % 61) as usize), i).into_bytes()).collect();
        let entries: Vec<(Sym, &[u8])> = names.iter().map(|name| (Sym::zeroed(), name.as_slice())).collect();
        let mut expected = vec![0u8];
        let mut units = Vec::new();
        let mut at = 0;
        for size in [1usize, 7, 4096, 333, 50_000].iter().cycle() {
            if at == entries.len() {
                break;
            }
            let end = (at + size).min(entries.len());
            units.push((expected.len(), LocalChunk::Full(&entries[at..end])));
            for (_, name) in &entries[at..end] {
                expected.extend_from_slice(name);
                expected.push(0);
            }
            at = end;
        }
        let offset = 3 * 4096 + 17;
        // Laid out as in a mapping: file offset zero is 16-byte aligned.
        let mut image = vec![0xaaaa_aaaa_aaaa_aaaa_aaaa_aaaa_aaaa_aaaau128; (offset + expected.len()).div_ceil(16)];
        let image: &mut [u8] = bytemuck::cast_slice_mut(image.as_mut_slice());
        let strings = &mut image[offset..offset + expected.len()];
        let (chunks, partials) = bald_test_support_par::par(|par| write(par, &units, strings, offset, true));
        assert!(*strings == *expected);
        assert!(chunks.len() >= 2);
        assert_eq!(partials.len(), chunks.len());
        let mut file = vec![0u8; offset];
        file.extend_from_slice(&expected);
        for (chunk, partial) in chunks.zip(partials) {
            let bytes = &file[chunk * DIGEST_CHUNK..(chunk + 1) * DIGEST_CHUNK];
            assert!(partial == digest_chunk_partial(chunk, bytes));
        }
    }
}
