use anyhow::{Context, Result, bail, ensure};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_error::implementation::integer_context as int_context;
use bald_pdb_model::push32;
use rayon::prelude::*;
use std::num::NonZeroU32;

pub const SIGNATURE: &[u8; 32] = b"Microsoft C/C++ MSF 7.00\r\n\x1aDS\0\0\0";
pub const BLOCK_SIZES: [usize; 7] = [512, 1024, 2048, 4096, 8192, 16384, 32768];

// Match LLVM's supported file-size bounds, including its conservative bounds
// for 16 KiB and 32 KiB pages. Individual streams remain limited to < 4 GiB.
const FORMATS: [(usize, u64); 4] =
    [(4096, u32::MAX as u64), (8192, u32::MAX as u64 * 2), (16384, u32::MAX as u64 * 3), (32768, u32::MAX as u64 * 4)];

pub fn choose_block_size(sizes: &[usize]) -> Result<usize> {
    select_format(sizes).map_err(anyhow::Error::msg)
}

#[inline(always)]
fn select_format(sizes: &[usize]) -> Result<usize, &'static str> {
    if sizes.len() > u32::MAX as usize {
        return Err("PDB stream count exceeds u32");
    }
    if sizes.iter().any(|&size| size >= u32::MAX as usize) {
        return Err("PDB stream exceeds the maximum present-stream size");
    }
    for (block_size, maximum) in FORMATS {
        let data_blocks = sizes.iter().try_fold(0u64, |sum, &size| {
            sum.checked_add(size.div_ceil(block_size) as u64).ok_or("PDB block count overflow")
        })?;
        let directory_size = 4 + sizes.len() as u64 * 4 + data_blocks * 4;
        let directory_blocks = directory_size.div_ceil(block_size as u64);
        if directory_blocks > block_size as u64 / 4 {
            continue;
        }
        // Every interval reserves slots 1 and 2. Start after the superblock,
        // first FPM pair and directory map; reserve additional pairs as needed.
        let payload = data_blocks + directory_blocks;
        let usable = block_size as u64 - 2;
        let extra_fpm_pairs = payload / usable;
        let total_blocks = 4 + payload + 2 * extra_fpm_pairs;
        if total_blocks * block_size as u64 <= maximum {
            return Ok(block_size);
        }
    }
    Err("PDB exceeds supported MSF page-size or directory limits")
}

/// Check the width once before allocating page lists for a sequence of streams.
pub fn block_width(size: usize) -> Result<NonZeroU32> {
    u32::try_from(size).ok().and_then(NonZeroU32::new).context("invalid PDB block size")
}

/// MSF reserves two free-page-map slots in every block-size interval,
/// including intervals whose FPM data is not needed yet.
#[inline]
pub fn allocate_blocks(next: &mut u32, count: u32, block_size: NonZeroU32) -> Result<Vec<u32>> {
    allocate_to(next, count, block_size)
}

// Keep the run representation until the output list consumes it.
trait BlockList: Sized {
    fn reserve(count: u32) -> Self;
    fn page(&mut self, page: u32);
    fn run(&mut self, pages: std::ops::Range<u32>);
}

impl BlockList for Vec<u32> {
    #[inline(always)]
    fn reserve(count: u32) -> Self {
        Vec::with_capacity(count as usize)
    }
    #[inline(always)]
    fn page(&mut self, page: u32) {
        self.push(page);
    }
    #[inline(always)]
    fn run(&mut self, pages: std::ops::Range<u32>) {
        self.extend(pages);
    }
}

#[inline(always)]
fn allocate_to<B: BlockList>(next: &mut u32, count: u32, block_size: NonZeroU32) -> Result<B> {
    if count > 16 && block_size.get() >= 512 {
        return allocate_runs(next, count, block_size).context("PDB block count overflow");
    }
    let mut blocks = B::reserve(count);
    if block_size.is_power_of_two() {
        // Supported MSF sizes are powers of two. Tiny page lists need no
        // division either, while arbitrary public-API inputs keep modulo.
        allocate_small(next, count, &mut blocks, |page| page & (block_size.get() - 1))
            .context("PDB block count overflow")?;
    } else {
        allocate_small(next, count, &mut blocks, |page| page % block_size).context("PDB block count overflow")?;
    }
    Ok(blocks)
}

#[inline]
fn allocate_small(next: &mut u32, count: u32, blocks: &mut impl BlockList, residue: impl Fn(u32) -> u32) -> Option<()> {
    for _ in 0..count {
        let residue = residue(*next);
        if matches!(residue, 1 | 2) {
            *next = next.checked_add(3 - residue)?;
        }
        blocks.page(*next);
        *next = next.checked_add(1)?;
    }
    Some(())
}

// Extend whole consecutive runs between the two reserved FPM slots. Keep
// small allocations on their existing path, without the run-planning setup.
#[inline]
fn allocate_runs<B: BlockList>(next: &mut u32, count: u32, block_size: NonZeroU32) -> Option<B> {
    let mut blocks = B::reserve(count);
    let mut left = count;
    while left != 0 {
        let mut residue = *next % block_size;
        if matches!(residue, 1 | 2) {
            *next = next.checked_add(3 - residue)?;
            residue = 3;
        }
        // Slot zero belongs to the preceding run; slots one and two are gaps.
        let available = if residue == 0 { 1 } else { block_size.get() - residue + 1 };
        let run = left.min(available).min(u32::MAX - *next);
        // On overflow the old page loop advances next to MAX before failing.
        // Its final unreturnable page need not be appended to this temporary.
        if run == 0 {
            return None;
        }
        let end = *next + run;
        blocks.run(*next..end);
        *next = end;
        left -= run;
    }
    Some(blocks)
}

pub fn build_msf(par: &bald_par::Par, streams: &[Vec<u8>]) -> Result<Vec<u8>> {
    let sizes: Vec<usize> = streams.iter().map(Vec::len).collect();
    let block_size = choose_block_size(&sizes)?;
    build_msf_with_block_size(par, streams, block_size)
}

pub fn build_msf_with_block_size(par: &bald_par::Par, streams: &[Vec<u8>], block_size: usize) -> Result<Vec<u8>> {
    let mut output = Vec::new();
    write_msf(par, streams, Some(block_size), &mut |size, populate| {
        output.resize(size, 0);
        populate(&mut output)
    })?;
    Ok(output)
}

pub fn write_msf(
    par: &bald_par::Par,
    streams: &[impl AsRef<[u8]> + Sync],
    block_size: Option<usize>,
    writer: &mut bald_pdb_model::OutputWriter<'_>,
) -> Result<()> {
    write(par, streams, block_size, None, writer)
}

/// `write_msf`, with a hash of the streams' contents as the GUID in the
/// information stream, stream 1, whatever it had there: returns that GUID.
/// Each part is hashed by the worker that copied it, from its caches.
pub fn write_msf_with_guid(
    par: &bald_par::Par,
    streams: &[impl AsRef<[u8]> + Sync],
    block_size: Option<usize>,
    writer: &mut bald_pdb_model::OutputWriter<'_>,
) -> Result<[u8; 16]> {
    let mut guid = [0; 16];
    write(par, streams, block_size, Some(&mut guid), writer)?;
    Ok(guid)
}

/// Where the information stream keeps the GUID.
const GUID: std::ops::Range<usize> = 12..28;

type Digest = [u8; 16];

fn digest(bytes: &[u8]) -> Digest {
    twox_hash::XxHash3_128::oneshot(bytes).to_le_bytes()
}

/// The blocks to a part, which one worker copies and hashes.
const PART: usize = 128;

fn write(
    par: &bald_par::Par,
    streams: &[impl AsRef<[u8]> + Sync],
    block_size: Option<usize>,
    mut guid: Option<&mut [u8; 16]>,
    writer: &mut bald_pdb_model::OutputWriter<'_>,
) -> Result<()> {
    let block_size = match block_size {
        Some(size) => size,
        None => choose_block_size(&streams.iter().map(|stream| stream.as_ref().len()).collect::<Vec<_>>())?,
    };
    ensure!(BLOCK_SIZES.contains(&block_size), "unsupported PDB page size: {block_size}");
    let width = block_width(block_size)?;
    u32::try_from(streams.len()).map_err(|e| int_context(e, "PDB stream count exceeds u32"))?;
    let stream_sizes: Vec<u32> = streams
        .iter()
        .map(|stream| {
            let size = u32::try_from(stream.as_ref().len()).map_err(|e| int_context(e, "PDB stream exceeds 4 GiB"))?;
            ensure!(size != u32::MAX, "PDB stream size uses the absent-stream sentinel");
            Ok(size)
        })
        .collect::<Result<_>>()?;
    let mut next_block = 4u32; // superblock, two FPM blocks, directory map
    let mut stream_blocks = Vec::with_capacity(streams.len());
    for stream in streams {
        let count = stream.as_ref().len().div_ceil(block_size);
        let count = u32::try_from(count).map_err(|e| int_context(e, "PDB stream block count exceeds u32"))?;
        stream_blocks.push(allocate_blocks(&mut next_block, count, width)?);
    }

    let stream_size_bytes = streams.len().checked_mul(4).context("PDB stream-size directory overflows usize")?;
    let block_entries = stream_blocks.iter().try_fold(0usize, |count, blocks| {
        count.checked_add(blocks.len()).context("PDB block directory overflows usize")
    })?;
    let block_bytes = block_entries.checked_mul(4).context("PDB block directory overflows usize")?;
    let directory_size = 4usize
        .checked_add(stream_size_bytes)
        .and_then(|size| size.checked_add(block_bytes))
        .context("PDB stream directory overflows usize")?;
    let encoded_directory_size =
        u32::try_from(directory_size).map_err(|e| int_context(e, "PDB stream directory exceeds 4 GiB"))?;
    let directory_count = directory_size.div_ceil(block_size);
    if directory_count > block_size / 4 {
        bail!("PDB stream directory is too large for one block map");
    }
    let directory_count =
        u32::try_from(directory_count).map_err(|e| int_context(e, "PDB directory block count exceeds u32"))?;
    let directory_blocks = allocate_blocks(&mut next_block, directory_count, width)?;
    let block_count = usize::try_from(next_block).map_err(|e| int_context(e, "PDB block count exceeds usize"))?;

    let output_size = block_count.checked_mul(block_size).context("PDB output size overflows usize")?;
    let maximum =
        FORMATS.iter().find(|&&(size, _)| size == block_size).map_or(u32::MAX as u64, |&(_, maximum)| maximum);
    ensure!(output_size as u64 <= maximum, "PDB exceeds the requested page size's maximum file size");
    writer(output_size, &mut |out: &mut [u8]| {
        ensure!(out.len() == output_size, "PDB writer returned an incorrectly sized buffer");
        let hashed = guid.is_some();
        let mut digests: Vec<Digest> = Vec::new();
        if output_size >= 4 * 1024 * 1024 && rayon::current_num_threads() > 1 {
            // The block allocator advances across streams. Split each job's
            // whole span from the unused output tail, including any reserved
            // free-page-map blocks. The copy loop skips those gaps.
            let mut rest = &mut out[..];
            let mut offset = 0;
            let mut jobs = Vec::new();
            for (stream, blocks) in streams.iter().zip(&stream_blocks) {
                for (src, pages) in stream.as_ref().chunks(block_size * PART).zip(blocks.chunks(PART)) {
                    let start = pages[0] as usize * block_size;
                    let end = (*pages.last().unwrap() as usize + 1) * block_size;
                    let (span, tail) = rest.split_at_mut(end - offset);
                    jobs.push((src, pages, &mut span[start - offset..], Digest::default()));
                    rest = tail;
                    offset = end;
                }
            }
            let write = |(stream, blocks, out, hash): &mut (&[u8], &[u32], &mut [u8], Digest)| {
                copy_stream(out, stream, blocks, blocks[0], block_size);
                if hashed {
                    *hash = digest(stream);
                }
            };
            // On Linux a smaller PDB is copied to the heap (`write_pdb_into`).
            if cfg!(windows) || cfg!(target_os = "linux") && output_size >= 16 << 20 {
                // Bound mapped-page fault concurrency. On Windows, more writers
                // can spend substantially more CPU time contending in the
                // kernel; a 9950X (32 threads) copies Debug clang's 1.1 GB PDB
                // fastest with 8, and a 7700X (16) O3DE's 1.2 GB one with 8,
                // not 4. Writers take contiguous grains, eight per writer, as
                // they finish rather than one equal byte share each: a share
                // whose pages fault slowly (in Chromium's 6.8 GB PDB) left two
                // writers copying alone for half the write. Grains, not single
                // jobs, keep each writer's faults in its own page tables:
                // interleaved 1 MiB jobs slowed Clang's write by half. On Linux 6.8
                // (ext4), a 2.3 GB PDB took 382 ms with 8 writers, 535 with 4 and
                // 652 with 24.
                let writers = (rayon::current_num_threads() / 2).clamp(4, 8);
                let grains = balanced_batches(jobs.iter().map(|(stream, ..)| stream.len()), writers * 8);
                write_batches(par, &mut jobs, grains, writers, write);
            } else {
                par.iter_mut(&mut jobs).for_each(write);
            }
            digests.extend(jobs.iter().map(|&(.., hash)| hash));
        } else {
            copy_streams(out, streams, &stream_blocks, block_size);
            if hashed {
                let parts = streams.iter().flat_map(|stream| stream.as_ref().chunks(block_size * PART));
                digests.extend(parts.map(digest));
            }
        }
        if let Some(guid) = &mut guid {
            // The parts' own sizes follow from the streams'.
            let sizes: Vec<u8> = stream_sizes.iter().flat_map(|size| size.to_le_bytes()).collect();
            **guid = digest(&[digests.as_flattened(), &sizes].concat());
            let info = stream_blocks.get(1).and_then(|blocks| blocks.first()).context("a PDB has no GUID")?;
            ensure!(stream_sizes[1] as usize >= GUID.end, "a PDB's information stream is too short for a GUID");
            out[*info as usize * block_size..][GUID].copy_from_slice(&**guid);
        }

        let directory = encode_directory(&stream_sizes, &stream_blocks, directory_size);
        copy_stream(out, &directory, &directory_blocks, 0, block_size);
        // Last: the free-page maps lie among the streams' pages, which the
        // parallel copies have faulted in by now. Before them, one thread took
        // 70 ms to fault the maps of Debug Clang's 1.1 GB PDB in 2 MiB folios.
        write_front(out, width.get(), next_block, encoded_directory_size, &directory_blocks);
        Ok(())
    })
}

/// Write what comes before the streams: the header, the free-page maps and
/// the list of the directory's blocks.
fn write_front(out: &mut [u8], width: u32, block_count: u32, directory_size: u32, directory_blocks: &[u32]) {
    let block_size = width as usize;
    out[..32].copy_from_slice(SIGNATURE);
    Le::put_at::<u32>(out, 32, width);
    Le::put_at::<u32>(out, 36, 2); // active free-block map
    Le::put_at::<u32>(out, 40, block_count);
    Le::put_at::<u32>(out, 44, directory_size);
    Le::put_at::<u32>(out, 52, 3); // directory block-map block
    mark_maps_free(out, block_count as usize, block_size);
    mark_pages_used(out, block_count as usize, block_size);
    for (i, &block) in directory_blocks.iter().enumerate() {
        Le::put_at::<u32>(out, 3 * block_size + i * 4, block);
    }
}

/// Set every bit of the free-page maps.
fn mark_maps_free(out: &mut [u8], block_count: usize, block_size: usize) {
    let mut interval = 0;
    while interval < block_count {
        for slot in [1, 2] {
            let block = interval + slot;
            if block < block_count {
                out[block * block_size..(block + 1) * block_size].fill(0xff);
            }
        }
        interval += block_size;
    }
}

/// Copy `stream` to its `blocks`, where `out` starts at block `base`. Each run
/// of adjacent blocks takes one copy.
fn copy_stream(out: &mut [u8], stream: &[u8], blocks: &[u32], base: u32, block_size: usize) {
    let mut first = 0;
    while first < blocks.len() {
        let mut end = first + 1;
        while end < blocks.len() && blocks[end] == blocks[end - 1] + 1 {
            end += 1;
        }
        let chunk = &stream[first * block_size..(end * block_size).min(stream.len())];
        let at = (blocks[first] - base) as usize * block_size;
        out[at..at + chunk.len()].copy_from_slice(chunk);
        first = end;
    }
}

fn copy_streams(out: &mut [u8], streams: &[impl AsRef<[u8]>], stream_blocks: &[Vec<u32>], block_size: usize) {
    for (stream, blocks) in streams.iter().zip(stream_blocks) {
        copy_stream(out, stream.as_ref(), blocks, 0, block_size);
    }
}

/// The directory: the number of streams, their sizes and then their blocks.
fn encode_directory(sizes: &[u32], stream_blocks: &[Vec<u32>], capacity: usize) -> Vec<u8> {
    let mut directory = Vec::with_capacity(capacity);
    push32(&mut directory, sizes.len() as u32);
    for &size in sizes {
        push32(&mut directory, size);
    }
    for blocks in stream_blocks {
        for &block in blocks {
            push32(&mut directory, block);
        }
    }
    directory
}

// Both free-page maps describe every page in a freshly allocated image.
#[inline]
fn mark_pages_used(out: &mut [u8], block_count: usize, block_size: usize) {
    let span = block_size * 8;
    for interval in 0..block_count.div_ceil(span) {
        let used = (block_count - interval * span).min(span);
        let whole = used / 8;
        let tail = used % 8;
        for slot in [1, 2] {
            let at = (interval * block_size + slot) * block_size;
            if whole != 0 {
                out[at..at + whole].fill(0);
            }
            if tail != 0 {
                // Preserve the unused high bits of the last byte.
                out[at + whole] &= u8::MAX << tail;
            }
        }
    }
}

// Claim disjoint batches in order. Release the lock before faulting in
// or copying any bytes, so each writer can make progress independently.
fn write_batches<T: Send>(
    par: &bald_par::Par,
    mut jobs: &mut [T],
    grains: Vec<std::ops::Range<usize>>,
    writers: usize,
    write: impl Fn(&mut T) + Sync,
) {
    let queue = bald_par::Mutex::new(
        grains
            .into_iter()
            .map(move |grain| jobs.split_off_mut(..grain.len()).expect("batches partition all stream jobs")),
    );
    par.into_iter(0..writers).for_each(|_| {
        while let Some(batch) = queue.with(Iterator::next) {
            batch.iter_mut().for_each(&write);
        }
    });
}

/// Partition contiguous jobs by payload bytes, rather than job count: module
/// streams vary from a handful of bytes to hundreds of full-size chunks.
fn balanced_batches(sizes: impl Iterator<Item = usize> + Clone, count: usize) -> Vec<std::ops::Range<usize>> {
    let total: usize = sizes.clone().sum();
    let mut batches = Vec::with_capacity(count);
    let mut bytes = 0;
    let mut start = 0;
    let mut end = 0;
    for size in sizes {
        bytes += size;
        end += 1;
        if batches.len() + 1 < count && bytes >= total / count * (batches.len() + 1) {
            batches.push(start..end);
            start = end;
        }
    }
    if start < end {
        batches.push(start..end);
    }
    batches
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scalar_mark(out: &mut [u8], count: usize, size: usize) {
        for page in 0..count {
            for slot in [1, 2] {
                let map = page / (size * 8) * size + slot;
                out[map * size + page % (size * 8) / 8] &= !(1 << (page % 8));
            }
        }
    }

    fn fpm_buffer_size(count: usize, size: usize) -> usize {
        let intervals = count.div_ceil(size * 8).max(1);
        ((intervals - 1) * size + 3) * size
    }

    #[test]
    fn free_maps_match_bitwise_reference_at_every_boundary() {
        for size in BLOCK_SIZES {
            let mut counts = vec![0, 1, 5, 7, 8, 9, size * 8 - 1, size * 8];
            if size <= 4096 {
                counts.extend([size * 8 + 1, size * 16 + 9]);
            }
            for count in counts {
                let mut actual: Vec<_> = (0..fpm_buffer_size(count, size)).map(|i| (i * 73 + i / 11) as u8).collect();
                let mut expected = actual.clone();
                scalar_mark(&mut expected, count, size);
                mark_pages_used(&mut actual, count, size);
                assert_eq!(actual, expected, "size={size} count={count}");
            }
        }
    }

    #[test]
    #[ignore = "component performance measurement"]
    fn benchmark_free_page_maps() {
        use std::{hint::black_box, time::Instant};
        for (size, count, iterations) in [
            (512, 0, 10000),
            (512, 5, 10000),
            (512, 8, 10000),
            (512, 9, 10000),
            (512, 4096, 100),
            (512, 4097, 100),
            (512, 65536, 20),
            (512, 1048576, 2),
            (4096, 5, 10000),
            (4096, 32768, 50),
            (4096, 32769, 50),
            (4096, 65536, 20),
            (32768, 262144, 5),
        ] {
            let mut output = vec![0xff; fpm_buffer_size(count, size)];
            let mut expected = output.clone();
            scalar_mark(&mut expected, count, size);
            let mut elapsed = 0;
            for _ in 0..iterations {
                // Reset only bitmap pages, without touching intervening gaps.
                for interval in 0..count.div_ceil(size * 8) {
                    for slot in [1, 2] {
                        let at = (interval * size + slot) * size;
                        output[at..at + size].fill(0xff);
                    }
                }
                let start = Instant::now();
                mark_pages_used(black_box(&mut output), black_box(count), black_box(size));
                elapsed += start.elapsed().as_nanos();
            }
            assert_eq!(output, expected);
            let fingerprint = output.iter().fold(0u64, |h, &b| h.wrapping_mul(31).wrapping_add(b.into()));
            println!(
                "BENCH {{\"case\":\"{size}-{count}\",\"iterations\":{iterations},\"ns\":{elapsed},\"block_size\":{size},\"blocks\":{count},\"fingerprint\":{fingerprint}}}"
            );
        }
    }

    #[test]
    fn limited_writers_claim_each_job_once() {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            for len in [0, 1, 7, 1025] {
                let mut jobs = vec![0; len];
                let grains = balanced_batches((0..len).map(|i| 1 + i % 31), 32);
                write_batches(par, &mut jobs, grains, 4, |count| *count += 1);
                assert_eq!(jobs, vec![1; len]);
            }
        });
    }

    #[test]
    fn writer_batches_balance_skewed_stream_sizes() {
        let sizes = [vec![1; 100], vec![100; 100], vec![7; 500]].concat();
        let batches = balanced_batches(sizes.iter().copied(), 4);
        assert_eq!(batches.len(), 4);
        assert_eq!(batches.first().unwrap().start, 0);
        assert_eq!(batches.last().unwrap().end, sizes.len());
        let target = sizes.iter().sum::<usize>() / 4;
        for (i, batch) in batches.iter().enumerate() {
            let size: usize = sizes[batch.clone()].iter().sum();
            assert!(size.abs_diff(target) <= 100);
            if i > 0 {
                assert_eq!(batches[i - 1].end, batch.start);
            }
        }
        assert!(balanced_batches(std::iter::empty(), 4).is_empty());
        assert_eq!(balanced_batches([2].into_iter(), 4), vec![0..1]);
    }

    #[test]
    fn chooses_large_pages_without_allocating_gigabytes() {
        let gib = 1024 * 1024 * 1024;
        assert_eq!(choose_block_size(&[gib; 3]).unwrap(), 4096);
        // Chrome.dll's reference PDB exceeds 6 GiB; all individual streams
        // still fit in the 32-bit stream-size field.
        assert_eq!(choose_block_size(&[gib; 7]).unwrap(), 8192);
        assert_eq!(choose_block_size(&[gib; 8]).unwrap(), 16384);
        assert_eq!(choose_block_size(&[gib; 12]).unwrap(), 32768);
        assert!(choose_block_size(&[gib; 16]).is_err());
        assert!(choose_block_size(&[u32::MAX as usize]).is_err());
    }

    #[test]
    fn block_width_rejects_zero_and_truncation() {
        assert!(block_width(0).is_err());
        assert_eq!(block_width(1).unwrap().get(), 1);
        assert_eq!(block_width(u32::MAX as usize).unwrap().get(), u32::MAX);
        if usize::BITS > 32 {
            assert!(block_width(usize::MAX).is_err());
        }
    }

    #[test]
    fn planned_page_count_matches_reserved_slot_allocation() {
        for block_size in [4096, 8192, 16384, 32768] {
            for count in [0, 1, block_size - 4, block_size - 3, block_size - 2, block_size * 2 - 5, block_size * 2 - 4]
            {
                let mut next = 4;
                allocate_blocks(&mut next, count as u32, block_width(block_size).unwrap()).unwrap();
                assert_eq!(next as usize, 4 + count + 2 * (count / (block_size - 2)));
            }
        }
    }

    #[test]
    fn large_page_directory_and_payload_cross_reserved_fpm_slots() {
        let block_size = 8192;
        let mut stream = vec![0xa5; 65 * 1024 * 1024 + 17];
        for (i, page) in stream.chunks_mut(block_size).enumerate() {
            Le::put_at(page, 0, i as u32);
        }
        let pdb =
            bald_test_support_par::par(|par| build_msf_with_block_size(par, &[stream.clone(), vec![]], block_size))
                .unwrap();
        let read = |at| Le::get_at::<u32>(&pdb, at) as usize;
        assert_eq!(read(32), block_size);
        assert_eq!(read(40) * block_size, pdb.len());
        let mut directory = Vec::new();
        for i in 0..read(44).div_ceil(block_size) {
            let page = read(read(52) * block_size + i * 4);
            assert!(!matches!(page % block_size, 1 | 2));
            directory.extend_from_slice(&pdb[page * block_size..(page + 1) * block_size]);
        }
        let dir = |at| Le::get_at::<u32>(&directory, at) as usize;
        assert_eq!((dir(0), dir(4), dir(8)), (2, stream.len(), 0));
        for (i, expected) in stream.chunks(block_size).enumerate() {
            let page = dir(12 + i * 4);
            assert!(!matches!(page % block_size, 1 | 2));
            assert_eq!(&pdb[page * block_size..page * block_size + expected.len()], expected);
        }
        for slot in [1, 2] {
            for bit in 0..read(40).next_multiple_of(block_size * 8) {
                let page = slot + (bit / (block_size * 8)) * block_size;
                let value = pdb[page * block_size + (bit % (block_size * 8)) / 8] & (1 << (bit % 8));
                assert_eq!(value == 0, bit < read(40));
            }
        }
    }
}
