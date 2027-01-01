use anyhow::{Context, Result};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_failure::Failure;
use bald_pdb_model::push32;
use std::num::NonZeroU32;

pub const SIGNATURE: &[u8; 32] = b"Microsoft C/C++ MSF 7.00\r\n\x1aDS\0\0\0";
pub const BLOCK_SIZES: [usize; 7] = [512, 1024, 2048, 4096, 8192, 16384, 32768];

// Match LLVM's supported file-size bounds, including its conservative bounds
// for 16 KiB and 32 KiB pages. Individual streams remain limited to < 4 GiB.
pub const FORMATS: [(usize, u64); 4] =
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
            .ok()
            .context("PDB block count overflow")?;
    } else {
        allocate_small(next, count, &mut blocks, |page| page % block_size).ok().context("PDB block count overflow")?;
    }
    Ok(blocks)
}

#[inline]
fn allocate_small(
    next: &mut u32,
    count: u32,
    blocks: &mut impl BlockList,
    residue: impl Fn(u32) -> u32,
) -> Result<(), Failure> {
    for _ in 0..count {
        let residue = residue(*next);
        if matches!(residue, 1 | 2) {
            *next = next.checked_add(3 - residue).ok_or(Failure::DoesNotFit)?;
        }
        blocks.page(*next);
        *next = next.checked_add(1).ok_or(Failure::DoesNotFit)?;
    }
    Ok(())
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

/// Write what comes before the streams: the header, the free-page maps and
/// the list of the directory's blocks.
pub fn write_front(out: &mut [u8], width: u32, block_count: u32, directory_size: u32, directory_blocks: &[u32]) {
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
pub fn copy_stream(out: &mut [u8], stream: &[u8], blocks: &[u32], base: u32, block_size: usize) {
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

pub fn copy_streams(out: &mut [u8], streams: &[impl AsRef<[u8]>], stream_blocks: &[Vec<u32>], block_size: usize) {
    for (stream, blocks) in streams.iter().zip(stream_blocks) {
        copy_stream(out, stream.as_ref(), blocks, 0, block_size);
    }
}

/// The directory: the number of streams, their sizes and then their blocks.
pub fn encode_directory(sizes: &[u32], stream_blocks: &[Vec<u32>], capacity: usize) -> Vec<u8> {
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
}
