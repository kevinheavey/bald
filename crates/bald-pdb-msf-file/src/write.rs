use crate::prefix::{Batch, FIRST, Placed};
use anyhow::{Context, Result, bail, ensure};
use bald_error::implementation::integer_context as int_context;
use bald_pdb_msf_copy::{Digest, PART, copy_jobs, digest};
use bald_pdb_msf_write::write::{
    BLOCK_SIZES, FORMATS, allocate_blocks, block_width, choose_block_size, copy_stream, copy_streams, encode_directory,
    write_front,
};
use rayon::prelude::*;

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
    write(par, streams, None, block_size, None, writer)
}

/// `write_msf`, where `placed` holds the first blocks of some streams. With
/// `guid_of_contents`, a hash of the streams' contents is the GUID in the
/// information stream, stream 1, whatever it had there: returns that GUID.
/// Each part is hashed by the worker that copied it, from its caches.
pub fn write_msf_placed(
    par: &bald_par::Par,
    streams: &[impl AsRef<[u8]> + Sync],
    placed: Option<&Placed<'_>>,
    block_size: Option<usize>,
    guid_of_contents: bool,
    writer: &mut bald_pdb_model::OutputWriter<'_>,
) -> Result<Option<[u8; 16]>> {
    let mut guid = guid_of_contents.then_some([0; 16]);
    if let Some((placed, (first, _))) = placed.and_then(|placed| Some((placed, placed.batches.first()?))) {
        let tail = |i: usize| streams[i].as_ref().len();
        let mut sizes: Vec<usize> = (0..streams.len()).map(tail).collect();
        for head in &placed.heads {
            let size = sizes.get_mut(head.stream).context("a placed PDB stream is not in the file")?;
            *size += placed.batches[head.batch].0.head(head.row);
        }
        let chosen = block_size.map_or_else(|| choose_block_size(&sizes), Ok)?;
        if chosen != first.block_size {
            let Some(end) = placed.in_file() else {
                write(par, &placed.whole(streams, &[])?, None, Some(chosen), guid.as_mut(), writer)?;
                return Ok(guid);
            };
            // Read back what only the file has, and write it anew there.
            let size = file_size(&sizes, chosen)?;
            ensure!(end <= size, "PDB blocks of {chosen} bytes do not hold what was written of it");
            writer(size, &mut |out: &mut [u8]| {
                for (batch, _) in &placed.batches {
                    batch.write_fills(par, out);
                }
                let whole = placed.whole(streams, out)?;
                out.fill(0);
                write(par, &whole, None, Some(chosen), guid.as_mut(), &mut |same, populate| {
                    ensure!(same == size, "the PDB's size was miscounted");
                    populate(out)
                })
            })?;
            return Ok(guid);
        }
        write(par, streams, Some(placed), Some(chosen), guid.as_mut(), writer)?;
    } else {
        write(par, streams, None, block_size, guid.as_mut(), writer)?;
    }
    Ok(guid)
}

/// The size of a file of streams of `sizes`, as `write` lays it out.
fn file_size(sizes: &[usize], block_size: usize) -> Result<usize> {
    let data: usize = sizes.iter().map(|size| size.div_ceil(block_size)).sum();
    let directory = (4 + 4 * sizes.len() + 4 * data).div_ceil(block_size);
    let mut next = FIRST;
    allocate_blocks(&mut next, u32::try_from(data + directory)?, block_width(block_size)?)?;
    Ok(next as usize * block_size)
}

/// Where the information stream keeps the GUID.
const GUID: std::ops::Range<usize> = 12..28;

fn write(
    par: &bald_par::Par,
    streams: &[impl AsRef<[u8]> + Sync],
    placed: Option<&Placed<'_>>,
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
    // The blocks of each stream that are placed already.
    let mut placed_blocks = vec![&[][..]; streams.len()];
    for (placed, head) in placed.iter().flat_map(|placed| placed.heads.iter().map(move |head| (placed, head))) {
        *placed_blocks.get_mut(head.stream).context("a placed PDB stream is not in the file")? = placed.blocks(head);
    }
    let batches = placed.map_or(&[][..], |placed| &placed.batches);
    let stream_sizes: Vec<u32> = streams
        .iter()
        .enumerate()
        .map(|(i, stream)| {
            let size = placed_blocks[i].len() * block_size + stream.as_ref().len();
            let size = u32::try_from(size).map_err(|e| int_context(e, "PDB stream exceeds 4 GiB"))?;
            ensure!(size != u32::MAX, "PDB stream size uses the absent-stream sentinel");
            Ok(size)
        })
        .collect::<Result<_>>()?;
    let mut next_block = batches.last().map_or(FIRST, |(batch, _)| batch.next);
    let mut stream_blocks = Vec::with_capacity(streams.len());
    for stream in streams {
        let count = stream.as_ref().len().div_ceil(block_size);
        let count = u32::try_from(count).map_err(|e| int_context(e, "PDB stream block count exceeds u32"))?;
        stream_blocks.push(allocate_blocks(&mut next_block, count, width)?);
    }

    let whole_lists: Vec<Vec<u32>>;
    let all_blocks = if placed.is_some() {
        whole_lists =
            placed_blocks.iter().zip(&stream_blocks).map(|(placed, rest)| [placed, &rest[..]].concat()).collect();
        &whole_lists
    } else {
        &stream_blocks
    };

    let stream_size_bytes = streams.len().checked_mul(4).context("PDB stream-size directory overflows usize")?;
    let block_entries = all_blocks.iter().try_fold(0usize, |count, blocks| {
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
        let parallel = output_size >= 4 * 1024 * 1024 && rayon::current_num_threads() > 1;
        let digests = if parallel || !batches.is_empty() {
            copy_parts(par, out, (streams, &stream_blocks), batches, block_size, hashed)
        } else {
            copy_streams(out, streams, &stream_blocks, block_size);
            let parts = streams.iter().flat_map(|stream| stream.as_ref().chunks(block_size * PART));
            parts.filter(|_| hashed).map(digest).collect()
        };
        if let Some(guid) = &mut guid {
            // The parts' own sizes follow from the streams'.
            let sizes: Vec<u8> = stream_sizes.iter().flat_map(|size| size.to_le_bytes()).collect();
            **guid = digest(&[digests.as_flattened(), &sizes].concat());
            let info = stream_blocks.get(1).and_then(|blocks| blocks.first()).context("a PDB has no GUID")?;
            ensure!(stream_sizes[1] as usize >= GUID.end, "a PDB's information stream is too short for a GUID");
            out[*info as usize * block_size..][GUID].copy_from_slice(&**guid);
        }

        let directory = encode_directory(&stream_sizes, all_blocks, directory_size);
        copy_stream(out, &directory, &directory_blocks, 0, block_size);
        // Last: the free-page maps lie among the streams' pages, which the
        // parallel copies have faulted in by now. Before them, one thread took
        // 70 ms to fault the maps of Debug Clang's 1.1 GB PDB in 2 MiB folios.
        // What was written before this to the file left them out: 6 ms more.
        if parallel && !batches.is_empty() {
            par.chunks_mut(out, block_size * block_size).with_max_len(1).for_each(|interval| {
                if let Some(maps) = interval.get_mut(block_size..3 * block_size) {
                    maps.fill(0);
                }
            });
        }
        write_front(out, width.get(), next_block, encoded_directory_size, &directory_blocks);
        Ok(())
    })
}

/// Copy what the file does not have yet of the batches and of `streams`, to
/// their blocks, and return each part's digest, if `hashed`, in file order.
fn copy_parts(
    par: &bald_par::Par,
    file: &mut [u8],
    (streams, stream_blocks): (&[impl AsRef<[u8]> + Sync], &[Vec<u32>]),
    batches: &[(Batch, Vec<&[u8]>)],
    block_size: usize,
    hashed: bool,
) -> Vec<Digest> {
    let size = file.len();
    // Batches come first, some of them copied already, or hashed.
    let mut rest = &mut file[..];
    let mut base = 0;
    let mut jobs = Vec::new();
    let mut counts = Vec::with_capacity(batches.len());
    for (batch, rows) in batches {
        let end = batch.file_range().end;
        let span = rest.split_off_mut(..end - base).expect("a batch lies inside the file");
        let before = jobs.len();
        if !batch.is_copied() {
            jobs.extend(bald_pdb_msf_copy::jobs(
                batch.parts(rows),
                span,
                base,
                block_size,
                hashed && batch.digests.is_none(),
            ));
        }
        counts.push(jobs.len() - before);
        base = end;
    }
    let parts = streams
        .iter()
        .zip(stream_blocks)
        .flat_map(|(stream, blocks)| stream.as_ref().chunks(block_size * PART).zip(blocks.chunks(PART)));
    jobs.extend(bald_pdb_msf_copy::jobs(parts, rest, base, block_size, hashed));
    if size >= 4 * 1024 * 1024 && rayon::current_num_threads() > 1 {
        // On Linux a smaller PDB is copied to the heap (`write_pdb_into`).
        if cfg!(windows) || cfg!(target_os = "linux") && size >= 16 << 20 {
            copy_jobs(par, &mut jobs, block_size);
        } else {
            par.iter_mut(&mut jobs).for_each(|job| job.copy(block_size));
        }
    } else {
        jobs.iter_mut().for_each(|job| job.copy(block_size));
    }
    // In file order, whichever were hashed early.
    let mut digests: Vec<Digest> = Vec::new();
    let mut rest = &jobs[..];
    for ((batch, _), count) in batches.iter().zip(counts) {
        let copied = rest.split_off(..count).expect("each batch's jobs were counted");
        match &batch.digests {
            Some(early) => digests.extend(early),
            None => digests.extend(copied.iter().filter_map(|job| job.digest)),
        }
    }
    digests.extend(rest.iter().filter_map(|job| job.digest));
    drop(jobs);
    for (batch, _) in batches {
        batch.write_fills(par, file);
    }
    digests
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_binary_read::endian::{ByteOrder, Le};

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
