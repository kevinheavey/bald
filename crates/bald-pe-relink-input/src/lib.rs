//! A PE patch's changed inputs, as it reads them.
use bald_input_name::{MetadataIdentity, NoteTime};

/// A changed input: read whole, or mapped when past 1 GiB.
pub enum InputBytes {
    Owned(Vec<u8>),
    Mapped(memmap2::Mmap),
    Source(bald_input_cache_manifest::Source),
}

impl AsRef<[u8]> for InputBytes {
    fn as_ref(&self) -> &[u8] {
        match self {
            InputBytes::Owned(bytes) => bytes,
            InputBytes::Mapped(map) => map,
            InputBytes::Source(source) => source.bytes(),
        }
    }
}

/// The input at `path`, whose stat was `id`: its bytes, its time and its
/// content hash, refused if it changes while it is read. Large inputs
/// (rebuilt Debug libraries) are not hashed whole: the patches compare
/// their objects' digests. They are read in parallel, a handle per thread,
/// rather than mapped: hashing a mapped library faulted its pages in one by
/// one, two thirds of that pass's time. One past 1 GiB is mapped, not to
/// hold it all in memory.
pub fn read(path: &str, id: MetadataIdentity, budget: u64) -> Result<(InputBytes, NoteTime, u64), String> {
    let changed = || format!("{path} changed while it was read");
    if id.size < 4 << 20 {
        let (data, time) = bald_input_cache_io::read_stable_patch_candidate(path, id, budget).ok_or_else(changed)?;
        let digest = bald_input_fingerprint::probe_hash(&data);
        return Ok((InputBytes::Owned(data), time, digest));
    }
    let (file, time) = bald_input_cache_io::open_stable_patch_candidate(path, id).ok_or_else(changed)?;
    let data = if id.size > 1 << 30 {
        // SAFETY: a read-only map of an input whose identity was just
        // checked; the patch only reads it.
        InputBytes::Mapped(unsafe { memmap2::Mmap::map(&file) }.map_err(|_| format!("cannot map {path}"))?)
    } else {
        let data = read_whole(&file, id.size)
            .filter(|_| bald_input_cache_io::stat_file(&file) == Some(id))
            .ok_or_else(changed)?;
        InputBytes::Owned(data)
    };
    Ok((data, time, bald_input_fingerprint::UNKNOWN_CONTENT_HASH))
}

fn read_whole(file: &std::fs::File, size: u64) -> Option<Vec<u8>> {
    use rayon::prelude::*;
    let mut data = vec![0u8; usize::try_from(size).ok()?];
    let reads = bald_parallel_reads::ParallelReads::new(file);
    (data.par_chunks_mut(1 << 20).enumerate())
        .try_for_each(|(k, chunk)| reads.read_exact_at(chunk, (k << 20) as u64))
        .ok()?;
    Some(data)
}
