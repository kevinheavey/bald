use std::fs::File;
use std::io;
#[cfg(any(target_os = "linux", target_os = "macos"))]
use std::io::IoSlice;
use std::ops::Range;

/// Batch writable faults for adjacent patch contributions. Advice preserves
/// existing bytes, including relocation fields that the patch leaves in place.
/// Call only after validating the plan and staging the output for mutation.
#[cfg(target_os = "linux")]
pub fn populate_writes<const MINIMUM: usize>(
    par: &bald_par::Par,
    map: &memmap2::MmapMut,
    ranges: impl Iterator<Item = Range<usize>> + Clone,
) {
    let ranges = ranges.filter(|r| r.start < r.end && r.end <= map.len());
    if ranges.clone().fold(0usize, |sum, r| sum.saturating_add(r.len())) < MINIMUM {
        return;
    }
    let mut ranges: Vec<_> = ranges.collect();
    ranges.sort_unstable_by_key(|r| r.start);
    let mut next = 0;
    while next < ranges.len() {
        let start = ranges[next].start;
        let mut end = ranges[next].end;
        next += 1;
        while next < ranges.len() && ranges[next].start <= end {
            end = end.max(ranges[next].end);
            next += 1;
        }
        if end - start >= MINIMUM {
            populate_run(par, map, start..end);
        }
    }
}

#[cfg(target_os = "linux")]
fn populate_run(par: &bald_par::Par, map: &memmap2::MmapMut, range: Range<usize>) {
    use rayon::prelude::*;
    if range.len() >= 4 << 20 && rayon::current_thread_index().is_some() && rayon::current_num_threads() > 1 {
        // Advice retains all existing bytes. Split only the proved run and
        // join before the writer borrows the mapping mutably. Mmap aligns
        // advice to the host's page size; boundary pages may be visited twice.
        let chunk = range.len().div_ceil(rayon::current_num_threads()).max(1 << 20).next_multiple_of(64 << 10);
        par.into_iter(0..range.len().div_ceil(chunk)).for_each(|i| {
            let start = range.start + i * chunk;
            let len = chunk.min(range.end - start);
            let _ = map.advise_range(memmap2::Advice::PopulateWrite, start, len);
        });
    } else {
        // Older kernels or unsupported mappings retain ordinary faults.
        let _ = map.advise_range(memmap2::Advice::PopulateWrite, range.start, range.len());
    }
}

/// Apply a patch's writes through a writable map, resizing the file to
/// `len`. Right after a full link, the system cache holds a GiB or more of
/// its dirty pages, and Windows throttles ordinary writes until they flush
/// (over half a second for a Debug clang link); mapped writes are not.
pub fn write_mapped(par: &bald_par::Par, file: &File, writes: &[(usize, Vec<u8>)], len: Option<u64>) -> io::Result<()> {
    let old = file.metadata()?.len();
    let new = len.unwrap_or(old);
    if new > old {
        file.set_len(new)?;
    }
    let end = writes.iter().map(|(at, bytes)| at + bytes.len()).max().unwrap_or(0);
    if end as u64 > new {
        return Err(io::Error::other("a patch write is past the file's end"));
    }
    if end > 0 {
        // SAFETY: the commit holds the file open and has checked its
        // identity; this process is its only writer for the commit.
        let mut map = unsafe { memmap2::MmapOptions::new().len(end).map_mut(file) }?;
        copy_writes(par, &mut map, writes);
    }
    if new < old {
        file.set_len(new)?;
    }
    Ok(())
}

/// Copy `writes` into `map` in order, a later write winning where two
/// overlap. Disjoint writes of several MiB (a PDB patch's pages) are copied
/// in parallel: each first touch of a mapped page faults, and the faults
/// of one thread made the copy most of a patch's write.
fn copy_writes(par: &bald_par::Par, map: &mut [u8], writes: &[(usize, Vec<u8>)]) {
    use rayon::prelude::*;
    let total: usize = writes.iter().map(|(_, bytes)| bytes.len()).sum();
    let mut order: Vec<(usize, usize)> = writes.iter().map(|(at, bytes)| (*at, at + bytes.len())).collect();
    order.sort_unstable();
    if total < 4 << 20 || order.windows(2).any(|pair| pair[0].1 > pair[1].0) {
        for (at, bytes) in writes {
            map[*at..*at + bytes.len()].copy_from_slice(bytes);
        }
        return;
    }
    // Disjoint and in bounds, so cut into each write's own slice.
    let mut by_start: Vec<&(usize, Vec<u8>)> = writes.iter().collect();
    by_start.sort_unstable_by_key(|(at, _)| *at);
    let mut slices = Vec::with_capacity(by_start.len());
    let mut rest = map;
    let mut base = 0;
    for (at, bytes) in by_start {
        let (_, tail) = std::mem::take(&mut rest).split_at_mut(at - base);
        let (slice, tail) = tail.split_at_mut(bytes.len());
        slices.push((slice, bytes.as_slice()));
        rest = tail;
        base = at + bytes.len();
    }
    par.into_iter(slices).for_each(|(slice, bytes)| slice.copy_from_slice(bytes));
}

/// Write each `(offset, bytes)` of `writes` into `file` in order, a later
/// write winning where two overlap, then set its length to `len` if given.
/// Returns the ranges written. On Linux a run of adjacent writes goes out
/// as one vectored write, without copying the run together first.
pub fn write_ranges<'a>(
    file: &File,
    writes: impl IntoIterator<Item = (u64, &'a [u8])>,
    len: Option<u64>,
) -> io::Result<Vec<Range<usize>>> {
    let writes: Vec<(u64, &[u8])> = (writes.into_iter()).filter(|(_, bytes)| !bytes.is_empty()).collect();
    let dirty = (writes.iter()).map(|&(at, bytes)| at as usize..at as usize + bytes.len()).collect();
    write_all(file, &writes)?;
    if let Some(len) = len {
        file.set_len(len)?;
    }
    Ok(dirty)
}

// Both Linux and Darwin accept at most 1024 vectors per write.
#[cfg(any(target_os = "linux", target_os = "macos"))]
const MAX_IOVECS: usize = 1024;

#[cfg(target_os = "linux")]
fn write_all(file: &File, writes: &[(u64, &[u8])]) -> io::Result<()> {
    use std::os::unix::fs::FileExt as _;
    // Keep short runs on the stack and reuse the allocation for longer ones.
    let mut local = [IoSlice::new(&[]); 8];
    let mut large = Vec::new();
    let mut next = 0;
    while next < writes.len() {
        let first = next;
        let (start, first_bytes) = writes[first];
        let mut end = start + first_bytes.len() as u64;
        next += 1;
        while let Some(&(at, bytes)) = writes.get(next)
            && at == end
            && next - first < MAX_IOVECS
        {
            end += bytes.len() as u64;
            next += 1;
        }
        let run = &writes[first..next];
        if run.len() == 1 {
            file.write_all_at(first_bytes, start)?;
            continue;
        }
        let buffers = if let Some(buffers) = local.get_mut(..run.len()) {
            for (slot, &(_, bytes)) in buffers.iter_mut().zip(run) {
                *slot = IoSlice::new(bytes);
            }
            buffers
        } else {
            large.clear();
            large.extend(run.iter().map(|&(_, bytes)| IoSlice::new(bytes)));
            &mut large[..]
        };
        write_vectored_all_at(file, buffers, start)?;
    }
    Ok(())
}

/// Write all buffers at `at` without moving the file cursor. A short write
/// may advance a buffer in place, but never copies the underlying bytes.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub fn write_vectored_all_at(file: &File, buffers: &mut [IoSlice<'_>], at: u64) -> io::Result<()> {
    write_vectors(buffers, at, |batch, offset| nix::sys::uio::pwritev(file, batch, offset))
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn write_vectors(
    mut pending: &mut [IoSlice<'_>],
    at: u64,
    mut write: impl FnMut(&[IoSlice<'_>], nix::libc::off_t) -> nix::Result<usize>,
) -> io::Result<()> {
    use nix::libc::off_t;
    let overflow = || io::Error::new(io::ErrorKind::InvalidInput, "patch offset exceeds off_t");
    let mut offset = off_t::try_from(at).map_err(|_| overflow())?;
    while !pending.is_empty() {
        let count = pending.len().min(MAX_IOVECS);
        let written = match write(&pending[..count], offset) {
            Err(nix::errno::Errno::EINTR) => continue,
            Err(error) => return Err(error.into()),
            Ok(0) if pending[..count].iter().all(|buf| buf.is_empty()) => {
                pending = &mut pending[count..];
                continue;
            }
            Ok(0) => return Err(io::ErrorKind::WriteZero.into()),
            Ok(written) => written,
        };
        offset = offset.checked_add(written as off_t).ok_or_else(overflow)?;
        IoSlice::advance_slices(&mut pending, written);
    }
    Ok(())
}

#[cfg(all(unix, not(target_os = "linux")))]
fn write_all(file: &File, writes: &[(u64, &[u8])]) -> io::Result<()> {
    use std::os::unix::fs::FileExt as _;
    writes.iter().try_for_each(|&(at, bytes)| file.write_all_at(bytes, at))
}

/// Without positioned writes the patch owns this output's cursor: restore
/// it even when a write fails.
#[cfg(not(unix))]
fn write_all(file: &File, writes: &[(u64, &[u8])]) -> io::Result<()> {
    use std::io::{Seek, SeekFrom, Write};
    let mut cursor = file;
    let original = cursor.stream_position()?;
    let result = writes.iter().try_for_each(|&(at, bytes)| {
        cursor.seek(SeekFrom::Start(at))?;
        cursor.write_all(bytes)
    });
    let restored = cursor.seek(SeekFrom::Start(original));
    result?;
    restored.map(|_| ())
}

#[cfg(test)]
mod tests {
    use super::write_ranges;

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn vectored_retries_resume_within_a_buffer_and_keep_the_offset() {
        use super::{IoSlice, write_vectors};
        let mut buffers = [IoSlice::new(b"ab"), IoSlice::new(b"cdef"), IoSlice::new(b"gh")];
        let mut calls = 0;
        write_vectors(&mut buffers, 17, |batch, offset| {
            calls += 1;
            match calls {
                1 | 2 => {
                    assert_eq!(offset, 17);
                    assert_eq!(&*batch[0], b"ab");
                    if calls == 1 { Err(nix::errno::Errno::EINTR) } else { Ok(3) }
                }
                3 => {
                    assert_eq!(offset, 20);
                    assert_eq!(&*batch[0], b"def");
                    assert_eq!(&*batch[1], b"gh");
                    Ok(5)
                }
                _ => unreachable!(),
            }
        })
        .unwrap();
        assert_eq!(calls, 3);
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn vectored_batches_respect_the_limit_and_report_no_progress() {
        use super::{IoSlice, MAX_IOVECS, write_vectors};
        let mut buffers = vec![IoSlice::new(b"x"); MAX_IOVECS + 1];
        let mut batches = Vec::new();
        let err = write_vectors(&mut buffers, 0, |batch, offset| {
            batches.push((batch.len(), offset));
            Ok(if offset == 0 { batch.len() } else { 0 })
        })
        .unwrap_err();
        assert_eq!(batches, [(MAX_IOVECS, 0), (1, MAX_IOVECS as nix::libc::off_t)]);
        assert_eq!(err.kind(), std::io::ErrorKind::WriteZero);
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn vectored_writes_skip_empty_batches_and_reject_unrepresentable_offsets() {
        use super::{IoSlice, MAX_IOVECS, write_vectored_all_at};
        let file = tempfile::NamedTempFile::new().unwrap();
        let mut buffers = vec![IoSlice::new(&[]); MAX_IOVECS];
        buffers.push(IoSlice::new(b"abc"));
        write_vectored_all_at(file.as_file(), &mut buffers, 1).unwrap();
        let err = write_vectored_all_at(file.as_file(), &mut [IoSlice::new(b"x")], u64::MAX).unwrap_err();
        assert_eq!(err.kind(), std::io::ErrorKind::InvalidInput);
        assert_eq!(std::fs::read(file.path()).unwrap(), b"\0abc");
    }

    /// Large disjoint writes, copied in parallel, and overlapping ones,
    /// copied in order, land as writing each in turn does.
    #[test]
    fn copied_writes_match_writing_in_turn() {
        let page = |seed: usize, len: usize| (0..len).map(|i| (i * 31 + seed) as u8).collect::<Vec<u8>>();
        let disjoint: Vec<(usize, Vec<u8>)> = (0..1200).rev().map(|k| (k * 8192 + 7, page(k, 4096))).collect();
        let mut overlapping = disjoint.clone();
        overlapping.push((10, page(9, 9000)));
        for writes in [disjoint, overlapping] {
            let mut expected = vec![0u8; 1200 * 8192 + 16];
            for (at, bytes) in &writes {
                expected[*at..*at + bytes.len()].copy_from_slice(bytes);
            }
            let mut map = vec![0u8; expected.len()];
            bald_test_support_par::par(|par| super::copy_writes(par, &mut map, &writes));
            assert!(map == expected);
        }
    }

    #[test]
    fn ranges_land_in_order_and_resize() {
        let named = tempfile::NamedTempFile::new().unwrap();
        let file = named.as_file();
        file.set_len(64).unwrap();
        let a = [1u8; 8];
        let b = [2u8; 8];
        let c = [3u8; 4];
        let many: Vec<[u8; 1]> = (0..2000).map(|i| [i as u8]).collect();
        let mut writes: Vec<(u64, &[u8])> = vec![(8, &a), (16, &b), (12, &c), (40, &[])];
        writes.extend((0..2000).map(|i| (100 + i as u64, &many[i][..])));
        let dirty = write_ranges(file, writes, Some(3000)).unwrap();
        assert_eq!(dirty[..3], [8..16, 16..24, 12..16]);
        assert_eq!(dirty.len(), 2003);
        let bytes = std::fs::read(named.path()).unwrap();
        assert_eq!(bytes.len(), 3000);
        assert_eq!(&bytes[8..12], &[1; 4]);
        assert_eq!(&bytes[12..16], &[3; 4]);
        assert_eq!(&bytes[16..24], &[2; 8]);
        assert!((0..2000).all(|i| bytes[100 + i] == i as u8));
    }

    #[test]
    fn ranges_keep_untouched_bytes_and_the_callers_cursor() {
        use std::io::{Read as _, Seek as _, SeekFrom, Write as _};
        let mut file = tempfile::tempfile().unwrap();
        file.write_all(&[1; 64]).unwrap();
        file.seek(SeekFrom::Start(7)).unwrap();
        let dirty = write_ranges(&file, [(8, &[2; 8][..]), (24, &[3; 8][..]), (32, &[4; 5][..])], Some(37)).unwrap();
        assert_eq!(file.stream_position().unwrap(), 7);
        assert_eq!(dirty, vec![8..16, 24..32, 32..37]);
        file.rewind().unwrap();
        let mut bytes = Vec::new();
        file.read_to_end(&mut bytes).unwrap();
        assert_eq!(bytes.len(), 37);
        assert_eq!(&bytes[..8], &[1; 8]);
        assert_eq!(&bytes[8..16], &[2; 8]);
        assert_eq!(&bytes[16..24], &[1; 8]);
        assert_eq!(&bytes[24..32], &[3; 8]);
        assert_eq!(&bytes[32..], &[4; 5]);
    }
}
