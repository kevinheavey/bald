pub mod coverage;

use bald_elf_abi::Rela;
use rayon::prelude::*;
use std::iter;

const CHUNK_BYTES: usize = 4096;

/// Reserve consecutive destinations for ELF64 RELA runs before starting any writers.
/// Return the first offset after the last record, or leave the output untouched
/// and return `None` if the starting offset or any run exceeds its bounds.
pub fn write_runs<'a>(
    par: &bald_par::Par,
    out: &mut [u8],
    start: usize,
    runs: impl ExactSizeIterator<Item = &'a [Rela]>,
    compare_reused: bool,
) -> Option<usize> {
    let len = out.len();
    let mut remaining = out.get_mut(start..)?;
    let capacity = runs.len();
    let mut runs = runs.filter(|run| !run.is_empty()).map(bytemuck::cast_slice);
    let Some(first) = runs.next() else { return Some(start) };
    let first = RecordCopy::take(&mut remaining, first)?;
    if let Some(second) = runs.next() {
        let one_worker = rayon::current_num_threads() == 1;
        let rest = iter::once(second).chain(runs).map(|run| RecordCopy::take(&mut remaining, run));
        let pieces = iter::once(Some(first)).chain(rest);
        // With one worker, compare small runs while their descriptors are
        // already in hand. Larger comparisons can use the chunked writer.
        let (pieces, large) = if compare_reused && one_worker {
            let pieces = queue(pieces, capacity, RecordCopy::is_pending)?;
            let large = pieces.iter().any(RecordCopy::is_large);
            (pieces, large)
        } else {
            (queue(pieces, capacity, |_| true)?, true)
        };
        let serial = is_serial(one_worker, len - remaining.len() - start);
        write_batch(par, pieces, compare_reused && large, serial);
    } else if compare_reused {
        first.copy_changed::<CHUNK_BYTES>();
    } else {
        first.overwrite();
    }
    Some(len - remaining.len())
}

/// Whether the current thread writes the whole batch. Parallel work costs more
/// than it saves on a batch that fits in one comparison chunk.
fn is_serial(one_worker: bool, bytes: usize) -> bool {
    one_worker || bytes <= CHUNK_BYTES
}

/// Keep the pieces that still need a store, at most one for each file. No
/// piece is written here, so a run without room leaves the output untouched.
fn queue<P>(pieces: impl Iterator<Item = Option<P>>, capacity: usize, pending: impl Fn(&P) -> bool) -> Option<Vec<P>> {
    let mut queue = Vec::with_capacity(capacity);
    for piece in pieces {
        let piece = piece?;
        if pending(&piece) {
            queue.push(piece);
        }
    }
    Some(queue)
}

/// Both slices cover exactly the same number of bytes.
struct RecordCopy<'out, 'src> {
    bytes: &'out mut [u8],
    source: &'src [u8],
}

impl<'out, 'src> RecordCopy<'out, 'src> {
    fn take(remaining: &mut &'out mut [u8], source: &'src [u8]) -> Option<Self> {
        Some(Self { bytes: remaining.split_off_mut(..source.len())?, source })
    }

    fn is_large(&self) -> bool {
        self.bytes.len() > CHUNK_BYTES
    }

    /// Whether a store is still needed, as far as a short comparison can tell.
    fn is_pending(&self) -> bool {
        self.is_large() || self.bytes != self.source
    }

    fn overwrite(self) {
        self.bytes.copy_from_slice(self.source);
    }

    fn copy_changed<const CHUNK: usize>(self) {
        let (whole, tail) = self.bytes.as_chunks_mut::<CHUNK>();
        let (source, source_tail) = self.source.as_chunks::<CHUNK>();
        for (at, new) in source.iter().enumerate() {
            if whole[at] != *new {
                whole[at] = *new;
            }
        }
        if tail != source_tail {
            tail.copy_from_slice(source_tail);
        }
    }
}

// The public writer also accepts pieces partitioned by its caller.
impl<'out, 'src> From<(&'out mut [u8], &'src [Rela])> for RecordCopy<'out, 'src> {
    fn from((bytes, records): (&'out mut [u8], &'src [Rela])) -> Self {
        let source = bytemuck::cast_slice(records);
        assert_eq!(bytes.len(), source.len());
        Self { bytes, source }
    }
}

pub fn write(par: &bald_par::Par, pieces: Vec<(&mut [u8], &[Rela])>, compare_reused: bool) {
    write_batch(par, pieces, compare_reused, false);
}

fn write_batch<'out, 'src, T: Into<RecordCopy<'out, 'src>> + Send>(
    par: &bald_par::Par,
    pieces: Vec<T>,
    compare_reused: bool,
    small: bool,
) {
    let serial = small || rayon::current_num_threads() == 1;
    let changed = |piece: T| piece.into().copy_changed::<CHUNK_BYTES>();
    let all = |piece: T| piece.into().overwrite();
    match (serial, compare_reused) {
        (true, true) => pieces.into_iter().for_each(changed),
        (true, false) => pieces.into_iter().for_each(all),
        (false, true) => par.into_iter(pieces).for_each(changed),
        (false, false) => par.into_iter(pieces).for_each(all),
    }
}

#[cfg(test)]
mod tests {
    use super::{write, write_runs};
    use bald_elf_abi::Rela;
    #[test]
    fn exact_records_and_changed_cross_page_records_keep_surrounding_bytes() {
        for count in [0, 1, 170, 171, 172, 1000, 21846] {
            let records: Vec<Rela> = (0..count)
                .map(|i| Rela { r_offset: i as u64 * 17, r_info: i as u64 * 23, r_addend: -(i as i64) - 9 })
                .collect();
            let source: &[u8] = bytemuck::cast_slice(&records);
            for compare in [false, true] {
                let mut output = vec![0xa5; source.len() + 2];
                bald_test_support_par::par(|par| {
                    write(par, vec![(&mut output[1..1 + source.len()], &records)], compare)
                });
                assert_eq!(&output[1..1 + source.len()], source);
                bald_test_support_par::par(|par| {
                    write(par, vec![(&mut output[1..1 + source.len()], &records)], compare)
                });
                for offset in [0, 4094, 4095, 4096, source.len().saturating_sub(1)] {
                    if offset < source.len() {
                        output[offset + 1] ^= 0x73;
                    }
                }
                bald_test_support_par::par(|par| {
                    write(par, vec![(&mut output[1..1 + source.len()], &records)], compare)
                });
                assert_eq!(&output[1..1 + source.len()], source);
                assert_eq!(output[0], 0xa5);
                assert_eq!(output[source.len() + 1], 0xa5);
            }
        }
    }
    #[test]
    fn a_late_short_run_leaves_the_image_untouched() {
        let records = [Rela { r_offset: 1, r_info: 2, r_addend: -3 }; 3];
        let runs = [&[][..], &records[..1], &[], &records[1..], &[]];
        let mut out = [0xa5; 74];
        for compare in [false, true] {
            assert_eq!(
                bald_test_support_par::par(|par| write_runs(par, &mut out[..72], 1, runs.into_iter(), compare)),
                None
            );
            assert_eq!(out, [0xa5; 74]);
            assert_eq!(bald_test_support_par::par(|par| write_runs(par, &mut out, 75, [].into_iter(), compare)), None);
            assert_eq!(
                bald_test_support_par::par(|par| write_runs(par, &mut out, 74, [&[][..]].into_iter(), compare)),
                Some(74)
            );
            assert_eq!(
                bald_test_support_par::par(|par| write_runs(par, &mut out, 1, runs.into_iter(), compare)),
                Some(73)
            );
            assert_eq!(&out[1..73], bytemuck::cast_slice::<_, u8>(&records));
            assert_eq!((out[0], out[73]), (0xa5, 0xa5));
            out.fill(0xa5);
        }
    }

    #[test]
    fn every_start_commits_all_runs_or_none() {
        let records = [Rela { r_offset: 1, r_info: 2, r_addend: -3 }, Rela { r_offset: 4, r_info: 5, r_addend: -6 }];
        let source: &[u8] = bytemuck::cast_slice(&records);
        for workers in [1, 4] {
            let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
            bald_test_support_par::install(&pool, |_| {
                for count in [1, 2] {
                    let bytes = &source[..24 * count];
                    for start in 0..=bytes.len() + 3 {
                        for compare in [false, true] {
                            let original = vec![0xa5; bytes.len() + 2];
                            let mut out = original.clone();
                            let runs = records[..count].chunks(1);
                            let end = bald_test_support_par::par(|par| write_runs(par, &mut out, start, runs, compare));
                            let mut expected = original;
                            if start <= 2 {
                                expected[start..start + bytes.len()].copy_from_slice(bytes);
                            }
                            assert_eq!(end, (start <= 2).then_some(start + bytes.len()));
                            assert_eq!(out, expected);
                        }
                    }
                }
            });
        }
    }

    #[test]
    fn clean_and_changed_runs_share_one_checked_batch() {
        let records = vec![Rela { r_offset: 19, r_info: 27, r_addend: -35 }; 174];
        let source: &[u8] = bytemuck::cast_slice(&records);
        let runs = [&records[..1], &records[1..2], &[], &records[2..173], &records[173..]];
        for workers in [1, 4] {
            let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
            bald_test_support_par::install(&pool, |_| {
                let mut out = source.to_vec();
                out[24] ^= 0xaa;
                out[48 + 4096] ^= 0x55;
                let dirty = out.clone();
                assert_eq!(
                    bald_test_support_par::par(|par| write_runs(
                        par,
                        &mut out[..source.len() - 1],
                        0,
                        runs.into_iter(),
                        true
                    )),
                    None
                );
                assert_eq!(out, dirty);
                assert_eq!(
                    bald_test_support_par::par(|par| write_runs(par, &mut out, 0, runs.into_iter(), true)),
                    Some(source.len())
                );
                assert_eq!(out, source);
            });
        }
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn unchanged_mapped_records_do_not_dirty_the_output() {
        use std::io::Write;
        use std::time::{Duration, UNIX_EPOCH};
        let records = vec![Rela { r_offset: 19, r_info: 27, r_addend: -35 }; 1000];
        let source: &[u8] = bytemuck::cast_slice(&records);
        let mut file = tempfile::tempfile().unwrap();
        file.write_all(source).unwrap();
        file.sync_all().unwrap();
        // SAFETY: the exclusively owned file stays mapped and is never resized.
        let mut map = unsafe { memmap2::MmapMut::map_mut(&file).unwrap() };
        let old = UNIX_EPOCH + Duration::from_secs(1_000_000_000);
        file.set_times(std::fs::FileTimes::new().set_modified(old)).unwrap();
        assert_eq!(
            bald_test_support_par::par(|par| write_runs(par, &mut map, 0, [records.as_slice()].into_iter(), true)),
            Some(source.len())
        );
        assert_eq!(&map[..], source);
        assert_eq!(file.metadata().unwrap().modified().unwrap(), old);
    }
}
