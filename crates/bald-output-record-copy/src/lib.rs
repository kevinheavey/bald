pub mod coverage;

use bald_elf_abi::Rela;
use rayon::prelude::*;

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
    let mut runs = runs.filter(|run| !run.is_empty());
    let Some(first) = runs.next() else { return Some(start) };
    let first = RecordCopy::take(&mut remaining, first)?;
    if let Some(second) = runs.next() {
        let serial_compare = compare_reused && rayon::current_num_threads() == 1;
        let (pieces, compare) = if serial_compare {
            reserve_batch::<true>(&mut remaining, first, second, runs, capacity)?
        } else {
            let (pieces, _) = reserve_batch::<false>(&mut remaining, first, second, runs, capacity)?;
            (pieces, compare_reused)
        };
        let bytes = len - remaining.len() - start;
        write_batch(par, pieces, compare, serial_compare || bytes <= CHUNK_BYTES);
    } else if compare_reused {
        first.copy_changed::<CHUNK_BYTES>();
    } else {
        first.overwrite();
    }
    Some(len - remaining.len())
}

// With one worker, compare small runs while their descriptors are already in
// hand. Queue at most one descriptor per file and defer all stores until every
// destination fits. Larger comparisons can still use the chunked writer.
fn reserve_batch<'out, 'src, const COMPARE_SMALL: bool>(
    remaining: &mut &'out mut [u8],
    first: RecordCopy<'out, 'src>,
    second: &'src [Rela],
    runs: impl Iterator<Item = &'src [Rela]>,
    capacity: usize,
) -> Option<(Vec<RecordCopy<'out, 'src>>, bool)> {
    let mut pieces = Vec::with_capacity(capacity);
    let mut compare_large = false;
    let mut reserve = |piece: RecordCopy<'out, 'src>| {
        if COMPARE_SMALL {
            if piece.bytes.len() > CHUNK_BYTES {
                compare_large = true;
            } else if piece.matches_source() {
                return;
            }
        }
        pieces.push(piece);
    };
    reserve(first);
    reserve(RecordCopy::take(remaining, second)?);
    for run in runs {
        reserve(RecordCopy::take(remaining, run)?);
    }
    Some((pieces, compare_large))
}

/// Both slices cover exactly the same number of bytes.
struct RecordCopy<'out, 'src> {
    bytes: &'out mut [u8],
    source: &'src [u8],
}

impl<'out, 'src> RecordCopy<'out, 'src> {
    fn take(remaining: &mut &'out mut [u8], records: &'src [Rela]) -> Option<Self> {
        let source = bytemuck::cast_slice(records);
        Some(Self { bytes: remaining.split_off_mut(..source.len())?, source })
    }

    fn matches_source(&self) -> bool {
        self.bytes == self.source
    }

    fn overwrite(self) {
        self.bytes.copy_from_slice(self.source);
    }

    fn copy_changed<const CHUNK: usize>(self) {
        let (whole, tail) = self.bytes.as_chunks_mut::<CHUNK>();
        let (source, source_tail) = self.source.as_chunks::<CHUNK>();
        for (old, new) in whole.iter_mut().zip(source) {
            if old != new {
                *old = *new;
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

#[cfg(kani)]
mod proofs;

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
