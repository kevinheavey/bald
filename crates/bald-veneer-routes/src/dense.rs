//! Ranked occupancy with each bitmap group and its rank in one cache line.

use rayon::prelude::*;

#[derive(Clone, Copy, Debug, Default)]
#[repr(C, align(32))]
struct RankRow {
    words: [u64; 3],
    start: u32,
    before: [u8; 3],
}

impl RankRow {
    #[inline]
    fn rank(&self, slot: usize, bit: u64) -> u32 {
        self.start + u32::from(self.before[slot]) + (self.words[slot] & (bit - 1)).count_ones()
    }
}

#[derive(Clone, Debug)]
pub(super) struct DenseRoutes {
    base: u64,
    rows: Vec<RankRow>,
    targets: Vec<u64>,
}

type Redirect = (u64, u64);

/// A worker owns a contiguous range of rows. Most adjacent branches
/// belong to the same worker. Keep those slices in input order so the
/// last redirect still wins when two entries name the same site.
fn partition(chunk: &[Redirect], base: u64, block_bytes: u64, blocks: usize) -> Vec<Vec<&[Redirect]>> {
    let mut buckets = vec![Vec::new(); blocks];
    let mut start = 0;
    let mut block = ((chunk[0].0 - base) / block_bytes) as usize;
    let mut first = base + block as u64 * block_bytes;
    for (i, &(site, _)) in chunk.iter().enumerate().skip(1) {
        if site < first || site - first >= block_bytes {
            buckets[block].push(&chunk[start..i]);
            start = i;
            block = ((site - base) / block_bytes) as usize;
            first = base + block as u64 * block_bytes;
        }
    }
    buckets[block].push(&chunk[start..]);
    buckets
}

impl DenseRoutes {
    pub(super) fn from_parts<P: AsRef<[(u64, u64)]> + Sync>(par: &bald_par::Par, parts: &[P]) -> Option<Self> {
        let len: usize = parts.iter().map(|part| part.as_ref().len()).sum();
        if len < super::PARALLEL_MIN || u32::try_from(len).is_err() {
            return None;
        }
        let chunks: Vec<&[(u64, u64)]> =
            parts.iter().flat_map(|part| part.as_ref().chunks(super::PARALLEL_MIN)).collect();
        let (low, high, unaligned) = par
            .iter(&chunks)
            .map(|chunk| {
                chunk.iter().fold((u64::MAX, 0, false), |(low, high, bad), &(site, _)| {
                    (low.min(site), high.max(site), bad || site & 3 != 0)
                })
            })
            .reduce(|| (u64::MAX, 0, false), |a, b| (a.0.min(b.0), a.1.max(b.1), a.2 || b.2));
        if unaligned {
            return None;
        }
        let base = low & !255;
        let word_len = usize::try_from(high.checked_sub(base)?.checked_div(256)?.checked_add(1)?).ok()?;
        // Three bitmaps and their prefix occupy one aligned 32-byte row.
        // Cap metadata at eight bytes per supplied pair. With up to one
        // u64 target per pair, even the worst case fits in the space of
        // the original pairs. Sparse address spaces stay on maps.
        let row_len = word_len.div_ceil(3);
        if row_len > len / 4 {
            return None;
        }
        let desired_blocks = rayon::current_num_threads().saturating_mul(4).clamp(1, 64);
        let span = row_len.div_ceil(desired_blocks);
        let blocks = row_len.div_ceil(span);
        // Whole rows have one owner; chunks retain their original order so
        // the final occurrence of a duplicate site supplies its destination.
        let block_bytes = span as u64 * 768;
        let buckets: Vec<_> = par.iter(&chunks).map(|chunk| partition(chunk, base, block_bytes, blocks)).collect();
        let mut rows: Vec<RankRow> = par.into_iter(0..row_len).map(|_| RankRow::default()).collect();
        par.chunks_mut(&mut rows, span).enumerate().for_each(|(block, rows)| {
            for chunk in &buckets {
                for &(site, _) in chunk[block].iter().copied().flatten() {
                    let index = (site - base) / 4;
                    let word = (index / 64) as usize;
                    rows[word / 3 - block * span].words[word % 3] |= 1 << (index % 64);
                }
            }
        });
        let counts: Vec<u32> = par
            .chunks_mut(&mut rows, span)
            .map(|rows| {
                let mut total = 0;
                for row in rows {
                    row.start = total;
                    let mut within = 0;
                    for (word, prefix) in row.words.iter().zip(&mut row.before) {
                        // At most two earlier 64-bit words: every relative
                        // prefix is <=128, even when this row has 192 sites.
                        *prefix = within as u8;
                        within += word.count_ones();
                    }
                    total += within;
                }
                total
            })
            .collect();
        let mut total = 0;
        let bases: Vec<u32> = counts
            .iter()
            .map(|&count| {
                let base = total;
                total += count;
                base
            })
            .collect();
        par.chunks_mut(&mut rows, span).zip(&bases).for_each(|(rows, &base)| {
            for row in rows {
                row.start += base;
            }
        });
        let mut targets = vec![0; total as usize];
        let mut remaining = targets.as_mut_slice();
        let mut slots = Vec::with_capacity(blocks);
        for &count in &counts {
            let (owned, tail) = remaining.split_at_mut(count as usize);
            slots.push(owned);
            remaining = tail;
        }
        par.into_iter(slots).enumerate().for_each(|(block, targets)| {
            let rank_base = rows[block * span].start;
            for chunk in &buckets {
                for &(site, target) in chunk[block].iter().copied().flatten() {
                    let index = (site - base) / 4;
                    let word = (index / 64) as usize;
                    let rank = rows[word / 3].rank(word % 3, 1 << (index % 64));
                    targets[(rank - rank_base) as usize] = target;
                }
            }
        });
        Some(Self { base, rows, targets })
    }

    #[inline]
    pub(super) fn get(&self, site: u64) -> Option<u64> {
        let offset = site.checked_sub(self.base)?;
        if offset & 3 != 0 {
            return None;
        }
        let word = usize::try_from(offset / 256).ok()?;
        let row = self.rows.get(word / 3)?;
        let slot = word % 3;
        let bit = 1u64 << ((offset / 4) % 64);
        if row.words[slot] & bit == 0 {
            return None;
        }
        Some(self.targets[row.rank(slot, bit) as usize])
    }

    pub(super) fn len(&self) -> usize {
        self.targets.len()
    }

    #[cfg(test)]
    pub(super) fn iter(&self) -> impl Iterator<Item = (u64, u64)> + '_ {
        self.rows.iter().enumerate().flat_map(move |(row_index, row)| {
            let mut rank = row.start as usize;
            row.words.into_iter().enumerate().flat_map(move |(slot, mut bits)| {
                let mut current = rank;
                rank += bits.count_ones() as usize;
                std::iter::from_fn(move || {
                    if bits == 0 {
                        return None;
                    }
                    let bit = bits.trailing_zeros();
                    bits &= bits - 1;
                    let site = self.base + (row_index * 3 + slot) as u64 * 256 + u64::from(bit) * 4;
                    let target = self.targets[current];
                    current += 1;
                    Some((site, target))
                })
            })
        })
    }
}

#[cfg(test)]
mod tests {
    use super::DenseRoutes;

    #[test]
    fn visits_repeated_ranges_in_order() {
        let start = u64::MAX - 3071;
        let entries = [
            (start + 1536, 77),
            (start + 2300, 76),
            (start + 768, 16),
            (start + 1536, 78),
            (start, 42),
            (start + 764, 140),
            (u64::MAX - 3, 73),
            (start + 768, 17),
        ];
        let ranges = super::partition(&entries, start, 768, 4);
        assert_eq!(ranges[0], [&entries[4..6]]);
        assert_eq!(ranges[1], [&entries[2..3], &entries[7..8]]);
        assert_eq!(ranges[2], [&entries[..2], &entries[3..4]]);
        assert_eq!(ranges[3], [&entries[6..7]]);
    }

    #[test]
    fn one_row_per_four_routes_includes_holes_and_repeated_sites() {
        let n = super::super::PARALLEL_MIN;
        // A 768-byte row contains four of these sites, even at the last
        // row. The second part overwrites one site from the first part.
        let mut pairs: Vec<_> = (0..n as u64).map(|i| (i * 192, i)).collect();
        pairs[n - 2] = (192, u64::MAX - 1);
        bald_test_support_par::par(|par| {
            let (left, right) = pairs.split_at(n / 2);
            let dense = DenseRoutes::from_parts(par, &[left, right]).unwrap();
            assert_eq!(dense.len(), n - 1);
            assert_eq!(dense.rows.len() * size_of::<super::RankRow>(), 8 * n);
            assert_eq!(dense.get(0), Some(0));
            assert_eq!(dense.get(192), Some(u64::MAX - 1));
            assert_eq!(dense.get((n as u64 - 2) * 192), None);
            assert_eq!(dense.get(pairs[n - 1].0), Some(n as u64 - 1));

            // One more row would exceed the storage budget.
            pairs[n - 1].0 += 192;
            assert!(DenseRoutes::from_parts(par, &[&pairs]).is_none());
        });
    }

    #[test]
    fn metadata_rows_preserve_high_address_holes() {
        for workers in [1, 4, 16] {
            let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
            bald_test_support_par::install(&pool, |par| {
                let highest = u64::MAX - (100_100 * 4 - 1);
                for base in [0, 4, 256, 512, highest] {
                    let mut pairs: Vec<_> = (0..100_003u64)
                        .filter(|i| i % 7 != 0)
                        .map(|i| (base + i * 4, u64::MAX ^ (i * 12_345)))
                        .collect();
                    for index in [0, 1, 2, 65_534, 65_535, 65_536, pairs.len() - 1] {
                        pairs.push((pairs[index].0, index as u64));
                    }
                    if base == highest {
                        pairs.push((u64::MAX - 3, u64::MAX - 1));
                    }
                    let expected: std::collections::HashMap<_, _> = pairs.iter().copied().collect();
                    let routes = DenseRoutes::from_parts(par, &[&pairs]).unwrap();
                    assert_eq!(routes.len(), expected.len());
                    assert_eq!(routes.iter().collect::<std::collections::HashMap<_, _>>(), expected);
                    for i in 0..100_100u64 {
                        let site = base + i * 4;
                        assert_eq!(routes.get(site), expected.get(&site).copied());
                        assert_eq!(routes.get(site + 1), None);
                    }
                    if let Some(before) = base.checked_sub(4) {
                        assert_eq!(routes.get(before), None);
                    }
                }
            });
        }
    }
}
