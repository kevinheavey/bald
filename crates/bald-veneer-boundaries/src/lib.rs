//! Repeated exact boundary queries over immutable, possibly folded placements.
use bald_input_types::FileRef;
use bald_layout_merge_types::OutputSectionId;
use bald_layout_placement::Placements;
use bald_veneer_calls::VeneerLayout;
use rayon::prelude::*;
use std::cell::OnceCell;

struct Chunk<'a> {
    start: usize,
    placements: &'a Placements,
    min: u64,
    max: u64,
}
impl Chunk<'_> {
    fn below(&self, output: OutputSectionId, limit: u64) -> Option<u64> {
        if self.min >= limit {
            None
        } else if self.max < limit {
            Some(self.max)
        } else {
            self.placements
                .iter()
                .skip(self.start)
                .take(256)
                .filter(|p| p.out_sec.output_section() == Some(output))
                .map(|p| p.offset)
                .filter(|&offset| offset < limit)
                .max()
        }
    }
}
// Each fold owns its buckets. Retaining these parts avoids a second full
// summary allocation and serial regrouping copy at the end of construction.
struct Part<'a> {
    buckets: [Vec<Chunk<'a>>; 64],
    maxima: [Option<u64>; 64],
    broad: Vec<Chunk<'a>>,
}
impl<'a> Part<'a> {
    fn new() -> Self {
        Self { buckets: std::array::from_fn(|_| Vec::new()), maxima: [None; 64], broad: Vec::new() }
    }
    fn add(&mut self, placements: &'a Placements, output: OutputSectionId) {
        let mut minima = [0u64; 64];
        let mut maxima = [0u64; 64];
        for start in (0..placements.len()).step_by(256) {
            let mut touched = 0u64;
            let mut broad = false;
            for p in placements.iter().skip(start).take(256) {
                if p.out_sec.output_section() != Some(output) {
                    continue;
                }
                let offset = p.offset;
                let bucket = offset >> 25;
                if bucket >= 64 {
                    broad = true;
                    break;
                }
                let bucket = bucket as usize;
                let bit = 1u64 << bucket;
                if touched & bit == 0 {
                    minima[bucket] = offset;
                    maxima[bucket] = offset;
                    touched |= bit;
                } else {
                    minima[bucket] = minima[bucket].min(offset);
                    maxima[bucket] = maxima[bucket].max(offset);
                }
            }
            if broad {
                // Keep all members, including earlier in-domain offsets.
                self.broad.push(Chunk { placements, start, min: 0, max: u64::MAX });
            } else {
                while touched != 0 {
                    let bucket = touched.trailing_zeros() as usize;
                    touched &= touched - 1;
                    self.maxima[bucket] = self.maxima[bucket].max(Some(maxima[bucket]));
                    self.buckets[bucket].push(Chunk { placements, start, min: minima[bucket], max: maxima[bucket] });
                }
            }
        }
    }
    fn below(&self, bucket: usize, output: OutputSectionId, limit: u64) -> Option<u64> {
        self.buckets
            .get(bucket)
            .into_iter()
            .flatten()
            .chain(self.broad.iter())
            .filter_map(|chunk| chunk.below(output, limit))
            .max()
    }
}
struct Index<'a> {
    // Parts move their metadata once; their summary buffers remain in place.
    parts: Vec<Part<'a>>,
    maxima: [Option<u64>; 64],
}
impl<'a> Index<'a> {
    fn of(parts: Vec<Part<'a>>) -> Self {
        let mut maxima = [None; 64];
        for part in &parts {
            for (all, value) in maxima.iter_mut().zip(&part.maxima) {
                *all = (*all).max(*value);
            }
        }
        Index { parts, maxima }
    }
}
/// One output's boundary index, built beside its inputs' end: the summaries
/// of a large output, or every input's start.
pub struct Prebuilt<'a>(Boundaries<'a>);
enum Boundaries<'a> {
    Index(Box<Index<'a>>),
    Starts(Vec<u64>),
}

/// Outputs above which each gets a list of its inputs' starts. Under
/// `--unique` an input has an output of its own, and neither a pass over all
/// inputs nor a table of 64 buckets for each output will do.
const MANY: usize = 16;

/// [`inputs_ends`] for many outputs, most of them small.
fn starts_and_ends<'view>(
    par: &bald_par::Par,
    layout: VeneerLayout<'view, '_>,
    files: &[FileRef<'_>],
    outputs: &[OutputSectionId],
) -> (Vec<u64>, Vec<Prebuilt<'view>>) {
    let mut slot = vec![u32::MAX; layout.outsecs.len()];
    for (at, output) in outputs.iter().enumerate() {
        slot[output.index()] = at as u32;
    }
    let slot = &slot;
    // Each input's output, start and end; an empty one has no end.
    let mut inputs: Vec<(u32, u64, Option<u64>)> = (par.iter(layout.placements).zip(files))
        .flat_map_iter(|(placements, file)| {
            placements.iter().enumerate().filter_map(move |(index, placement)| {
                let at = slot[placement.out_sec.output_section()?.index()];
                let size = file.section_geometry(index).0;
                (at != u32::MAX).then(|| (at, placement.offset, (size != 0).then(|| placement.offset + size)))
            })
        })
        .collect();
    par.sort_unstable(&mut inputs);
    let mut rest = &inputs[..];
    (outputs.iter().enumerate())
        .map(|(at, &output)| {
            let own = rest.split_off(..rest.partition_point(|input| input.0 == at as u32)).unwrap_or_default();
            let end = own.iter().filter_map(|input| input.2).max().unwrap_or(layout.outsecs[output].size);
            (end, Prebuilt(Boundaries::Starts(own.iter().map(|input| input.1).collect())))
        })
        .unzip()
}

/// Where the last nonempty input of each of `outputs` ends (the output's
/// size when it has none), and each output's boundary index: one pass over
/// the placements serves both.
pub fn inputs_ends<'view>(
    par: &bald_par::Par,
    layout: VeneerLayout<'view, '_>,
    files: &[FileRef<'_>],
    outputs: &[OutputSectionId],
) -> (Vec<u64>, Vec<Prebuilt<'view>>) {
    if outputs.len() > MANY {
        return starts_and_ends(par, layout, files, outputs);
    }
    let slot = |output: OutputSectionId| outputs.iter().position(|&o| o == output);
    let fresh = || (vec![None::<u64>; outputs.len()], outputs.iter().map(|_| Part::new()).collect::<Vec<_>>());
    // Each fold keeps its own 64-bucket part per output, and boundary queries
    // walk every part: let a fold span many files.
    let folds: Vec<(Vec<Option<u64>>, Vec<Part<'view>>)> = (par.iter(layout.placements).zip(files))
        .with_min_len(64)
        .fold(fresh, |(mut ends, mut parts), (placements, file)| {
            for (part, &output) in parts.iter_mut().zip(outputs) {
                part.add(placements, output);
            }
            for (index, placement) in placements.iter().enumerate() {
                let Some(at) = placement.out_sec.output_section().and_then(slot) else { continue };
                let size = file.section_geometry(index).0;
                if size != 0 {
                    let end = placement.offset + size;
                    ends[at] = Some(ends[at].map_or(end, |e: u64| e.max(end)));
                }
            }
            (ends, parts)
        })
        .collect();
    let mut ends = vec![None; outputs.len()];
    let mut parts: Vec<Vec<Part<'view>>> = outputs.iter().map(|_| Vec::with_capacity(folds.len())).collect();
    for (fold_ends, fold_parts) in folds {
        for ((end, fold_end), (all, part)) in ends.iter_mut().zip(fold_ends).zip(parts.iter_mut().zip(fold_parts)) {
            *end = (*end).max(fold_end);
            all.push(part);
        }
    }
    let ends = ends.iter().zip(outputs).map(|(end, &output)| end.unwrap_or(layout.outsecs[output].size)).collect();
    (ends, parts.into_iter().map(|parts| Prebuilt(Boundaries::Index(Box::new(Index::of(parts))))).collect())
}

/// Cache exact chunk summaries by address bucket. Query earlier maxima and
/// only the bucket containing the limit, with an exact out-of-domain fallback.
pub struct BoundarySearch<'view, 'link> {
    layout: VeneerLayout<'view, 'link>,
    output: OutputSectionId,
    end: u64,
    enabled: bool,
    chunks: OnceCell<Index<'view>>,
    /// Every input's start, sorted, if they were gathered.
    starts: Option<Vec<u64>>,
    ends: Vec<u64>,
    code: Vec<u64>,
}
impl<'view, 'link> BoundarySearch<'view, 'link> {
    pub fn new(layout: VeneerLayout<'view, 'link>, output: OutputSectionId, end: u64, range: u64) -> Self {
        // The direct table covers 2 GiB. Huge/sparse scripts keep the scan.
        let enabled = end < 2 << 30
            && end > range.saturating_mul(2)
            && layout.placements.iter().map(|p| p.len()).sum::<usize>() >= 65_536;
        Self { layout, output, end, enabled, chunks: OnceCell::new(), starts: None, ends: Vec::new(), code: Vec::new() }
    }
    /// Ends before script-created gaps are boundaries too. Ordinary layouts
    /// need only starts, keeping their construction and query costs unchanged.
    pub fn with_ends(mut self, ends: impl IntoIterator<Item = u64>) -> Self {
        self.ends = ends.into_iter().filter_map(|end| end.checked_next_multiple_of(4)).collect();
        self.ends.sort_unstable();
        self.ends.dedup();
        self
    }
    /// Where a script's code inputs start and end.
    pub fn with_code(mut self, edges: impl IntoIterator<Item = u64>) -> Self {
        self.code = edges.into_iter().collect();
        self.code.sort_unstable();
        self.code.dedup();
        self
    }
    /// The last edge of a code input below `limit`. Veneers belong beside
    /// code, as both references put them: a script may bound the data between
    /// or after it with symbols (`__table_start = .; *(.table) __table_end = .;`),
    /// and a program would read a veneer there as part of the table.
    pub fn code_below(&self, limit: u64) -> Option<u64> {
        let count = self.code.partition_point(|&edge| edge < limit);
        count.checked_sub(1).map(|at| self.code[at])
    }
    /// Use an index [`inputs_ends`] built for this output.
    pub fn with_index(mut self, index: Prebuilt<'view>) -> Self {
        match index.0 {
            Boundaries::Starts(starts) => self.starts = Some(starts),
            Boundaries::Index(index) if self.enabled => {
                let _ = self.chunks.set(*index);
            }
            Boundaries::Index(_) => {}
        }
        self
    }
    fn build(&self, par: &bald_par::Par) -> Index<'view> {
        let output = self.output;
        let parts: Vec<Part<'view>> = par
            .iter(self.layout.placements)
            .fold(
                || Box::new(Part::new()),
                |mut part, placements| {
                    part.add(placements, output);
                    part
                },
            )
            .map(|part| *part)
            .collect();
        Index::of(parts)
    }
    pub fn below(&self, par: &bald_par::Par, limit: u64) -> Option<u64> {
        // Empty orphan inputs can sit after a script's trailing assignments.
        // A veneer follows the last payload, ahead of those assignments.
        let limit = limit.min(self.end.next_multiple_of(4).saturating_add(1));
        let count = self.ends.partition_point(|&end| end < limit);
        let input_end = count.checked_sub(1).map(|i| self.ends[i]);
        if let Some(starts) = &self.starts {
            let before = starts.partition_point(|&start| start < limit).checked_sub(1).map(|at| starts[at]);
            return before.max(input_end).max(Some(self.end.next_multiple_of(4)).filter(|&end| end < limit));
        }
        if !self.enabled {
            return self.layout.boundary_below(par, self.output, limit, self.end).max(input_end);
        }
        let output = self.output;
        // A `OnceCell` (one thread, no waiting): building it in parallel
        // cannot hang.
        let index = self.chunks.get_or_init(|| self.build(par));
        let bucket = (limit >> 25).min(64) as usize;
        let earlier = index.maxima[..bucket].iter().flatten().copied().max();
        let near = par.iter(&index.parts).filter_map(|part| part.below(bucket, output, limit)).max();
        earlier.max(near).max(input_end).max(Some(self.end.next_multiple_of(4)).filter(|&end| end < limit))
    }
}

/// Prefer a following input boundary. A call near the start of a single
/// oversized input can instead reach a group placed before that input.
#[inline]
pub fn group_boundary(first: u64, reach: u64, mut below: impl FnMut(u64) -> Option<u64>) -> Option<u64> {
    below(first.saturating_add(reach))
        .filter(|&position| position > first)
        .or_else(|| below(first.saturating_add(1)).filter(|&position| first.saturating_sub(position) < reach))
}

/// The first boundary after `first`, if it is within `reach`.
pub fn next_boundary(first: u64, reach: u64, mut below: impl FnMut(u64) -> Option<u64>) -> Option<u64> {
    let mut after = |limit: u64| below(limit).filter(|&position| position > first);
    let (mut low, mut high) = (first.saturating_add(1), first.saturating_add(reach));
    let mut found = after(high)?;
    while low < high {
        let middle = low + (high - low) / 2;
        match after(middle) {
            Some(position) => (found, high) = (position, position + 1),
            None => low = middle + 1,
        }
    }
    Some(found)
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_layout_placement::{DROPPED, EH_FRAME_SEC, MERGE_SEC, Placement};

    fn view<'a, 'link>(placements: &'a [Placements]) -> VeneerLayout<'a, 'link> {
        VeneerLayout {
            ppc64_thunks: bald_elf_ppc64::ThunkPolicy { toc: 0, power10: true, save_restore: None },
            outsecs: &[],
            placements,
            values: &[],
            symbol_flags: &[],
            arm: None,
            arm_states: Box::leak(Box::default()),
            resolution: None,
            ppc64: None,
            ppc32: None,
            shared_plt: None,
            weak_plt: None,
            bti: false,
            lld: false,
            lazy_locals: None,
        }
    }

    #[test]
    fn next_boundary_is_the_first_past_a_branch_and_in_reach() {
        let boundaries = [0, 40, 100, 101, 400];
        let below = |limit| boundaries.into_iter().filter(|&at| at < limit).max();
        for first in 0..410 {
            for reach in [1, 2, 50, 300, 1000] {
                let expected = boundaries.into_iter().find(|&at| at > first && at < first + reach);
                assert_eq!(next_boundary(first, reach, below), expected, "{first} {reach}");
            }
        }
    }

    #[test]
    fn summaries_match_full_scan_for_folded_sparse_and_extreme_boundaries() {
        let output = OutputSectionId::from_u32(0);
        let other = OutputSectionId::from_u32(1);
        let mut data: Vec<_> = (0..1024)
            .map(|i| Placement {
                out_sec: match i % 7 {
                    0 => DROPPED,
                    1 => MERGE_SEC,
                    2 => EH_FRAME_SEC,
                    3 => other.into(),
                    _ => output.into(),
                },
                // Nonmonotonic, including far aliases and many in-range buckets.
                offset: (((i * 137 % 61) as u64) << 25) + (i % 5) as u64,
            })
            .collect();
        data.extend([0, 0, 2, 3, 4, u64::MAX - 1, u64::MAX].map(|offset| Placement { out_sec: output.into(), offset }));
        for workers in [1, 4] {
            let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
            bald_test_support_par::install(&pool, |par| {
                let placements = [Placements::from_values(&data)];
                let layout = view(&placements);
                for end in [0, 2, 3, 4, u64::MAX - 3] {
                    let search = BoundarySearch { enabled: true, ..BoundarySearch::new(layout, output, end, 1) };
                    assert!(search.chunks.get().is_none());
                    for limit in [
                        0,
                        1,
                        2,
                        3,
                        4,
                        5,
                        1 << 25,
                        (1 << 25) + 1,
                        (2 << 30) - 1,
                        2 << 30,
                        (2 << 30) + 1,
                        1 << 32,
                        u64::MAX - 1,
                        u64::MAX,
                    ] {
                        let reachable = limit.min(end.next_multiple_of(4).saturating_add(1));
                        assert_eq!(search.below(par, limit), layout.boundary_below(par, output, reachable, end));
                    }
                    assert!(search.chunks.get().is_some());
                }
            });
        }
    }

    #[test]
    fn empty_files_and_absent_outputs_keep_the_padded_end_boundary() {
        bald_test_support_par::par(|par| {
            let output = OutputSectionId::from_u32(0);
            let absent = [Placement { out_sec: DROPPED, offset: u64::MAX }];
            let placements = [Placements::default(), Placements::from_values(&absent)];
            let layout = view(&placements);
            let search = BoundarySearch { enabled: true, ..BoundarySearch::new(layout, output, 2, 1) };
            assert_eq!(search.below(par, 4), None);
            assert_eq!(search.below(par, 5), Some(4));
            let index = search.chunks.get().unwrap();
            assert!(index.parts.iter().all(|part| part.broad.is_empty() && part.buckets.iter().all(Vec::is_empty)));
        });
    }

    #[test]
    fn many_files_merge_exact_maxima_across_parallel_fold_parts() {
        let output = OutputSectionId::from_u32(0);
        let other = OutputSectionId::from_u32(1);
        let mut files: Vec<Vec<Placement>> = (0..64)
            .map(|file| {
                (0..1024)
                    .map(|symbol| Placement {
                        out_sec: if symbol % 7 == 0 { other.into() } else { output.into() },
                        offset: (((file * 37 + symbol * 17) % 61) as u64) * (1 << 25) + (symbol % 11) as u64,
                    })
                    .collect()
            })
            .collect();
        files[31][513].offset = u64::MAX;
        for workers in [1, 4] {
            let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
            bald_test_support_par::install(&pool, |par| {
                let placements: Vec<_> = files.iter().map(|file| Placements::from_values(file)).collect();
                let layout = view(&placements);
                let search = BoundarySearch::new(layout, output, 1 << 30, 1 << 27);
                for limit in [0, 1, 2, (1 << 25) - 1, 1 << 25, (1 << 25) + 1, 1 << 29, (2 << 30) - 1, 2 << 30, u64::MAX]
                {
                    assert_eq!(
                        search.below(par, limit),
                        layout.boundary_below(par, output, limit.min((1 << 30) + 1), 1 << 30)
                    );
                }
                assert!(search.chunks.get().is_some());
            });
        }
    }

    #[test]
    fn ordinary_bucket_queries_and_small_fallback_match_full_scan() {
        bald_test_support_par::par(|par| {
            let output = OutputSectionId::from_u32(0);
            let data: Vec<_> =
                (0..65_536).map(|i| Placement { out_sec: output.into(), offset: (i % 4096) as u64 * 32769 }).collect();
            let placements = [Placements::from_values(&data)];
            let layout = view(&placements);
            let large = BoundarySearch::new(layout, output, 1 << 30, 1 << 27);
            let small = BoundarySearch::new(layout, output, 2, 1 << 27);
            let huge = BoundarySearch::new(layout, output, 2 << 30, 1 << 27);
            assert!(large.chunks.get().is_none());
            for limit in [0, 1, 2, 3, 4, 1 << 25, (1 << 25) + 1, 1 << 27, (1 << 30) + 1] {
                assert_eq!(large.below(par, limit), layout.boundary_below(par, output, limit, 1 << 30));
                assert_eq!(small.below(par, limit), layout.boundary_below(par, output, limit.min(5), 2));
            }
            assert!(large.chunks.get().is_some());
            assert!(small.chunks.get().is_none());
            assert_eq!(huge.below(par, u64::MAX), layout.boundary_below(par, output, u64::MAX, 2 << 30));
            assert!(huge.chunks.get().is_none());
        });
    }

    #[test]
    fn trailing_empty_inputs_do_not_offer_boundaries_past_the_payload() {
        bald_test_support_par::par(|par| {
            let output = OutputSectionId::from_u32(0);
            let data = [
                Placement { out_sec: output.into(), offset: 0 },
                Placement { out_sec: output.into(), offset: 1 << 28 },
            ];
            let placements = [Placements::from_values(&data)];
            let layout = view(&placements);
            for enabled in [false, true] {
                let search =
                    BoundarySearch { enabled, ..BoundarySearch::new(layout, output, 6, 1) }.with_ends([6, 1 << 28]);
                assert_eq!(search.below(par, 8), Some(0));
                assert_eq!(search.below(par, 9), Some(8));
                assert_eq!(search.below(par, u64::MAX), Some(8));
            }
        });
    }
}

#[cfg(test)]
mod gap_tests {
    use super::BoundarySearch;
    use bald_layout_merge_types::OutputSectionId;
    use bald_layout_placement::{Placement, Placements};
    use bald_veneer_calls::VeneerLayout;

    #[test]
    fn input_ends_before_script_holes_are_reachable_boundaries() {
        bald_test_support_par::par(|par| {
            let output = OutputSectionId::from_u32(0);
            let pieces = [
                Placement { out_sec: output.into(), offset: 0 },
                Placement { out_sec: output.into(), offset: 0x8000008 },
            ];
            let placements = [Placements::from_values(&pieces)];
            let layout = VeneerLayout {
                ppc64_thunks: bald_elf_ppc64::ThunkPolicy { toc: 0, power10: true, save_restore: None },
                outsecs: &[],
                placements: &placements,
                values: &[],
                symbol_flags: &[],
                arm: None,
                arm_states: Box::leak(Box::default()),
                resolution: None,
                ppc64: None,
                ppc32: None,
                shared_plt: None,
                weak_plt: None,
                bti: false,
                lld: true,
                lazy_locals: None,
            };
            // The addressed layout anchors beyond an ALIGN gap to the second
            // input, even when a fresh provisional bin places it elsewhere.
            assert_eq!(layout.insertion_anchor(output, &[(0, 0), (0, 1)], 0x8000010, |_, _| true), Some((0, 1, 8)));
            assert_eq!(layout.insertion_anchor(output, &[(0, 0), (0, 1)], 0x8000008, |_, _| true), Some((0, 1, 0)));
            let search = BoundarySearch::new(layout, output, 0x8000010, 1 << 27).with_ends([8, 0x8000010]);
            assert_eq!(search.below(par, 0x7f00000), Some(8));
            assert_eq!(search.below(par, 8), Some(0));
        });
    }
}

#[cfg(test)]
mod boundary_tests {
    use super::group_boundary;

    fn select(first: u64, reach: u64, boundaries: &[u64]) -> Option<u64> {
        group_boundary(first, reach, |limit| boundaries.iter().copied().filter(|&at| at < limit).max())
    }

    #[test]
    fn oversized_powerpc_and_aarch64_inputs_can_use_their_leading_boundary() {
        for range in [1 << 25, 1 << 27] {
            let reach = range - (1 << 20);
            let boundaries = [0, range + 4096];
            assert_eq!(select(0, reach, &boundaries), Some(0));
            assert_eq!(select(4, reach, &boundaries), Some(0));
            assert_eq!(select(range, reach, &boundaries), Some(range + 4096));
            assert_eq!(select(range / 2, reach, &[0, range * 2]), Some(0));
            assert_eq!(select(range, reach, &[0, range * 2]), None);
        }
    }

    #[test]
    fn normal_forward_preference_and_strict_reach_are_unchanged() {
        assert_eq!(select(100, 100, &[0, 80, 120, 160, 200]), Some(160));
        assert_eq!(select(100, 100, &[0]), None);
        assert_eq!(select(100, 100, &[1]), Some(1));
        assert_eq!(select(0, 100, &[]), None);
        assert_eq!(select(u64::MAX - 8, 16, &[u64::MAX - 12]), Some(u64::MAX - 12));
    }
}
