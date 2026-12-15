//! Original read placeholders and post-plugin archive insertion order.
use bald_input_types::{LtoUnit, RawInput};
use std::ops::Range;

struct Read {
    /// Zero for a regular input. Archive runs are numbered from one.
    archive: usize,
    /// Original read that precedes this archive in physical input order.
    preceding: usize,
    /// One-based pre-codegen load rank, or zero if unselected.
    load: usize,
}

/// Cold state created only for a GNU plugin compilation.
pub struct ReadOrder {
    reads: Vec<Read>,
    archives: usize,
}

/// Consume the compacted inputs once, in their original order. Several
/// unclaimed members may occupy the same gap, including the final one.
struct Remaining(Range<usize>);
impl Remaining {
    fn before(&mut self, gap: usize) -> Option<Range<usize>> {
        if gap < self.0.start || gap > self.0.end {
            return None;
        }
        Some(std::mem::replace(&mut self.0.start, gap)..gap)
    }
}

struct Capture<'a> {
    order: ReadOrder,
    previous_archive: Option<(&'a str, u32)>,
    preceding: usize,
}

impl<'a> Capture<'a> {
    fn new(count: usize) -> Self {
        Self {
            order: ReadOrder { reads: Vec::with_capacity(count), archives: 0 },
            previous_archive: None,
            preceding: count,
        }
    }

    fn record(&mut self, archive: Option<(&'a str, u32)>, load: usize) {
        let archive_number = if archive.is_some() {
            if archive != self.previous_archive {
                self.order.archives += 1;
            }
            self.order.archives
        } else {
            if load != 0 {
                self.preceding = self.order.reads.len();
            }
            0
        };
        self.previous_archive = archive;
        self.order.reads.push(Read { archive: archive_number, preceding: self.preceding, load });
    }
}

fn archive(name: &str, length: u32, rank: u32) -> Option<(&str, u32)> {
    (length != 0).then(|| (&name[..length as usize], rank))
}

impl ReadOrder {
    /// Record physical input occurrences before plugin claims replace IR.
    /// Unclaimed fat members still delimit their archives. Their positions
    /// are gaps in the compacted inputs, ordered by the original read.
    pub fn capture<'link>(
        inputs: &[RawInput<'link>],
        live: Option<&[bool]>,
        load_ranks: Option<&[usize]>,
        pending: impl ExactSizeIterator<Item = (usize, &'link LtoUnit<'link>)>,
    ) -> Option<Self> {
        let mut capture = Capture::new(inputs.len() + pending.len());
        let record = |capture: &mut Capture<'link>, range: Range<usize>| {
            for index in range {
                let home = match &inputs[index] {
                    RawInput::Object(object) => {
                        archive(object.name, object.origin.archive_name_len(), object.origin.rank())
                    }
                    RawInput::Lto(unit) => archive(unit.name, unit.archive_name_len, unit.rank),
                    RawInput::Member(unit) => archive(unit.name, unit.archive_name_len, unit.rank),
                    RawInput::Dso(_) => None,
                };
                let load = if live.is_none_or(|live| live[index]) {
                    load_ranks.map_or(index, |ranks| ranks[index]) + 1
                } else {
                    0
                };
                capture.record(home, load);
            }
        };
        let mut remaining = Remaining(0..inputs.len());
        for (gap, unit) in pending {
            let prefix = remaining.before(gap)?;
            record(&mut capture, prefix);
            capture.record(archive(unit.name, unit.archive_name_len, unit.rank), 0);
        }
        record(&mut capture, remaining.0);
        Some(capture.order)
    }
    fn placements(&self, mapping: Vec<Option<usize>>, extracted: impl Iterator<Item = u32>) -> Vec<usize> {
        let count = self.reads.len();
        // Selected IR and DSO placeholders survive even when no native
        // object remains. Compaction can leave sparse original read ranks.
        let mut ordered: Vec<_> = self
            .reads
            .iter()
            .enumerate()
            .filter_map(|(index, read)| (read.load != 0).then_some((read.load, index)))
            .collect();
        if !ordered.windows(2).all(|pair| pair[0].0 <= pair[1].0) {
            ordered.sort_unstable_by_key(|&(load, _)| load);
        }
        let mut archive_tails = vec![0; self.archives + 1];
        let mut run_tails = vec![0; count + 1];
        let mut regular = count;
        for (slot, &(_, index)) in ordered.iter().enumerate() {
            let archive = self.reads[index].archive;
            if archive == 0 {
                regular = index;
            } else {
                archive_tails[archive] = slot + 1;
            }
            run_tails[regular] = slot + 1;
        }
        let mut fresh: Vec<_> = mapping
            .iter()
            .zip(extracted)
            .filter_map(|(&index, extraction)| {
                let index = index?;
                let read = &self.reads[index];
                if read.load != 0 || extraction == 0 || read.archive == 0 {
                    return None;
                }
                let tail = archive_tails[read.archive];
                // A rescan extends an already visited archive immediately
                // after its last member. A newly selected archive follows
                // the end of the preceding regular input's run.
                Some(if tail != 0 { (tail, false, index) } else { (run_tails[read.preceding], true, index) })
            })
            .collect();
        // Preserve archive-map order within each insertion point. A read
        // that produced several native objects enters the timeline once.
        fresh.sort_unstable();
        fresh.dedup();
        let mut fresh = fresh.into_iter().peekable();
        let mut positions = vec![0; count];
        let mut placed = 0;
        for (rank, original) in
            std::iter::once(None).chain(ordered.into_iter().map(|(_, index)| Some(index))).enumerate()
        {
            if let Some(index) = original {
                placed += 1;
                positions[index] = placed;
            }
            while let Some((_, _, index)) = fresh.next_if(|&(after, _, _)| after == rank) {
                placed += 1;
                positions[index] = placed;
            }
        }
        mapping.into_iter().map(|index| index.map_or(0, |index| positions[index])).collect()
    }
}
/// How codegen changed the pre-plugin input list. Both placement and
/// extraction reports use these occurrence numbers.
pub struct OutputOrigins {
    kept: Vec<usize>,
    /// Final input ordinal and original read number of each restored member.
    restored: Vec<(usize, usize)>,
    generated: Range<usize>,
}

impl OutputOrigins {
    /// Keep the original read numbers alongside the final input ordinals.
    /// The claims already tracked the compacted input index of each native
    /// output. Reinsert skipped fat inputs in that numbering once.
    pub fn new(
        mut kept: Vec<usize>,
        pending_gaps: impl Iterator<Item = usize>,
        mut restored: Vec<(usize, usize)>,
        generated: Range<usize>,
        holders: usize,
    ) -> Self {
        let mut gaps = pending_gaps.peekable();
        if gaps.peek().is_some() {
            let mut skipped = 0;
            for index in &mut kept {
                while gaps.next_if(|&gap| gap <= *index).is_some() {
                    skipped += 1;
                }
                *index += skipped;
            }
        }
        // COMDAT holders are inserted at the front of the generated span,
        // after the native fat members have already been restored.
        for (input, _) in &mut restored {
            if *input >= generated.start {
                *input += holders;
            }
        }
        Self { kept, restored, generated }
    }

    pub fn is_generated(&self, input: usize) -> bool {
        self.generated.contains(&input)
    }

    pub fn original_read(&self, input: usize) -> Option<usize> {
        if self.generated.contains(&input) {
            return None;
        }
        match self.restored.binary_search_by_key(&input, |&(position, _)| position) {
            Ok(slot) => Some(self.restored[slot].1),
            Err(restored_before) => {
                let generated_before = if input >= self.generated.end { self.generated.len() } else { 0 };
                self.kept.get(input - restored_before - generated_before).copied()
            }
        }
    }

    /// GNU placement ranks in native output order. Backend-added libraries
    /// follow the original reads; generated objects keep their insertion slot.
    pub fn placements(&self, order: &ReadOrder, inputs: &[usize], extracted: &[u32]) -> Vec<usize> {
        let mapping = inputs.iter().map(|&input| self.original_read(input)).collect();
        let extraction_order = || inputs.iter().map(|&input| extracted[input]);
        let mut ranks = order.placements(mapping, extraction_order());
        let last = ranks.iter().copied().max().unwrap_or(0);
        for (rank, order) in ranks.iter_mut().zip(extraction_order()) {
            if *rank == 0 && order != 0 {
                *rank = last + order as usize;
            }
        }
        ranks
    }
}

#[cfg(test)]
mod tests {
    use super::{Capture, OutputOrigins, ReadOrder};
    use bald_input_origin::{Origin, Source};
    use bald_input_types::{LtoUnit, RawInput};

    #[test]
    fn rejected_gaps_do_not_consume_or_repeat_inputs() {
        let mut remaining = super::Remaining(0..3);
        assert_eq!(remaining.before(0), Some(0..0));
        assert_eq!(remaining.before(2), Some(0..2));
        assert_eq!(remaining.before(1), None);
        assert_eq!(remaining.before(4), None);
        assert_eq!(remaining.before(3), Some(2..3));
        assert_eq!(remaining.before(3), Some(3..3));
        assert!(remaining.0.is_empty());
    }

    fn source(name: &str, archive: u32, rank: u32) -> Source<'_> {
        Origin::default().with_archive_name_len(archive).with_rank(rank).source(name)
    }

    fn history(sources: &[Source<'_>], live: &[bool], order: &[usize]) -> ReadOrder {
        let mut capture = Capture::new(sources.len());
        for (index, source) in sources.iter().enumerate() {
            let (name, member) = source.encoded_parts();
            capture
                .record(member.map(|_| (name, source.origin.rank())), if live[index] { order[index] + 1 } else { 0 });
        }
        capture.order
    }

    #[test]
    fn capture_keeps_fat_members_in_their_original_input_gaps() {
        let unit = |name, archive_name_len, rank| LtoUnit {
            grouped: false.into(),
            name,
            archive_name_len,
            archive_offset: None,
            rank,
            read_until: rank,
            data: &[],
            syms: None,
            meta: &[],
            lazy: archive_name_len != 0,
            has_object_only: false,
        };
        let main = unit("main.bc", 0, 1);
        let a = unit("A(a.o)", 1, 2);
        let a2 = unit("A(a2.o)", 1, 2);
        let b = unit("B(b.o)", 1, 4);
        let tail = unit("tail.bc", 0, 3);
        let inputs = [RawInput::Lto(&main), RawInput::Lto(&tail)];
        assert!(ReadOrder::capture(&inputs, None, None, [(2, &a), (1, &b)].into_iter()).is_none());
        assert!(ReadOrder::capture(&inputs, None, None, [(3, &a)].into_iter()).is_none());
        let pending = [(1, &a), (1, &a2), (2, &b)];
        let h = ReadOrder::capture(&inputs, Some(&[true, true]), Some(&[0, 7]), pending.into_iter()).unwrap();
        let archives: Vec<_> = h.reads.iter().map(|read| read.archive).collect();
        assert_eq!(archives, [0, 1, 1, 0, 2]);
        assert_eq!(h.placements((0..archives.len()).map(Some).collect(), [0, 2, 1, 0, 3].into_iter()), [1, 2, 3, 4, 5]);
    }
    #[test]
    fn sparse_outputs_keep_boundaries_and_repeated_current_sources() {
        let unused: Vec<_> = (0..32).map(|i| format!("B(unused{i}.o)")).collect();
        let a = source("A(a.o)", 1, 2);
        let main = source("main.bc", 0, 1);
        let tail = source("tail.o", 0, 3);
        let mut original = vec![main, a];
        original.extend(unused.iter().map(|name| source(name, 1, 2)));
        original.push(tail);
        let mut live = vec![false; original.len()];
        live[0] = true;
        live[1] = true;
        live[original.len() - 1] = true;
        let mut order: Vec<_> = (0..original.len()).collect();
        order[original.len() - 1] = 2;
        let h = history(&original, &live, &order);
        assert_eq!(
            h.placements(vec![Some(1), Some(1), Some(original.len() - 1), None], [0; 4].into_iter()),
            [2, 2, 3, 0]
        );
    }
    #[test]
    fn untouched_archive_joins_preceding_regular_child_run() {
        let s = [source("main.bc", 0, 1), source("A(a.o)", 1, 2), source("B(b.o)", 1, 3), source("tail.o", 0, 4)];
        let h = history(&s, &[true, false, true, true], &[0, 1, 1, 2]);
        assert_eq!(h.placements((0..s.len()).map(Some).collect(), [0, 1, 0, 0].into_iter()), [1, 3, 2, 4]);
    }
    #[test]
    fn multiple_native_outputs_share_a_fresh_archive_read() {
        let s = [source("main.bc", 0, 1), source("A(a.o)", 1, 2), source("tail.o", 0, 3)];
        let h = history(&s, &[true, false, true], &[0, 1, 2]);
        assert_eq!(h.placements(vec![Some(0), Some(1), Some(1), Some(2)], [0, 1, 2, 0].into_iter()), [1, 2, 2, 3]);
    }
    #[test]
    fn ir_archive_placeholder_anchors_later_native_members() {
        let s = [
            source("main.bc", 0, 1),
            source("A(ir.bc)", 1, 2),
            source("A(a.o)", 1, 2),
            source("A(a2.o)", 1, 2),
            source("B(b.o)", 1, 3),
            source("tail.so", 0, 4),
        ];
        let h = history(&s, &[true, true, false, false, true, true], &[0, 1, 2, 3, 2, 3]);
        assert_eq!(h.placements((0..s.len()).map(Some).collect(), [0, 0, 2, 1, 0, 0].into_iter()), [1, 2, 3, 4, 5, 6]);
    }
    #[test]
    fn read_ranks_survive_groups_and_repeated_member_names() {
        let names = ["path(with)paren.a(m.o)".to_owned(), "path(with)paren.a(m.o)".to_owned()];
        let s = [
            source("main.bc", 0, 1),
            source(&names[0], 17, 2),
            source("middle.so", 0, 3),
            source(&names[1], 17, 2),
            source("tail.bc", 0, 5),
        ];
        let h = history(&s, &[true, true, true, false, true], &[0, 20, 10, 30, 40]);
        assert_eq!(
            h.placements(vec![Some(0), Some(1), Some(2), Some(3), Some(4), None], [0, 0, 0, 1, 0, 0].into_iter()),
            [1, 3, 2, 4, 5, 0]
        );
    }

    #[test]
    fn output_occurrences_survive_plugin_replacement_and_fat_restoration() {
        let s = [
            source("head.o", 0, 1),
            source("A(member.o)", 1, 2),
            source("input.bc", 0, 3),
            source("A(member.o)", 1, 2),
            source("other.o", 0, 4),
            source("B(unrestored.o)", 1, 5),
            source("B(restored.o)", 1, 5),
        ];
        let h = history(&s, &[true, true, true, false, true, false, false], &[0, 1, 2, 0, 3, 0, 0]);
        // Reads 3, 5 and 6 were pending. Two native outputs share ID 1.
        // Read 2 was compiled. Restored input 3 precedes codegen, while
        // the restored input at 7 moves when a holder joins the span.
        let output = OutputOrigins::new(vec![0, 1, 1, 3], [3, 4, 4].into_iter(), vec![(3, 3), (7, 6)], 4..7, 1);
        let mapped: Vec<_> = (0..10).map(|input| output.original_read(input)).collect();
        assert_eq!(mapped, [Some(0), Some(1), Some(1), Some(3), None, None, None, Some(4), Some(6), None]);
        assert_eq!(
            output.placements(&h, &[3, 0, 2, 7, 8, 9, 4], &[0, 0, 0, 2, 0, 0, 0, 0, 1, 3]),
            [4, 1, 2, 5, 6, 9, 0]
        );
    }

    #[test]
    fn extensions_of_loaded_archives_precede_new_archive_runs_at_the_same_tail() {
        let s = [
            source("head.o", 0, 1),
            source("A(a.o)", 1, 2),
            source("B(b.o)", 1, 3),
            source("B(extra.o)", 1, 3),
            source("C(c.o)", 1, 4),
            source("tail.o", 0, 5),
        ];
        let order = history(&s, &[true, false, true, false, false, true], &[0, 0, 1, 0, 0, 2]);
        assert_eq!(
            order.placements((0..s.len()).map(Some).collect(), [0, 1, 0, 2, 3, 0].into_iter()),
            [1, 4, 2, 3, 5, 6]
        );
    }
}
