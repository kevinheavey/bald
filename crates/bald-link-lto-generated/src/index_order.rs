//! Public ThinLTO input order follows loading, independently of resolution positions.
use bald_input_types::{LtoUnit, RawInput};
use bald_resolve_scan_order::ScanOrder;
use rustc_hash::FxHashMap;

pub fn ranks(
    raw: &[RawInput<'_>],
    deferred: &[(usize, usize)],
    extracted: &[u32],
    load_order: Option<&[u32]>,
) -> Vec<usize> {
    if let Some(ranks) = load_order.filter(|_| deferred.is_empty()) {
        return ranks.iter().map(|&rank| rank as usize).collect();
    }
    let mut loaded: Vec<_> = load_order.map_or_else(
        || {
            let scan = ScanOrder::new(raw);
            (0..raw.len()).map(|i| scan.archive_start(i)).collect()
        },
        |ranks| ranks.iter().map(|&rank| rank as usize).collect(),
    );
    if load_order.is_some() {
        if !restore_deferred(&mut loaded, extracted, deferred) {
            return loaded;
        }
    } else {
        for &(member, at) in deferred {
            loaded[member] = loaded[member].max(at);
        }
    }
    let mut inputs: Vec<_> = (0..raw.len()).collect();
    inputs.sort_by_key(|&i| (loaded[i], extracted[i]));
    let mut positions = vec![0; raw.len()];
    for (position, input) in inputs.into_iter().enumerate() {
        positions[input] = position;
    }
    positions
}

/// The COMMON rescan makes selected IR eager at its archive's physical slot.
/// Keep its original arrival after the eager inputs read before extraction.
fn restore_deferred(loaded: &mut [usize], extracted: &[u32], deferred: &[(usize, usize)]) -> bool {
    let mut latest = 0;
    let frontiers: Vec<_> = loaded
        .iter()
        .zip(extracted)
        .map(|(&rank, &member)| {
            if member == 0 {
                latest = latest.max(rank);
            }
            latest
        })
        .collect();
    let mut changed = false;
    for &(member, at) in deferred {
        let rank = loaded[member].max(frontiers[at]);
        changed |= rank != loaded[member];
        loaded[member] = rank;
    }
    changed
}

/// GNU's replacement point ignores members claimed only to inspect a COMMON.
pub fn ordinary_position(claimed: &[bald_lto_resolution::ClaimedFile<'_>]) -> usize {
    claimed.iter().find(|file| !file.probed()).map_or(usize::MAX, |file| file.position.index)
}

/// ld.lld's generated objects go in command-line order at the first claimed
/// file, as GNU ld puts them, so their sections (`.init_array` entries)
/// precede later native objects' (LLD #38738 appended them after them all).
/// With an archive index order the inputs are in load order instead (unread
/// members first, at rank 0) and a claim's position is its load rank, so
/// compare ranks; comparing input positions there put the output before
/// `crt1.o` and `crtbeginT.o`, where static unwinding cannot see its
/// `.eh_frame`.
pub fn lld_position(
    positions: &[usize],
    claimed: &[bald_lto_resolution::ClaimedFile<'_>],
    ranks: Option<&[usize]>,
) -> usize {
    let first = ordinary_position(claimed);
    match ranks {
        Some(ranks) => positions.partition_point(|&position| ranks[position] < first),
        None => positions.partition_point(|&position| position < first),
    }
}

/// A group-revisit claim arrives after the plain inputs already read, even
/// when its archive is physically before them. Keep layout positions separate
/// from this replacement frontier.
pub fn read_frontier(
    kept: &[RawInput<'_>],
    positions: &[usize],
    claimed: &[bald_lto_resolution::ClaimedFile<'_>],
    ranks: Option<&[usize]>,
    member: bool,
) -> usize {
    let first = ordinary_position(claimed);
    if member && let Some(ranks) = ranks.filter(|_| first != usize::MAX) {
        return kept
            .iter()
            .zip(positions)
            .rposition(|(unit, &position)| ranks[position] < ranks[first] && unit.is_plain_input())
            .map_or(0, |index| index + 1);
    }
    positions.partition_point(|&position| position < first)
}

pub enum Inputs<'link> {
    Physical { position: usize, inputs: std::vec::IntoIter<RawInput<'link>> },
    Indexed(std::vec::IntoIter<(usize, RawInput<'link>)>),
}
impl<'link> Iterator for Inputs<'link> {
    type Item = (usize, RawInput<'link>);
    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Physical { position, inputs } => {
                let unit = inputs.next()?;
                let index = *position;
                *position += 1;
                Some((index, unit))
            }
            Self::Indexed(inputs) => inputs.next(),
        }
    }
}
pub fn inputs<'link>(raw: Vec<RawInput<'link>>, ranks: Option<&[usize]>) -> Inputs<'link> {
    match ranks {
        None => Inputs::Physical { position: 0, inputs: raw.into_iter() },
        Some(ranks) => {
            let mut inputs: Vec<_> = raw.into_iter().enumerate().collect();
            inputs.sort_by_key(|&(index, _)| ranks[index]);
            Inputs::Indexed(inputs.into_iter())
        }
    }
}

impl<'link> Inputs<'link> {
    pub fn lto_prefix(&self) -> Vec<&'link LtoUnit<'link>> {
        self.indexed_lto_prefix().into_iter().map(|(_, unit)| unit).collect()
    }

    /// Borrow the next IR run with the original positions used by archive selection.
    pub fn indexed_lto_prefix(&self) -> Vec<(usize, &'link LtoUnit<'link>)> {
        let lto = |(index, input): (usize, &RawInput<'link>)| match input {
            RawInput::Lto(unit) => Some((index, *unit)),
            RawInput::Object(_) | RawInput::Member(_) | RawInput::Dso(_) => None,
        };
        match self {
            Self::Physical { position, inputs } => (*position..).zip(inputs.as_slice()).map_while(lto).collect(),
            Self::Indexed(inputs) => inputs.as_slice().iter().map(|(i, unit)| (*i, unit)).map_while(lto).collect(),
        }
    }
}

pub fn next_claim_name<'link>(
    unit: &bald_input_types::LtoUnit<'link>,
    names: &mut FxHashMap<std::borrow::Cow<'link, str>, usize>,
    lld: bool,
    index_options: Option<(&[String], bool)>,
) -> String {
    let mut base = bald_link_lto_plugin::module_name(unit.name, unit.archive_name_len, unit.archive_offset, lld);
    if let Some((options, plain)) = index_options
        && (plain || unit.archive_name_len != 0)
        && let Some(replaced) = bald_lto_assembly::skipped::replace_object_suffix(&base, options)
    {
        base = std::borrow::Cow::Owned(replaced);
    }
    let seen = names.entry(base.clone()).or_default();
    *seen += 1;
    if *seen == 1 { base.into_owned() } else { format!("{base}#{seen}") }
}

#[cfg(test)]
mod tests {
    use super::{lld_position, ranks, read_frontier, restore_deferred};
    use bald_input_types::{LtoUnit, RawInput};

    fn units() -> Vec<LtoUnit<'static>> {
        (0..4)
            .map(|index| LtoUnit {
                grouped: false.into(),
                name: "unit.o",
                archive_name_len: 0,
                archive_offset: None,
                rank: index * 2 + 2,
                read_until: index * 2 + 2,
                data: &[],
                syms: Some(&[]),
                meta: &[],
                lazy: false,
                has_object_only: false,
            })
            .collect()
    }

    #[test]
    fn batched_members_keep_physical_indices_in_both_orders() {
        let units = units();
        for (order, expected) in [(None, [1, 2, 3]), (Some([2, 3, 1, 0]), [2, 0, 1])] {
            let raw = units.iter().map(RawInput::Lto).collect();
            let mut inputs = super::inputs(raw, order.as_ref().map(|r| r.as_slice()));
            inputs.next().unwrap();
            let prefix = inputs.indexed_lto_prefix();
            assert_eq!(prefix.len(), expected.len());
            for ((index, unit), original) in prefix.into_iter().zip(expected) {
                assert_eq!(index, original);
                assert!(std::ptr::eq(unit, &units[index]));
                assert_eq!(inputs.next().unwrap().0, original);
            }
        }
    }

    #[test]
    fn eager_common_rescan_keeps_original_member_after_its_read_boundary() {
        // Member 0 was selected only after eager DSO 1 and object 2. The
        // rescan makes it eager at 0; member 3 was newly selected later.
        for mut ranks in [vec![1, 2, 3, 4], vec![3, 1, 2, 4]] {
            restore_deferred(&mut ranks, &[1, 0, 0, 2], &[(0, 2)]);
            assert!(ranks[0] >= ranks[1] && ranks[0] >= ranks[2]);
            assert!(ranks[0] < ranks[3]);
        }
        // A late member physically before the boundary must not move the
        // earlier IR arrival past that later extraction.
        let mut ranks = vec![1, 8, 2, 3];
        restore_deferred(&mut ranks, &[1, 2, 0, 0], &[(0, 3)]);
        assert_eq!(ranks, [3, 8, 2, 3]);
    }

    #[test]
    fn genuine_common_claim_precedes_the_member_its_reference_extracts() {
        let mut units = units();
        for unit in &mut units[1..3] {
            unit.lazy = true;
            unit.name = "lib.a(unit.o)";
            unit.archive_name_len = 5;
            unit.rank = 4;
        }
        let raw: Vec<_> = units.iter().map(RawInput::Lto).collect();
        let order = ranks(&raw, &[], &[0, 2, 1, 0], None);
        assert!(order[0] < order[2] && order[2] < order[1] && order[1] < order[3]);
    }

    fn claim(index: usize) -> [bald_lto_resolution::ClaimedFile<'static>; 1] {
        let mut claim = bald_lto_resolution::ClaimedFile {
            id: bald_lto_abi::PluginId(0).claim(bald_lto_abi::LocalHandle(0)),
            mode: bald_lto_resolution::ClaimMode::Loaded,
            name: "lib.a(unit.o)",
            position: Default::default(),
            symbols: Vec::new(),
            excluded: false,
        };
        claim.position.index = index;
        [claim]
    }

    #[test]
    fn lld_output_takes_the_claimed_members_load_slot() {
        // Unread members 4 and 5 lead at rank 0; then crt1.o 0, main.o 1, the
        // claimed member 2 (its position is its load rank, 3) and object 3.
        let ranks = [1, 2, 3, 4, 0, 0];
        assert_eq!(lld_position(&[4, 5, 0, 1, 3], &claim(3), Some(&ranks)), 4);
        assert_eq!(lld_position(&[0, 1, 3, 4, 5], &claim(2), None), 2);
    }

    #[test]
    fn group_revisit_output_follows_the_already_read_plain_input() {
        let units = units();
        let raw: Vec<_> = units.iter().map(RawInput::Lto).collect();
        let order = ranks(&raw, &[(0, 1)], &[1, 0, 0, 0], None);
        let claimed = [bald_lto_resolution::ClaimedFile {
            id: bald_lto_abi::PluginId(0).claim(bald_lto_abi::LocalHandle(0)),
            mode: bald_lto_resolution::ClaimMode::Loaded,
            name: "lib.a(unit.o)",
            position: Default::default(),
            symbols: Vec::new(),
            excluded: false,
        }];
        let kept = &raw[1..];
        let positions = [1, 2, 3];
        assert!(order[1] < order[0] && order[0] < order[2]);
        assert_eq!(read_frontier(kept, &positions, &claimed, Some(&order), true), 1);
        assert_eq!(read_frontier(kept, &positions, &claimed, None, true), 0);
        // A regular IR input keeps its own replacement slot.
        assert_eq!(read_frontier(kept, &positions, &claimed, Some(&order), false), 0);
    }
}
