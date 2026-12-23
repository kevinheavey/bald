//! Eliminate redundant lazy-member candidates while preserving input order.

use bald_input_types::RawInput;
use rustc_hash::FxHashMap;
use std::collections::hash_map::Entry;
use std::sync::atomic::Ordering;

/// Only the first LLD SONAME provides symbols. Any non-as-needed occurrence
/// still makes that canonical input required by the output's loader scope.
pub fn duplicate_dsos(units: &mut [RawInput<'_>], lld: bool) -> Vec<usize> {
    let mut seen = FxHashMap::default();
    let mut duplicates = Vec::new();
    let mut forced = Vec::new();
    for (index, unit) in units.iter().enumerate() {
        if let RawInput::Dso(dso) = unit {
            if let Some(&first) = seen.get(dso.soname.as_slice()) {
                duplicates.push(index);
                if lld && !dso.as_needed {
                    forced.push(first);
                }
            } else if lld || !dso.as_needed {
                seen.insert(dso.soname.as_slice(), index);
            }
        }
    }
    drop(seen);
    force_needed(units, forced);
    duplicates
}

fn force_needed(units: &mut [RawInput<'_>], forced: Vec<usize>) {
    for index in forced {
        if let RawInput::Dso(dso) = &mut units[index] {
            dso.as_needed = false;
        }
    }
}

/// Remove input identities while mapping every boundary, even unsorted ones.
pub fn remove_indices(units: &mut Vec<RawInput<'_>>, positions: &mut [u32], removed: &[usize]) {
    if removed.is_empty() {
        return;
    }
    shift_positions(positions, removed);
    let mut survivors = Survivors { removed, index: 0, next: 0 };
    units.retain(|_| survivors.keep());
}

/// Move each boundary back past the removed inputs before it.
#[inline(always)]
fn shift_positions(positions: &mut [u32], removed: &[usize]) {
    for position in positions {
        let boundary = *position as usize;
        *position -= removed.partition_point(|&at| at < boundary) as u32;
    }
}

/// A pass over all inputs in order that finds which ones stay.
struct Survivors<'a> {
    removed: &'a [usize],
    index: usize,
    next: usize,
}

impl Survivors<'_> {
    /// Whether the next input stays.
    #[inline(always)]
    fn keep(&mut self) -> bool {
        let keep = self.next >= self.removed.len() || self.removed[self.next] != self.index;
        self.next += usize::from(!keep);
        self.index += 1;
        keep
    }
}

/// LTO and dependency discovery retain the earlier DSO's symbol identity,
/// promoting its loader demand when the later occurrence is non-as-needed.
pub fn without_preceding_dsos<'a>(
    mut units: Vec<RawInput<'a>>,
    preceding: &mut [RawInput<'_>],
    lld: bool,
) -> Vec<RawInput<'a>> {
    let seen: FxHashMap<_, _> = preceding
        .iter()
        .enumerate()
        .filter_map(|(index, unit)| match unit {
            RawInput::Dso(dso) if lld || !dso.as_needed => Some((dso.soname.as_slice(), index)),
            RawInput::Object(_) | RawInput::Member(_) | RawInput::Lto(_) | RawInput::Dso(_) => None,
        })
        .collect();
    let mut forced = Vec::new();
    if !seen.is_empty() {
        units.retain(|unit| {
            let RawInput::Dso(dso) = unit else {
                return true;
            };
            keep_library(seen.get(dso.soname.as_slice()).copied(), dso.as_needed, lld, &mut forced)
        });
    }
    drop(seen);
    force_needed(preceding, forced);
    units
}

#[inline(always)]
fn keep_library(provider: Option<usize>, as_needed: bool, lld: bool, forced: &mut Vec<usize>) -> bool {
    let Some(first) = provider else {
        return true;
    };
    if lld && !as_needed {
        forced.push(first);
    }
    false
}

#[cfg(test)]
/// Return the removed object-byte volume for the expansion's routing census.
/// Small links avoid building a table; zero denotes an unavailable census.
#[inline]
fn repeated_members(units: &mut Vec<RawInput<'_>>, object_bytes: u64) -> u64 {
    if object_bytes < 256 << 20 {
        return 0;
    }
    dedup_members(units, &mut [])
}
pub fn repeated_members_positioned(units: &mut Vec<RawInput<'_>>, object_bytes: u64, positions: &mut [u32]) -> u64 {
    if object_bytes < 256 << 20 {
        return 0;
    }
    if !positions.is_sorted() {
        let mut order: Vec<_> = positions.iter().copied().enumerate().collect();
        order.sort_unstable_by_key(|&(_, position)| position);
        let mut sorted: Vec<_> = order.iter().map(|&(_, position)| position).collect();
        let removed = dedup_members(units, &mut sorted);
        for ((index, _), position) in order.into_iter().zip(sorted) {
            positions[index] = position;
        }
        return removed;
    }
    dedup_members(units, positions)
}

/// Whether two members may share a byte range. An archive's members follow
/// one another in its mapping, so its run of members spans one interval;
/// only overlapping intervals (a mapping read twice) can repeat a member.
/// Checking a few hundred intervals spared ruff's link a 4,000-entry table
/// built on the main thread (0.1 ms) when nothing repeats.
fn may_repeat(units: &[RawInput<'_>]) -> bool {
    /// The most bytes between members a run spans: a header and padding.
    const RUN_GAP: usize = 4096;
    let mut runs: Vec<(usize, usize)> = Vec::new();
    for unit in units {
        let RawInput::Member(member) = unit else {
            continue;
        };
        let (start, end) = (member.data.as_ptr() as usize, member.data.as_ptr() as usize + member.data.len());
        match runs.last_mut() {
            // Only a member's header separates it from the one before. A
            // zero-length member starts its own run: its range is a point
            // another member can share.
            Some(run) if (run.1..=run.1 + RUN_GAP).contains(&start) && start > run.0 && end > start => run.1 = end,
            _ => runs.push((start, end)),
        }
    }
    runs.sort_unstable();
    runs.windows(2).any(|pair| pair[1].0 < pair[0].1 || pair[1].0 == pair[0].0)
}

#[inline(never)]
fn dedup_members(units: &mut Vec<RawInput<'_>>, positions: &mut [u32]) -> u64 {
    if !may_repeat(units) {
        return 0;
    }
    let capacity = units.len();
    let mut seen = FxHashMap::default();
    let mut removed = 0u64;
    let mut at = 0u32;
    let mut kept = 0u32;
    let mut next = 0;
    units.retain(|unit| {
        while next < positions.len() && positions[next] <= at {
            positions[next] = kept;
            next += 1;
        }
        at += 1;
        kept += 1;
        let RawInput::Member(member) = unit else {
            // Eager/whole-archive objects and LTO claims remain distinct.
            return true;
        };
        if seen.is_empty() {
            seen.reserve(capacity);
        }
        // Shared mappings make repeated reads of the same immutable member
        // use the same byte range. Its first occurrence already supplies all
        // definitions to global archive extraction, including later fixpoint
        // rounds. Retain that first occurrence at its original position.
        // Different display names can carry different archive provenance, so
        // retain aliases conservatively even when their byte ranges match.
        // The kept copy is read again where the repeat was (GNU ld scans
        // the archive again there), which can still upgrade a common.
        let key = (member.data.as_ptr() as usize, member.data.len());
        match seen.entry(key) {
            Entry::Vacant(entry) => {
                entry.insert(*member);
                true
            }
            Entry::Occupied(entry) if entry.get().name == member.name => {
                if member.grouped.load(Ordering::Relaxed) {
                    entry.get().grouped.store(true, Ordering::Relaxed);
                }
                let read_until = member.read_until.load(Ordering::Relaxed);
                entry.get().read_until.fetch_max(read_until, Ordering::Relaxed);
                removed = removed.saturating_add(member.data.len() as u64);
                kept -= 1;
                false
            }
            Entry::Occupied(_) => true,
        }
    });
    positions[next..].fill(kept);
    removed
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_input_types::{LtoUnit, MemberUnit};

    fn member<'a>(data: &'a [u8]) -> MemberUnit<'a> {
        MemberUnit {
            grouped: false.into(),
            has_deplibs: false,
            name: "a(member)",
            archive_name_len: 0,
            rank: 0,
            read_until: Default::default(),
            data,
            symbols: bald_input_types::MemberSymbols::EMPTY,
        }
    }

    #[test]
    fn only_a_range_read_twice_may_repeat() {
        let first = [0u8; 256];
        let second = [0u8; 64];
        // Two archives' consecutive members, each archive's after a gap.
        let units = [member(&first[..60]), member(&first[120..200]), member(&second[..32]), member(&second[40..])];
        let raw: Vec<_> = units.iter().map(RawInput::Member).collect();
        assert!(!may_repeat(&raw));
        // The first archive read again, after the second.
        let again = [member(&first[..60]), member(&first[120..200])];
        let repeated: Vec<_> = units.iter().chain(&again).map(RawInput::Member).collect();
        assert!(may_repeat(&repeated));
        // Zero-length members at the same point.
        let empty = [member(&first[250..250]), member(&first[250..250])];
        assert!(may_repeat(&empty.iter().map(RawInput::Member).collect::<Vec<_>>()));
    }

    #[test]
    fn keeps_first_occurrence_aliases_distinct_ranges_and_lto_claims() {
        let first_bytes = Box::new([1u8, 2, 3]);
        let other_bytes = Box::new([1u8, 2, 3]);
        let first = MemberUnit {
            grouped: false.into(),
            has_deplibs: false,
            name: "a(member)",
            archive_name_len: 0,
            rank: 0,
            read_until: Default::default(),
            data: first_bytes.as_slice(),
            symbols: bald_input_types::MemberSymbols::EMPTY,
        };
        let repeated_name = String::from("a(member)");
        let repeated = MemberUnit {
            grouped: true.into(),
            has_deplibs: false,
            name: &repeated_name,
            archive_name_len: 0,
            rank: 0,
            read_until: 7.into(),
            data: first_bytes.as_slice(),
            symbols: bald_input_types::MemberSymbols::EMPTY,
        };
        let alias = MemberUnit {
            grouped: false.into(),
            has_deplibs: false,
            name: "alias(member)",
            archive_name_len: 0,
            rank: 0,
            read_until: Default::default(),
            data: first_bytes.as_slice(),
            symbols: bald_input_types::MemberSymbols::EMPTY,
        };
        let different = MemberUnit {
            grouped: false.into(),
            has_deplibs: false,
            name: "a(member)",
            archive_name_len: 0,
            rank: 0,
            read_until: Default::default(),
            data: other_bytes.as_slice(),
            symbols: bald_input_types::MemberSymbols::EMPTY,
        };
        let lto = LtoUnit {
            read_until: 0,
            has_object_only: false,
            grouped: false.into(),
            archive_offset: None,
            name: "a(member)",
            archive_name_len: 0,
            rank: 0,
            data: first_bytes.as_slice(),
            syms: None,
            meta: &[],
            lazy: true,
        };
        let mut units = vec![
            RawInput::Member(&first),
            RawInput::Member(&repeated),
            RawInput::Member(&alias),
            RawInput::Member(&different),
            RawInput::Lto(&lto),
            RawInput::Lto(&lto),
            RawInput::Member(&repeated),
        ];
        let mut positions = [0, 1, 2, 3, 4, 5, 6, 7, 7];
        assert_eq!(repeated_members_positioned(&mut units, 256 << 20, &mut positions), 6);
        assert_eq!(positions, [0, 1, 1, 2, 3, 4, 5, 5, 5]);
        assert_eq!(units.len(), 5);
        assert!(matches!(&units[0], RawInput::Member(m) if std::ptr::eq(*m, &first)));
        // The kept copy is read again where its repeat was.
        assert_eq!(first.read_until.load(Ordering::Relaxed), 7);
        assert!(first.grouped.load(Ordering::Relaxed));
        assert!(matches!(&units[1], RawInput::Member(m) if std::ptr::eq(*m, &alias)));
        assert!(matches!(&units[2], RawInput::Member(m) if std::ptr::eq(*m, &different)));
        assert!(matches!(&units[3], RawInput::Lto(m) if std::ptr::eq(*m, &lto)));
        assert!(matches!(&units[4], RawInput::Lto(m) if std::ptr::eq(*m, &lto)));
    }

    #[test]
    fn leaves_small_or_unpriced_links_alone() {
        let data = [1u8, 2];
        let member = MemberUnit {
            grouped: false.into(),
            has_deplibs: false,
            name: "a(member)",
            archive_name_len: 0,
            rank: 0,
            read_until: Default::default(),
            data: &data,
            symbols: bald_input_types::MemberSymbols::EMPTY,
        };
        for bytes in [0, (256 << 20) - 1] {
            let mut units = vec![RawInput::Member(&member), RawInput::Member(&member)];
            assert_eq!(repeated_members(&mut units, bytes), 0);
            assert_eq!(units.len(), 2);
        }
    }
}
