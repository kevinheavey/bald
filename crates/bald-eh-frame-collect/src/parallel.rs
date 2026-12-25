//! What [`collect_serial`](crate::collect_serial) returns, found by many workers.
//!
//! The first section to have a CIE keeps it, so the sections can only count their output records once the
//! first ones are known. The counts then say where the records of each section go.
use crate::{Rec, cie_fragment};
use anyhow::Result;
use bald_error::implementation::{missing, missing_message};
use bald_input_types::InputSectionId;
use bald_layout_script_types::{EhFrameFragmentId, EhFrames, Frag, FragKind};
use bald_parallel_write::runs;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

/// A CIE: the number of its section, and its own number there.
type Place = (usize, usize);

/// The records of one section.
struct Counts {
    fdes: usize,
    fde_bytes: u64,
    /// For each CIE, the number of FDEs before it, and its length.
    cies: Vec<(usize, u32)>,
}

fn count(records: &[Rec], keys: usize) -> Result<Counts> {
    let (mut fdes, mut fde_bytes, mut cies) = (0, 0, Vec::with_capacity(keys));
    for record in records {
        if record.is_cie() {
            cies.push((fdes, record.len));
        } else if (record.payload.0 as usize) < cies.len() {
            fdes += 1;
            fde_bytes += u64::from(record.len);
        } else {
            // Only a CIE before an FDE can own it.
            return Err(missing_message(format!("FDE at {}: CIE not found", record.in_off)));
        }
    }
    if cies.len() != keys {
        return Err(missing("CIE record has no deduplication key"));
    }
    Ok(Counts { fdes, fde_bytes, cies })
}

/// The distinct keys of `part`, each with its first CIE. The sections of `part` are numbered from `start`.
fn firsts<K: Eq + std::hash::Hash>(part: &[(Vec<Rec>, Vec<K>)], start: usize) -> Vec<(&K, Place)> {
    let mut seen: FxHashSet<&K> = FxHashSet::default();
    let mut found = Vec::new();
    for (offset, (_, keys)) in part.iter().enumerate() {
        for (ordinal, key) in keys.iter().enumerate() {
            if seen.insert(key) {
                found.push((key, (start + offset, ordinal)));
            }
        }
    }
    found
}

/// The CIEs of one section.
struct Owned {
    /// The first CIE equal to each.
    owners: Vec<Place>,
    /// The numbers of those that are the first.
    kept: Vec<usize>,
    /// The length of these together.
    bytes: u64,
}

fn own<K: Eq + std::hash::Hash>(
    first: &FxHashMap<&K, Place>,
    section: usize,
    keys: &[K],
    cies: &[(usize, u32)],
) -> Result<Owned> {
    let mut owned = Owned { owners: Vec::with_capacity(keys.len()), kept: Vec::new(), bytes: 0 };
    for (ordinal, key) in keys.iter().enumerate() {
        let owner = *first.get(key).ok_or_else(|| missing("CIE record has no deduplication key"))?;
        owned.owners.push(owner);
        if owner == (section, ordinal) {
            owned.kept.push(ordinal);
            owned.bytes += u64::from(cies[ordinal].1);
        }
    }
    Ok(owned)
}

/// The number of the first output record of each section and its offset, then those of the end.
fn starts(counts: &[Counts], owned: &[Owned]) -> Vec<(usize, u64)> {
    let mut starts = Vec::with_capacity(counts.len() + 1);
    let (mut records, mut size) = (0, 0);
    starts.push((records, size));
    for (counts, owned) in counts.iter().zip(owned) {
        records += counts.fdes + owned.kept.len();
        size += counts.fde_bytes + owned.bytes;
        starts.push((records, size));
    }
    starts
}

/// The output record for a CIE that is the first of its kind.
fn fragment(
    counts: &[Counts],
    owned: &[Owned],
    starts: &[(usize, u64)],
    (section, ordinal): Place,
) -> Result<EhFrameFragmentId> {
    let earlier = owned[section].kept.partition_point(|&kept| kept < ordinal);
    EhFrameFragmentId::try_from_usize(starts[section].0 + counts[section].cies[ordinal].0 + earlier)
        .ok_or_else(|| missing("too many rebuilt .eh_frame records"))
}

/// The output record for each CIE of `section`, and whether it is of this section.
fn link(
    section: usize,
    owners: &[Place],
    counts: &[Counts],
    owned: &[Owned],
    starts: &[(usize, u64)],
) -> Result<Vec<(EhFrameFragmentId, bool)>> {
    let mut cies = Vec::with_capacity(owners.len());
    for (cie, &owner) in owners.iter().enumerate() {
        cies.push((fragment(counts, owned, starts, owner)?, owner == (section, cie)));
    }
    Ok(cies)
}

/// The output records of one section, in order.
struct Run<'a> {
    section: InputSectionId,
    records: &'a [Rec],
    next: usize,
    /// The output record for each CIE, and whether it is of this section.
    cies: Vec<(EhFrameFragmentId, bool)>,
    met: usize,
    out_off: u64,
    left: usize,
}

impl Iterator for Run<'_> {
    type Item = Frag;
    #[inline(always)]
    fn next(&mut self) -> Option<Frag> {
        while self.next < self.records.len() {
            let record = &self.records[self.next];
            self.next += 1;
            let kind = if record.is_cie() {
                let (_, kept) = self.cies[self.met];
                self.met += 1;
                if !kept {
                    continue;
                }
                cie_fragment(record)
            } else {
                FragKind::Fde { cie: self.cies[record.payload.0 as usize].0, pc_enc: record.pc_enc }
            };
            let out_off = self.out_off;
            self.out_off += u64::from(record.len);
            self.left -= 1;
            return Some(Frag { section: self.section, in_off: record.in_off, len: record.len, out_off, kind });
        }
        None
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.left, Some(self.left))
    }
}
impl ExactSizeIterator for Run<'_> {}

/// Sections that share one search for their first CIEs.
const PART: usize = 1024;

/// What `collect_serial` returns for these sections.
pub fn collect_parallel<K: Eq + std::hash::Hash + Sync>(
    par: &bald_par::Par,
    sections: &[InputSectionId],
    parsed: &[(Vec<Rec>, Vec<K>)],
) -> Result<EhFrames> {
    let counts: Vec<Counts> =
        par.iter(parsed).map(|(records, keys)| count(records, keys.len())).collect::<Result<_>>()?;
    let mut parts: Vec<Vec<(&K, Place)>> =
        par.chunks(parsed, PART).enumerate().map(|(part, sections)| firsts(sections, part * PART)).collect();
    let mut first: FxHashMap<&K, Place> = FxHashMap::default();
    // The first sections come last, and replace what later ones had.
    while let Some(part) = parts.pop() {
        for (key, place) in part {
            first.insert(key, place);
        }
    }
    let owned: Vec<Owned> = par
        .iter(parsed)
        .enumerate()
        .map(|(section, (_, keys))| own(&first, section, keys, &counts[section].cies))
        .collect::<Result<_>>()?;
    let starts = starts(&counts, &owned);
    let cies: Vec<Vec<(EhFrameFragmentId, bool)>> = par
        .into_iter(0..parsed.len())
        .map(|section| link(section, &owned[section].owners, &counts, &owned, &starts))
        .collect::<Result<_>>()?;
    let runs = par.into_iter(cies).enumerate().map(|(section, cies)| {
        let (first, out_off) = starts[section];
        let left = starts[section + 1].0 - first;
        Run { section: sections[section], records: &parsed[section].0, next: 0, cies, met: 0, out_off, left }
    });
    let frags = runs::collect(runs, |section| starts[section].0);
    let mut size = starts[parsed.len()].1;
    if !frags.is_empty() {
        size += 4; // null terminator record
    }
    let fde_count = counts.iter().map(|counts| counts.fdes).sum();
    Ok(EhFrames { frags: std::sync::Arc::new(frags), size, fde_count, ..EhFrames::default() })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{CieIndex, RecKind, collect_serial, retain_live_cies};
    fn cie(in_off: u32, len: u32, key: u32) -> Rec {
        Rec { in_off, len, payload: CieIndex(key), pc_enc: 0, kind: RecKind::Cie }
    }
    fn fde(in_off: u32, len: u32, cie_index: u32, pc_enc: u8) -> Rec {
        Rec { in_off, len, payload: CieIndex(cie_index), pc_enc, kind: RecKind::Fde }
    }
    fn parsed() -> Vec<(Vec<Rec>, Vec<&'static str>)> {
        vec![
            (vec![cie(0, 20, 0), fde(20, 24, 0, 0x1b), fde(44, 32, 0, 0x1b)], vec!["cie-a"]),
            // A duplicate CIE, then a new one owning the last FDE.
            (vec![cie(0, 20, 0), fde(20, 24, 0, 0x1b), cie(44, 28, 1), fde(72, 16, 1, 0x03)], vec!["cie-a", "cie-b"]),
        ]
    }
    #[test]
    fn many_sections_deduplicate_across_chunks() {
        const KEYS: [&str; 5] = ["cie-a", "cie-b", "cie-c", "cie-d", "cie-e"];
        let build = || -> Vec<(Vec<Rec>, Vec<&'static str>)> {
            (0..2000usize)
                .map(|section| {
                    let (mut recs, mut keys, mut at) = (Vec::new(), Vec::new(), 0u32);
                    for cie_index in 0..1 + section % 3 {
                        recs.push(cie(at, 20, keys.len() as u32));
                        // Later sections introduce later keys.
                        keys.push(KEYS[(section / 400 + cie_index) % KEYS.len()]);
                        at += 20;
                        for _ in 0..section % 4 {
                            recs.push(fde(at, 24, cie_index as u32, 0x1b));
                            at += 24;
                        }
                    }
                    (recs, keys)
                })
                .collect()
        };
        let sections: Vec<_> = (0..2000).map(|file| InputSectionId::from_usize_unchecked(file, 1)).collect();
        let serial = collect_serial(&sections, build()).unwrap();
        let parallel = bald_test_support_par::par(|par| collect_parallel(par, &sections, &build())).unwrap();
        let flat = |eh: &EhFrames| -> Vec<(usize, u32, u64, Option<usize>)> {
            eh.frags
                .iter()
                .map(|frag| {
                    let cie = match frag.kind {
                        FragKind::Cie { .. } => None,
                        FragKind::Fde { cie, .. } => Some(cie.index()),
                    };
                    (frag.section.file().index(), frag.in_off, frag.out_off, cie)
                })
                .collect()
        };
        assert_eq!(flat(&serial), flat(&parallel));
        assert_eq!((serial.size, serial.fde_count), (parallel.size, parallel.fde_count));
    }
    #[test]
    fn removed_cies_keep_dense_live_ownership_in_both_collectors() {
        let build = || {
            let mut records = vec![cie(0, 20, 0), cie(40, 20, 1), fde(60, 24, 1, 0x1b)];
            let mut keys = vec!["dead", "live"];
            retain_live_cies(&mut records, &mut keys);
            vec![(records, keys)]
        };
        let sections = [InputSectionId::from_usize_unchecked(0, 1)];
        let parallel = bald_test_support_par::par(|par| collect_parallel(par, &sections, &build())).unwrap();
        for output in [collect_serial(&sections, build()).unwrap(), parallel] {
            assert_eq!(output.frags.len(), 2);
            assert_eq!(output.frags[0].in_off, 40);
            assert_eq!(output.frags[1].in_off, 60);
            assert!(matches!(output.frags[1].kind, FragKind::Fde { cie, .. } if cie.index() == 0));
            assert_eq!(output.fde_count, 1);
        }
    }
    #[test]
    fn serial_and_parallel_fragment_lists_agree() {
        let sections = [InputSectionId::from_usize_unchecked(0, 3), InputSectionId::from_usize_unchecked(1, 5)];
        let serial = collect_serial(&sections, parsed()).unwrap();
        let parallel = bald_test_support_par::par(|par| collect_parallel(par, &sections, &parsed())).unwrap();
        // File, input offset, length, output offset and owning CIE/encoding.
        type Flat = (usize, u32, u32, u64, Option<(usize, u8)>);
        let flat = |eh: &EhFrames| -> Vec<Flat> {
            eh.frags
                .iter()
                .map(|frag| {
                    let fde = match frag.kind {
                        FragKind::Cie { .. } => None,
                        FragKind::Fde { cie, pc_enc } => Some((cie.index(), pc_enc)),
                    };
                    (frag.section.file().index(), frag.in_off, frag.len, frag.out_off, fde)
                })
                .collect()
        };
        assert_eq!(flat(&serial), flat(&parallel));
        assert_eq!((serial.size, serial.fde_count), (parallel.size, parallel.fde_count));
        // Six fragments: the second section's first CIE deduplicates away.
        assert_eq!(serial.frags.len(), 6);
        assert_eq!(serial.fde_count, 4);
    }
}
