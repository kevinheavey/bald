//! Input section names that pending encapsulation symbols may select.

use bald_elf_types::{SHF_ALLOC, SHF_EXCLUDE};
use bald_input_types::{FileRef, ObjectFile};
use bald_parallel_write::prefetch_read;
use bald_resolve_types::start_stop_target;
use bald_script_claim::Claim;
use bald_section_class::names::{NameSlices, identifier_prefix};
use rayon::prelude::*;
use rustc_hash::FxHashSet;
use std::sync::atomic::{AtomicU64, Ordering};

fn lengths(names: &[&[u8]]) -> u64 {
    names.iter().fold(0, |bits, name| bits | 1u64 << name.len().min(63))
}

/// Only requested names are needed. Stop the parallel search when all have
/// witnesses; an absent name still scans every input. The wide fallback
/// retains the full collector without imposing a bound on accepted inputs.
pub fn present<'link>(
    par: &bald_par::Par,
    files: &[FileRef<'link>],
    requested: &[&'link [u8]],
    relocatable: bool,
) -> FxHashSet<&'link [u8]> {
    present_in(par, files, requested, None, relocatable)
}

/// Encapsulation bounds follow output names after user-script placement.
pub fn present_in<'link>(
    par: &bald_par::Par,
    files: &[FileRef<'link>],
    requested: &[&'link [u8]],
    script: Option<&bald_script_sections::Sections>,
    relocatable: bool,
) -> FxHashSet<&'link [u8]> {
    let mut names = requested.to_vec();
    names.retain(|name| name.first().is_some_and(identifier_prefix));
    names.sort_unstable();
    names.dedup();
    if names.is_empty() {
        return FxHashSet::default();
    }
    let lengths = lengths(&names);
    present_par(par, files, names, (lengths, script, relocatable))
}

fn present_par<'link>(
    par: &bald_par::Par,
    files: &[FileRef<'link>],
    names: Vec<&'link [u8]>,
    (lengths, script, relocatable): (u64, Option<&bald_script_sections::Sections>, bool),
) -> FxHashSet<&'link [u8]> {
    if names.len() > 64 {
        let mut found = allocated(par, files, lengths, script, relocatable);
        found.retain(|name| names.binary_search(name).is_ok());
        return found;
    }
    let all = if names.len() == 64 { u64::MAX } else { (1u64 << names.len()) - 1 };
    // Bits only accumulate witnesses. Stale relaxed loads may repeat work;
    // cancellation requires every bit, and the parallel join precedes reads.
    let found = AtomicU64::new(0);
    let _: Result<(), ()> = par.iter(files).try_for_each(|object| {
        let remaining = all & !found.load(Ordering::Relaxed);
        if remaining == 0 {
            return Err(());
        }
        let (mut possible, mut lengths, mut pending) = (0, 0, remaining);
        while pending != 0 {
            let index = pending.trailing_zeros() as usize;
            let bit = 1u64 << index;
            pending &= !bit;
            if object.section_features.may_have_identifier(names[index]) {
                possible |= bit;
                lengths |= 1u64 << names[index].len().min(63);
            }
        }
        if possible == 0 {
            return Ok(());
        }
        let seen = scan(candidates(object, lengths, script, relocatable), &names, possible);
        if seen != 0 && found.fetch_or(seen, Ordering::Relaxed) | seen == all { Err(()) } else { Ok(()) }
    });
    let bits = found.into_inner();
    names.into_iter().enumerate().filter_map(|(i, name)| (bits & (1u64 << i) != 0).then_some(name)).collect()
}

fn scan<'a>(candidates: impl Iterator<Item = &'a [u8]>, names: &[&[u8]], mut remaining: u64) -> u64 {
    let mut seen = 0;
    for candidate in candidates {
        let mut pending = remaining;
        while pending != 0 {
            let index = pending.trailing_zeros() as usize;
            let bit = 1u64 << index;
            pending &= !bit;
            if candidate == names[index] {
                seen |= bit;
                remaining &= !bit;
                break;
            }
        }
        if remaining == 0 {
            break;
        }
    }
    seen
}

/// Non-allocated sections count too: GNU ld and lld define bounds for them
/// at their zero address. Keep every section type, including lazy names.
fn allocated<'link>(
    par: &bald_par::Par,
    files: &[FileRef<'link>],
    lengths: u64,
    script: Option<&bald_script_sections::Sections>,
    relocatable: bool,
) -> FxHashSet<&'link [u8]> {
    let per_file: Vec<Vec<&'link [u8]>> = par
        .iter(files)
        .map(|object| {
            let mut names = Vec::new();
            let mut recent = NameSlices::default();
            for name in candidates(object, lengths, script, relocatable) {
                recent.push(name, &mut names);
            }
            names
        })
        .collect();
    per_file.into_iter().flatten().collect()
}

fn candidates<'a, 'link: 'a>(
    object: &'a ObjectFile<'link>,
    lengths: u64,
    script: Option<&'a bald_script_sections::Sections>,
    relocatable: bool,
) -> impl Iterator<Item = &'link [u8]> + 'a {
    let candidate = move |index: usize| {
        let header = object.sections.get(index)?;
        let length_matches = object
            .sec_name_lens
            .get(index)
            .is_none_or(|length| length.get().is_none_or(|length| lengths & (1u64 << length.min(63)) != 0));
        length_matches.then_some(header)
    };
    // Sparse matching lengths need explicit header prefetching. Each result
    // waits in the ring until the corresponding section's name is read.
    const AHEAD: usize = 8;
    let mut ring = [false; AHEAD];
    for (index, slot) in ring.iter_mut().enumerate() {
        *slot = candidate(index).inspect(|header| prefetch_read(*header)).is_some();
    }
    (0..object.sections.len()).filter_map(move |index| {
        let ahead = candidate(index + AHEAD);
        if let Some(header) = ahead {
            prefetch_read(header);
        }
        if !std::mem::replace(&mut ring[index % AHEAD], ahead.is_some()) {
            return None;
        }
        let header = &object.sections[index];
        // An excluded section has no output, so nothing defines its bounds.
        // `-r` keeps it.
        if !relocatable && header.sh_flags & SHF_EXCLUDE != 0
            || !object.shstrtab.get(header.sh_name as usize).is_some_and(identifier_prefix)
        {
            return None;
        }
        let name = object.section_name(header);
        match script.and_then(|script| script.place(object.origin.source(object.name), name, header.sh_flags)) {
            Some(bald_script_sections::Place::Discard) => None,
            Some(bald_script_sections::Place::Into { name: output, .. }) if output != name => None,
            None | Some(bald_script_sections::Place::Into { .. }) => Some(name),
        }
    })
}

/// The section markers among `names`, in order, that name an input section:
/// defined (and exported) when a DSO refers to them even if no object does,
/// as GNU ld and lld do.
pub fn dso_markers<'link>(par: &bald_par::Par, files: &[FileRef<'link>], names: &[&'link [u8]]) -> Vec<&'link [u8]> {
    let mut markers: Vec<(&[u8], &[u8])> =
        names.iter().filter_map(|&name| Some((name, start_stop_target(name)?))).collect();
    if !markers.is_empty() {
        let requested: Vec<_> = markers.iter().map(|(_, section)| *section).collect();
        let names = present(par, files, &requested, false);
        markers.retain(|(_, section)| names.contains(section));
    }
    markers.into_iter().map(|(name, _)| name).collect()
}

/// Some input of this name stays in an output section of its own name.
pub fn output_present(files: &[FileRef<'_>], script: Option<&bald_script_sections::Sections>, name: &[u8]) -> bool {
    files.iter().any(|file| {
        file.sections.iter().any(|section| {
            file.section_name(section) == name
                && script.and_then(|sc| sc.place(file.origin.source(file.name), name, section.sh_flags)).is_none_or(
                    |place| matches!(place, bald_script_sections::Place::Into { name: output, .. } if output == name),
                )
        })
    })
}

/// In LLD an explicit C-identifier description is a marker target even empty.
pub fn script_present(script: Option<&bald_script_sections::Sections>, name: &[u8]) -> bool {
    script.is_some_and(|script| script.output_index(name).is_some())
}

/// A marker's input spelling no longer names an output after script placement.
/// Only requested marker names take this cold walk.
pub fn renamed(files: &[FileRef<'_>], script: Option<&bald_script_sections::Sections>, name: &[u8]) -> bool {
    let Some(script) = script else { return false };
    let mut found = false;
    for file in files {
        for section in file
            .sections
            .iter()
            .filter(|section| section.sh_flags & SHF_ALLOC != 0 && file.section_name(section) == name)
        {
            found = true;
            if script.place(file.origin.source(file.name), name, section.sh_flags).is_none_or(
                |place| matches!(place, bald_script_sections::Place::Into { name: output, .. } if output == name),
            ) {
                return false;
            }
        }
    }
    found
}

/// Encapsulation markers take the more restrictive of their requested and
/// reference visibility, with default visibility imposing no restriction.
pub fn marker_visibility(reference: u8, marker: u8) -> u8 {
    match (reference, marker) {
        (0, marker) => marker,
        (reference, 0) => reference,
        (reference, marker) => reference.min(marker),
    }
}

/// The distinct output names of every allocated input section, which is
/// what mold's `--start-stop` spells markers for. Only that option pays.
pub fn alloc_output_names<'link>(par: &bald_par::Par, files: &[FileRef<'link>]) -> Vec<&'link [u8]> {
    let per_file: Vec<FxHashSet<&'link [u8]>> = {
        par.iter(files)
            .map(|object| {
                object
                    .sections
                    .iter()
                    .filter(|section| section.sh_flags & SHF_ALLOC != 0)
                    .map(|section| bald_layout_bin_names::output_name_from(object.name, object.section_name(section)))
                    .collect()
            })
            .collect()
    };
    let names: FxHashSet<&'link [u8]> = per_file.into_iter().flatten().collect();
    let mut names: Vec<&'link [u8]> = names.into_iter().collect();
    names.sort_unstable();
    names
}

#[cfg(test)]
mod tests {
    use super::scan;
    use std::cell::Cell;

    #[test]
    fn witnesses_stop_the_scan_and_only_remaining_names_are_reported() {
        let names: Vec<_> = (0..64).map(|i| vec![i]).collect();
        let names: Vec<_> = names.iter().map(Vec::as_slice).collect();
        let inspected = Cell::new(0);
        let candidates = names
            .iter()
            .copied()
            .chain(std::iter::repeat_n(names[0], 1000))
            .inspect(|_| inspected.set(inspected.get() + 1));
        assert_eq!(scan(candidates, &names, u64::MAX), u64::MAX);
        assert_eq!(inspected.get(), 64);
        assert_eq!(scan(names.iter().copied(), &names, 1u64 << 63), 1u64 << 63);
        assert_eq!(scan(names.iter().copied().take(63), &names, 1u64 << 63), 0);
    }

    #[test]
    fn bounded_witnesses_match_full_set_membership_for_varied_masks() {
        let storage: Vec<_> = (0..80u8).map(|i| vec![i]).collect();
        let names: Vec<_> = storage[..64].iter().map(Vec::as_slice).collect();
        let mut state = 0x2f4a_b531u64;
        for _ in 0..1000 {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
            let remaining = state;
            let candidates: Vec<_> = (0..200)
                .map(|_| {
                    state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
                    storage[(state >> 32) as usize % storage.len()].as_slice()
                })
                .collect();
            let expected = names.iter().enumerate().fold(0, |bits, (index, name)| {
                bits | if remaining & (1u64 << index) != 0 && candidates.contains(name) { 1u64 << index } else { 0 }
            });
            assert_eq!(scan(candidates.iter().copied(), &names, remaining), expected);
        }
    }
}
