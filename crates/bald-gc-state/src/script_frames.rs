/// Trace personality/LSDA dependencies first, as GNU does even for a swept
/// table. KEEP, retained sections and ordinary symbol roots already mark Live.
/// Ordinary/default and INSERT scripts do not enter this path.
#[cold]
fn sweep_frames(live: &Live, files: &[FileRef<'_>], discarded: &mut [Option<Vec<bool>>]) {
    for (fi, object) in files.iter().enumerate() {
        for (si, header) in object.sections.iter().enumerate() {
            let name = object.section_name(header);
            if (name == b".eh_frame" || name.starts_with(b".eh_frame."))
                && !live.get(InputSectionId::from_usize_unchecked(fi, si))
            {
                discarded[fi].get_or_insert_with(|| vec![false; object.sections.len()])[si] = true;
            }
        }
    }
}

/// A replacement script discards unrooted frames before the debug ownership
/// test. Inserted and default scripts retain the normal frame policy.
#[derive(Clone, Copy)]
pub enum FramePolicy {
    Retain,
    PruneUnrooted,
}

pub fn sweep_gnu(
    par: &bald_par::Par,
    pre: &GcPre,
    live: &Live,
    files: &[FileRef<'_>],
    resolution: &bald_resolve_types::Resolution<'_>,
    discarded: &mut [Option<Vec<bool>>],
    policy: FramePolicy,
) {
    if matches!(policy, FramePolicy::PruneUnrooted) {
        sweep_frames(live, files, discarded);
    }
    sweep_metadata(par, pre, live, files, resolution, discarded);
}

#[inline(always)]
fn mark_debug_candidates(
    object: &FileRef<'_>,
    file: usize,
    pre: &GcPre,
    live: &Live,
    discarded: &mut [Option<Vec<bool>>],
    debug_candidates: &mut Vec<InputSectionId>,
) {
    // GNU keeps ungrouped special sections only for objects with live code/data.
    let has_live_alloc = object.sections.iter().enumerate().any(|(section, header)| {
        header.sh_flags & bald_elf_types::SHF_ALLOC != 0
            && header.sh_type != bald_elf_types::SHT_NOTE
            && (live.get(InputSectionId::from_usize_unchecked(file, section))
                || pre.collectable[file].get(section / 64).is_none_or(|word| word & (1u64 << (section % 64)) == 0))
            && !discarded[file].as_ref().is_some_and(|mask| mask[section])
    });
    if !has_live_alloc {
        for (section, header) in object.sections.iter().enumerate() {
            if header.sh_flags & (bald_elf_types::SHF_ALLOC | bald_elf_types::SHF_GROUP) == 0
                && header.sh_type != bald_elf_types::SHT_NOTE
                && object.sec_class[section].named()
                && !live.get(InputSectionId::from_usize_unchecked(file, section))
            {
                if bald_layout_bin_names::gnu_debugging_section(object.section_name(header)) {
                    if !discarded[file].as_ref().is_some_and(|mask| mask[section]) {
                        debug_candidates.push(InputSectionId::from_usize_unchecked(file, section));
                    }
                } else {
                    discarded[file].get_or_insert_with(|| vec![false; object.sections.len()])[section] = true;
                }
            }
        }
    }
}
