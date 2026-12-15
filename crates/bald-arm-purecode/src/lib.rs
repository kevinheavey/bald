use bald_args_elf::CetReport;
use bald_elf_types::{EM_AARCH64, EM_ARM};
use bald_input_types::FileRef;
use bald_layout_merge_types::OutputSection;
use bald_layout_placement::Placement;

pub fn merge(par: &bald_par::Par, files: &[FileRef], placements: &[&mut [Placement]], output: &mut [OutputSection]) {
    if !files.iter().find(|file| file.e_machine != 0).is_some_and(|file| matches!(file.e_machine, EM_ARM | EM_AARCH64))
    {
        return;
    }
    use rayon::prelude::*;
    // With no execute-only input section, no output can carry the flag and
    // every intersection would clear a clear bit. The parser recorded the
    // fact; synthetic objects without it answer from their few headers.
    let purecode = |file: &FileRef| {
        file.symbol_features
            .purecode_sections()
            .unwrap_or_else(|| file.sections.iter().any(|section| section.sh_flags & 0x2000_0000 != 0))
    };
    if !par.iter(files).any(purecode) {
        return;
    }
    // Millions of input sections: intersect per worker, then combine.
    let pure = (par.iter(files).zip(placements))
        .fold(
            || vec![None; output.len()],
            |mut pure: Vec<Option<bool>>, (file, placements)| {
                for (section, placement) in file.sections.iter().zip(placements.iter()) {
                    let Some(out) = placement.out_sec.output_section() else {
                        continue;
                    };
                    let value = section.sh_flags & 0x2000_0000 != 0;
                    let previous = pure[out.index()].get_or_insert(true);
                    *previous &= value;
                }
                pure
            },
        )
        .reduce(
            || vec![None; output.len()],
            |mut left, right| {
                for (left, right) in left.iter_mut().zip(right) {
                    *left = match (*left, right) {
                        (Some(a), Some(b)) => Some(a && b),
                        (a, b) => a.or(b),
                    };
                }
                left
            },
        );
    for (section, pure) in output.iter_mut().zip(pure) {
        if let Some(pure) = pure {
            section.flags = (section.flags & !0x2000_0000) | (u64::from(pure) * 0x2000_0000);
        }
    }
}

/// lld's `-z execute-only-report=`: name each input section of an
/// executable, non-writable output section that lacks the purecode flag, in
/// output order. Merged and linker-made sections are not inputs, and
/// collected, discarded and folded ones are not in an output section.
pub fn report(
    diagnostics: &bald_args_diagnostics::Diagnostics,
    (files, placements, folds): (&[FileRef], &[&mut [Placement]], &[bald_input_types::SectionFold]),
    (output, order): (&[OutputSection], &[bald_layout_merge_types::OutputSectionId]),
    policy: CetReport,
    arch: bald_elf_types::Arch,
) -> anyhow::Result<()> {
    use bald_elf_types::{SHF_EXECINSTR, SHF_MERGE, SHF_WRITE};
    if policy == CetReport::None {
        return Ok(());
    }
    // The link's option check refuses other targets first.
    let flag = if arch.is_aarch64() { "SHF_AARCH64_PURECODE" } else { "SHF_ARM_PURECODE" };
    let mut rank = vec![None; output.len()];
    for (position, section) in order.iter().enumerate() {
        let flags = output[section.index()].flags;
        rank[section.index()] = (flags & (SHF_EXECINSTR | SHF_WRITE) == SHF_EXECINSTR).then_some(position);
    }
    let folded: rustc_hash::FxHashSet<_> = folds.iter().map(|fold| fold.removed()).collect();
    let mut found = Vec::new();
    for (index, (file, placements)) in files.iter().zip(placements).enumerate() {
        for (shndx, (section, placement)) in file.sections.iter().zip(placements.iter()).enumerate() {
            // A mergeable input is a piece of a merged section, even where a
            // script places it whole.
            let piece = section.sh_flags & SHF_MERGE != 0 && section.sh_entsize != 0;
            if let Some(rank) = placement.out_sec.output_section().and_then(|out| rank[out.index()])
                && section.sh_flags & 0x2000_0000 == 0
                && !piece
                && (folded.is_empty()
                    || !folded.contains(&bald_input_types::InputSectionId::from_usize_unchecked(index, shndx)))
            {
                found.push((rank, { placement.offset }, index, shndx));
            }
        }
    }
    found.sort_unstable();
    let messages = found.into_iter().map(|(.., index, shndx)| {
        let (file, name) = (&files[index], &files[index].sections[shndx]);
        let name = String::from_utf8_lossy(file.section_name(name));
        format!("-z execute-only-report: {}:({name}) does not have {flag} flag set", file.name)
    });
    if policy == CetReport::Warning {
        messages.for_each(|message| diagnostics.warn(format_args!("{message}")));
        return Ok(());
    }
    // As lld does, name every section before failing.
    let mut errors = diagnostics.apply_error_limit(messages.collect());
    let Some(last) = errors.pop() else { return Ok(()) };
    errors.iter().for_each(|error| diagnostics.input_error(format_args!("{error}")));
    Err(bald_error::implementation::message(last))
}
