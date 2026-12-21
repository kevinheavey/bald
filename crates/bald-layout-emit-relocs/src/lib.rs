#![forbid(unsafe_code)]

pub mod debug;
pub mod frames;
pub mod ordered;

use anyhow::Result;
use bald_par::Par;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

use bald_elf_types::{Arch, SHF_INFO_LINK, SHT_REL, SHT_RELA};
use bald_folded_sections::FoldedSections;
use bald_input_types::{FileRef, InputSectionId};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_placement::{Deletions, Placement};
use bald_layout_types::OutputRelocationPlan;

/// The relocation sections, and which output sections a kept record names
/// by a local symbol: those keep their headers (and section symbols) even
/// when empty, as GNU ld keeps an empty `.tm_clone_table`.
pub fn plan_sections(
    options: (bool, bool),
    arch: Arch,
    files: &[FileRef],
    placements: &[&mut [Placement]],
    outsecs: &mut Vec<OutputSection>,
    layout: (&Deletions, &FoldedSections, (Option<OutputSectionId>, &bald_layout_script_types::EhFrames)),
    plans: &[bald_layout_script_types::ScriptSecPlan],
) -> Result<(Vec<OutputRelocationPlan>, Vec<bool>)> {
    plan_sections_with_pool(None, options, arch, files, placements, outsecs, layout, plans, |_| false)
}

/// Distribute [`plan_sections`] over the link pool. Where every target in
/// a file keeps its header independently of local references, the caller
/// can omit those marks. The record counts are always complete.
#[expect(clippy::too_many_arguments, reason = "plan_sections with a pool and the caller's header policy")]
pub fn plan_sections_with_pool(
    par: Option<&Par>,
    (enabled, lld): (bool, bool),
    arch: Arch,
    files: &[FileRef],
    placements: &[&mut [Placement]],
    outsecs: &mut Vec<OutputSection>,
    (deletions, folded, eh): (
        &Deletions,
        &FoldedSections,
        (Option<OutputSectionId>, &bald_layout_script_types::EhFrames),
    ),
    plans: &[bald_layout_script_types::ScriptSecPlan],
    kept: impl Fn(&OutputSection) -> bool + Sync,
) -> Result<(Vec<OutputRelocationPlan>, Vec<bool>)> {
    if !enabled {
        return Ok((Vec::new(), Vec::new()));
    }
    // A script can host the rebuilt `.eh_frame` in another output section;
    // its records relocate that host.
    let eh_host = plans
        .iter()
        .find(|plan| {
            plan.items.iter().any(|item| {
                matches!(item, bald_layout_script_types::ScriptItem::Synthetic { name } if *name == b".eh_frame")
            })
        })
        .map(|plan| plan.out_sec)
        .or(eh.0);

    let noload: FxHashSet<_> = plans.iter().filter(|p| p.noload()).map(|p| p.out_sec).collect();
    let local_target = |placement: &Placement| {
        placement
            .out_sec
            .output_section()
            .or_else(|| (!lld && placement.out_sec == bald_layout_placement::EH_FRAME_SEC).then_some(eh_host).flatten())
    };
    let (counts, named) = scan_files(par, files.len(), outsecs.len(), |range| {
        let mut counts = FxHashMap::default();
        let mut named = vec![false; outsecs.len()];
        for fi in range {
            let obj = files[fi];
            let mark = placements[fi].iter().filter_map(local_target).any(|id| !kept(&outsecs[id]));
            for (shndx, placement) in placements[fi].iter().enumerate() {
                let Some((output_section, rebuilt)) = placement.out_sec.relocation_target(eh_host) else {
                    continue;
                };
                // An ICF-folded copy's records would describe the
                // representative's bytes a second time; lld drops them.
                let input = InputSectionId::from_usize_unchecked(fi, shndx);
                if noload.contains(&output_section) || folded.contains(&input) {
                    continue;
                }
                if lld && arch.is_arm() && obj.sections[shndx].sh_type == 0x7000_0001 {
                    continue;
                }
                let relas = obj.relas_for(shndx)?;
                let count = match deletions.section(input) {
                    None if rebuilt => {
                        let mut mapped = frames::offsets(eh.1, input);
                        relas.iter().filter(|r| mapped(r.r_offset).is_some()).count()
                    }
                    None => relas.len(),
                    Some(section) => relas.iter().filter(|rela| section.emits_record(rela.r_offset)).count(),
                };
                if count != 0 {
                    *counts.entry(output_section).or_default() += count;
                }
                if !mark {
                    continue;
                }
                for rela in relas {
                    let symbol = rela.sym() as usize;
                    if symbol != 0
                        && symbol < obj.first_global
                        && let Some(target) = obj
                            .sym_real_section(symbol)
                            .and_then(|section| placements[fi].get(section.index()))
                            .and_then(local_target)
                    {
                        named[target.index()] = true;
                    }
                }
            }
        }

        Ok((counts, named))
    })?;
    let mut targets: Vec<(OutputSectionId, usize)> = counts.into_iter().collect();
    targets.sort_unstable();
    let plans = targets
        .into_iter()
        .map(|(target, count)| {
            // i386 emits REL. Calling the section `.rela.*` while filling it
            // with eight-byte entries would mislead every downstream reader.
            let (prefix, sh_type) =
                if arch.uses_rela() { (b".rela".as_slice(), SHT_RELA) } else { (b".rel".as_slice(), SHT_REL) };
            let entsize = arch.reloc_entry_size();
            let name = [prefix, outsecs[target].name.as_ref()].concat().into_boxed_slice();
            let section = OutputSectionId::from_usize_unchecked(outsecs.len());
            // SHF_INFO_LINK means sh_info names the section these relocate.
            outsecs.push(OutputSection {
                align: arch.word_size(),
                size: count as u64 * entsize,
                entsize,
                ..bald_layout_section_init::empty_section_owned(name, SHF_INFO_LINK, sh_type)
            });
            OutputRelocationPlan { section, target, count }
        })
        .collect();
    Ok((plans, named))
}

type Targets = (FxHashMap<OutputSectionId, usize>, Vec<bool>);

fn scan_files(
    par: Option<&Par>,
    files: usize,
    sections: usize,
    scan: impl Fn(std::ops::Range<usize>) -> Result<Targets> + Sync,
) -> Result<Targets> {
    let Some(par) = par.filter(|_| files >= 8 && rayon::current_num_threads() > 1) else {
        return scan(0..files);
    };
    // Oversubscribe for uneven object sizes, limiting the combined dense
    // flag arrays to 1 MiB even with many script-defined sections.
    let parts = (4 * rayon::current_num_threads()).min((1 << 20) / sections.max(1));
    if parts < 2 {
        return scan(0..files);
    }
    let step = files.div_ceil(parts);
    // Collect by input index before propagating errors. Lazy CREL decoding
    // must report the same first malformed section as a serial scan.
    let chunks: Vec<_> =
        par.into_iter(0..files.div_ceil(step)).map(|i| scan(i * step..((i + 1) * step).min(files))).collect();
    let mut chunks = chunks.into_iter();
    let (mut counts, mut named) = chunks.next().unwrap()?;
    for chunk in chunks {
        let (other, flags) = chunk?;
        for (section, count) in other {
            *counts.entry(section).or_default() += count;
        }
        for (flag, value) in named.iter_mut().zip(flags) {
            *flag |= value;
        }
    }
    Ok((counts, named))
}

#[cfg(test)]
mod tests {
    use super::scan_files;
    use bald_par::Par;

    #[test]
    fn scan_reports_the_first_failing_file() {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
        #[expect(clippy::disallowed_methods, reason = "root of the test pool")]
        Par::install(&pool, |par| {
            for workers in [None, Some(par)] {
                let error = scan_files(workers, 200, 10, |range| {
                    for i in range {
                        if matches!(i, 27 | 99 | 103 | 139) {
                            anyhow::bail!("bad file {i}");
                        }
                    }
                    Ok((Default::default(), vec![false; 10]))
                })
                .unwrap_err();
                assert_eq!(error.to_string(), "bad file 27");
            }
        });
    }
}
