//! Which globals the kept relocations name: the symbols a stripped or
//! GC-filtered symbol table must still carry.
use anyhow::{Result, bail};
use rayon::prelude::*;

use bald_elf_types::SHF_ALLOC;
use bald_input_storage::par_collect_ok;
use bald_input_types::{FileRef, GlobalId, InputSectionId, SymbolId};
use bald_layout_placement::{DROPPED, EH_FRAME_SEC, Placement};
use bald_resolve_types::{Definition, Resolution};

/// Only these records consult relocation liveness during GC-only filtering.
/// Imports already in .dynsym are listed independently of this bitmap.
pub fn gc_relocation_candidates(
    par: &bald_par::Par,
    resolution: &Resolution,
    dynsym: Option<&bald_layout_types::DynsymMap>,
) -> Vec<bool> {
    // Every global: 5 ms serially on Chrome.
    (par.iter(&resolution.globals).enumerate().with_min_len(4096))
        .map(|(index, global)| match global.def {
            Definition::WeakUndef | Definition::DeferredUndef => true,
            Definition::Dynamic { source, .. } => {
                source.dso().is_none()
                    || dynsym.is_some_and(|map| map.get(GlobalId::from_usize_unchecked(index)).is_none())
            }
            Definition::Section(_)
            | Definition::Common { .. }
            | Definition::LinkerDefined
            | Definition::Absolute { .. }
            | Definition::DiscardedCommon { .. } => false,
        })
        .collect()
}

/// Which globals a relocation names, by resolution index.
///
/// Symbol stripping under `--emit-relocs` must retain referenced globals.
/// Losing COMDAT-only declarations also need this to distinguish live uses
/// from undefined names left behind by discarded groups.
pub fn relocation_globals(
    par: &bald_par::Par,
    files: &[FileRef],
    placements: &[&mut [Placement]],
    resolution: &Resolution,
    eh: &bald_layout_script_types::EhFrames,
    candidates: Option<Vec<bool>>,
) -> Result<Vec<bool>> {
    let filter = candidates.as_deref();
    let per_file: Vec<Vec<GlobalId>> = {
        par_collect_ok(
            par,
            par.iter(files).enumerate().map(|(fi, obj)| -> Result<_> {
                let mut named = Vec::new();
                if filter.is_some_and(|wanted| !resolution.file_globals[fi].iter().any(|g| wanted[g.index()])) {
                    return Ok(named);
                }
                for (shndx, p) in placements[fi].iter().enumerate() {
                    if p.out_sec == DROPPED {
                        continue;
                    }
                    // lld and GNU ld keep an unresolved name only for a reference
                    // from loaded code or data: a debug section's (or another
                    // unallocated section's) relocation alone drops it. Under
                    // --emit-relocs and the like (no filter) those relocations are
                    // kept in the output, and with them their symbols.
                    if filter.is_some() && obj.sections.get(shndx).is_none_or(|s| s.sh_flags & SHF_ALLOC == 0) {
                        continue;
                    }
                    for rela in obj.relas_for(shndx)? {
                        let si = SymbolId::from_u32(rela.sym()).index();
                        if si >= obj.first_global {
                            let Some(&global) = resolution.file_globals[fi].get(si - obj.first_global) else {
                                if p.out_sec == EH_FRAME_SEC
                                    && eh
                                        .relocation_offset(
                                            InputSectionId::from_usize_unchecked(fi, shndx),
                                            rela.r_offset,
                                        )
                                        .is_none()
                                {
                                    continue;
                                }
                                bail!("{}: relocation references bad symbol index {si}", obj.name);
                            };
                            if filter.is_some_and(|wanted| !wanted[global.index()]) {
                                continue;
                            }
                            if p.out_sec == EH_FRAME_SEC
                                && eh
                                    .relocation_offset(InputSectionId::from_usize_unchecked(fi, shndx), rela.r_offset)
                                    .is_none()
                            {
                                continue;
                            }
                            named.push(global);
                        }
                    }
                }
                Ok(named)
            }),
        )
    }?;
    let mut needed = match candidates {
        Some(mut wanted) => {
            wanted.fill(false);
            wanted
        }
        None => vec![false; resolution.globals.len()],
    };
    for file in &per_file {
        for &gidx in file {
            needed[gidx.index()] = true;
        }
    }
    Ok(needed)
}
