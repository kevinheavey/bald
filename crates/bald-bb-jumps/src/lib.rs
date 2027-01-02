use anyhow::Result;
use bald_elf_abi::Rela;
use bald_elf_types::{
    R_X86_64_32, R_X86_64_32S, R_X86_64_64, R_X86_64_PC32, R_X86_64_PLT32, SHF_EXECINSTR, SHF_WRITE, STT_SECTION,
};
use bald_input_types::{FileRef, InputSectionId, SectionFold};
use bald_layout_placement::{Deletions, SectionDels};
use bald_layout_types::{Layout, X86JumpFlip};
use bald_output_apply_types::RelocationLayout;
use bald_resolve_types::{Definition, Resolution};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

mod rounds;
use rounds::{Block, Place, Tail};

pub struct Plan {
    pub deletions: Deletions,
    pub flips: FxHashMap<InputSectionId, X86JumpFlip>,
}

/// A section, where the jump it loses starts, and the condition it inverts.
type Deleted = (InputSectionId, u32, Option<X86JumpFlip>);

/// The sections that end in a `jmp rel32`, by where the jump starts: what
/// the input files hold, so one list serves every round of a link.
pub struct Candidates(FxHashMap<InputSectionId, u64>);

impl Candidates {
    pub fn of(par: &bald_par::Par, files: &[FileRef<'_>]) -> Self {
        Self(
            (par.iter(files).enumerate())
                .flat_map_iter(|(fi, file)| {
                    file.sections.iter().enumerate().filter_map(move |(si, section)| {
                        if section.sh_flags & (SHF_EXECINSTR | SHF_WRITE) != SHF_EXECINSTR {
                            return None;
                        }
                        let bytes = file.section_bytes(si).ok()?;
                        let start = bytes.len().checked_sub(5)?;
                        (bytes[start] == 0xe9).then(|| (InputSectionId::from_usize_unchecked(fi, si), start as u64))
                    })
                })
                .collect(),
        )
    }
}

pub fn plan<'link>(
    par: &bald_par::Par,
    files: &[FileRef<'link>],
    resolution: &Resolution,
    layout: &Layout<'link>,
    (folds, candidates): (&[SectionFold], &Candidates),
) -> Result<Plan> {
    let view = RelocationLayout::from_layout(layout, files);
    let aliases: FxHashMap<_, _> = folds.iter().map(|fold| (fold.removed(), fold.representative())).collect();
    let canonical = |id| aliases.get(&id).copied().unwrap_or(id);
    // The section that defines what a file's symbol names, and the offset in it.
    let definition = |fi: usize, index: usize| -> Option<(InputSectionId, u64)> {
        let file = &files[fi];
        let (file, symbol) = if index < file.first_global {
            (fi, index)
        } else {
            let global = resolution.file_globals[fi][index - file.first_global];
            let Definition::Section(origin) = resolution.globals[global.index()].def else { return None };
            (origin.file.index(), origin.sym.index())
        };
        let section = files[file].sym_real_section(symbol)?;
        let id = canonical(InputSectionId::from_usize_unchecked(file, section.index()));
        Some((id, files[file].symbols[symbol].st_value))
    };
    // Only a section that ends in a `jmp rel32` can lose it, and only what
    // names an offset in its last five bytes, or a symbol past their start,
    // can keep it: every relocation is read for what lands in those tails,
    // each file on its own.
    let candidates = &candidates.0;
    let tail = |id: InputSectionId, offset: u64| candidates.get(&id).is_some_and(|&start| offset >= start);
    type Found = (Vec<(InputSectionId, u64)>, Vec<(InputSectionId, u64)>);
    let found: Vec<Found> = (par.iter(files).enumerate())
        .map(|(fi, file)| -> Result<Found> {
            let (mut symbols, mut references) = (Vec::new(), Vec::new());
            for (index, symbol) in file.symbols.iter().enumerate() {
                if let Some(section) = file.sym_real_section(index)
                    && symbol.st_value < file.sections[section.index()].sh_size
                {
                    // Only whether one is at or past the jump's start is asked.
                    let id = canonical(InputSectionId::from_usize_unchecked(fi, section.index()));
                    if tail(id, symbol.st_value) {
                        symbols.push((id, symbol.st_value));
                    }
                }
            }
            for si in 0..file.sections.len() {
                for rela in file.relas_for(si)? {
                    let bias = match rela.rtype() {
                        R_X86_64_PC32 | R_X86_64_PLT32 => 4,
                        R_X86_64_64 | R_X86_64_32 | R_X86_64_32S => 0,
                        _ => continue,
                    };
                    let index = rela.sym() as usize;
                    if index >= file.symbols.len() {
                        continue;
                    }
                    if let Some((id, value)) = definition(fi, index) {
                        let offset = value.wrapping_add_signed(rela.r_addend).wrapping_add(bias);
                        if tail(id, offset) {
                            references.push((id, offset));
                        }
                    }
                }
            }
            Ok((symbols, references))
        })
        .collect::<Result<_>>()?;
    let mut last_symbol = FxHashMap::<InputSectionId, u64>::default();
    let mut references = FxHashSet::default();
    for (symbols, found) in found {
        for (id, offset) in symbols {
            last_symbol.entry(id).and_modify(|old| *old = (*old).max(offset)).or_insert(offset);
        }
        references.extend(found);
    }
    let mut sections: Vec<_> = (par.iter(files).enumerate())
        .flat_map_iter(|(fi, file)| {
            let view = &view;
            file.sections.iter().enumerate().filter_map(move |(si, section)| {
                let id = InputSectionId::from_usize_unchecked(fi, si);
                if section.sh_flags & (SHF_EXECINSTR | SHF_WRITE) != SHF_EXECINSTR
                    || layout.sections.icf_folded.contains(&id)
                {
                    return None;
                }
                let placement = &view.placements[fi].at(si);
                let out = placement.out_sec.output_section()?;
                (view.outsecs[out].flags & SHF_WRITE == 0).then_some((out, placement.offset, id))
            })
        })
        .collect();
    par.sort_unstable(&mut sections);
    let direct = |kind| matches!(kind, R_X86_64_PC32 | R_X86_64_PLT32);
    // The jump that ends a section, if nothing names it, and the conditional
    // jump before it whose condition the link could invert instead.
    let jumps = |id: InputSectionId| -> Result<Option<(u64, Rela, Option<Rela>)>> {
        let Some(&start) = candidates.get(&id) else { return Ok(None) };
        let file = &files[id.file().index()];
        let bytes = file.section_bytes(id.section().index())?;
        if bytes.len() > u32::MAX as usize
            || last_symbol.get(&id).is_some_and(|&offset| offset > start)
            || (start + 1..bytes.len() as u64).any(|offset| references.contains(&(id, offset)))
        {
            return Ok(None);
        }
        let relas = file.relas_for(id.section().index())?;
        let at = |offset| relas.iter().find(|r| r.r_offset == offset && direct(r.rtype()));
        let Some(jump) = at(start + 1) else { return Ok(None) };
        // An independently named entry into the removed jump must keep
        // its original taken destination after the condition is inverted.
        let cond = start
            .checked_sub(6)
            .filter(|&cond| {
                let cond = cond as usize;
                bytes[cond] == 0x0f
                    && bytes[cond + 1] & 0xf0 == 0x80
                    && last_symbol.get(&id).is_none_or(|&offset| offset < start)
                    && !references.contains(&(id, start))
            })
            .and_then(|cond| at(cond + 2));
        Ok(Some((start, jump, cond)))
    };
    let target = |id: InputSectionId, rela: Rela| {
        bald_branch_chain::resolved_target(
            files,
            resolution,
            &view,
            id.file().index(),
            rela.sym() as usize,
            rela.r_addend,
        )
        .map(|(value, addend)| value.wrapping_add_signed(addend).wrapping_add(4))
    };
    let writes = layout.script.script_writes.iter().any(|write| !write.pattern.is_empty());
    // Each pair is decided alone: whether the first ends in a jump the
    // link deletes, and the condition it inverts if so.
    let mut decided: Vec<_> = (par.windows(&sections, 2))
        .map(|pair| -> Result<Option<Deleted>> {
            let (out, offset, id) = pair[0];
            let (next_out, next_offset, _) = pair[1];
            if out != next_out {
                return Ok(None);
            }
            let Some((start, jump, cond)) = jumps(id)? else { return Ok(None) };
            if writes && next_offset != offset + start + 5 - view.deletions.total(id) {
                return Ok(None);
            }
            let next_addr = Some(view.outsecs[out].addr + next_offset);
            if target(id, jump) == next_addr {
                return Ok(Some((id, start as u32, None)));
            }
            Ok(cond.filter(|&cond| target(id, cond) == next_addr).map(|cond| {
                let flip =
                    X86JumpFlip { offset: cond.r_offset, target_info: jump.r_info, target_addend: jump.r_addend };
                (id, start as u32, Some(flip))
            }))
        })
        .collect::<Result<_>>()?;
    // A deletion that empties a section can let the one before it fall
    // through too. Play those rounds on offsets alone, so that a run of such
    // sections does not take a layout for each. The next plan checks this one.
    decided.push(None);
    let mut from = 0;
    for group in sections.chunk_by(|a, b| a.0 == b.0) {
        let decided = &mut decided[from..from + group.len()];
        from += group.len();
        if writes || !view.deletions.is_empty() || !decided.iter().flatten().any(|d| d.1 == 0) {
            continue;
        }
        let base = view.outsecs[group[0].0].addr;
        let place = |id: InputSectionId, rela: Rela| -> Option<Place> {
            let address = target(id, rela)?;
            let (section, value) = definition(id.file().index(), rela.sym() as usize)?;
            let placement = &view.placements[section.file().index()].at(section.section().index());
            let to = (placement.out_sec.output_section()?, placement.offset, section);
            let block = group.binary_search(&to).ok()?;
            let addend = rela.r_addend.wrapping_add(4);
            let file = &files[id.file().index()];
            let place = match file.symbols[rela.sym() as usize].sym_type() {
                STT_SECTION => Place { block, offset: value.wrapping_add_signed(addend), addend: 0 },
                _ => Place { block, offset: value, addend },
            };
            // Not so for a call that goes through the PLT.
            (address == place.address(base + placement.offset)).then_some(place)
        };
        let blocks: Vec<Block> = (par.iter(group))
            .map(|&(_, offset, id)| -> Result<_> {
                let section = &files[id.file().index()].sections[id.section().index()];
                let tail = jumps(id)?.map(|(start, jump, cond)| Tail {
                    start,
                    jump: place(id, jump),
                    cond: cond.map(|cond| place(id, cond)),
                });
                Ok(Block { id, offset, size: section.sh_size, align: section.sh_addralign.max(1), tail })
            })
            .collect::<Result<_>>()?;
        let first: Vec<bool> = decided.iter().map(Option::is_some).collect();
        let Some(deleted) = rounds::settle(&blocks, &first) else { continue };
        for ((block, deleted), decided) in blocks.iter().zip(deleted).zip(decided) {
            *decided = (block.tail.as_ref()).filter(|_| deleted).map(|tail| (block.id, tail.start as u32, None));
        }
    }
    let flips = decided.iter().flatten().filter_map(|&(id, _, flip)| Some((id, flip?))).collect();
    let deletions = par.into_iter(decided).flatten().map(|(id, start, _)| {
        (id, SectionDels::try_new(vec![(start, 5)]).expect("jump ends at the checked section length"))
    });
    let mut plan = Plan { deletions: Deletions::from_files(vec![deletions.collect()]), flips };
    // Folded aliases retain their representative's byte geometry even when
    // deleting a whole jump block makes several placements share one address.
    for fold in folds {
        if let Some(dels) = plan.deletions.section(fold.representative()).cloned() {
            plan.deletions.insert(fold.removed(), dels);
        }
    }
    Ok(plan)
}
