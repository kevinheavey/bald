pub mod bases;
mod padding;
use bald_address_domains::Lma;
use bald_layout_script_phdr_expr as phdr_expr;
use bald_script_symbol_types::snapshots::{LoadAnchor, LoadRegion, RegionPair};

use anyhow::Result;
use bald_elf_abi::Phdr;
use bald_elf_types::{PF_R, PF_W, PT_LOAD, PT_PHDR, PT_TLS, SHF_ALLOC, SHF_TLS};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_placement::{Segment, ehdr_size, elf_class};
use bald_layout_script_empty::EmptySections;
use bald_layout_script_output::{FinalLayout, congruent};
use bald_layout_script_phdr_members::{
    base_after_tbss, load_members_with_anchors, phdr_members, phdr_members_with_anchors, trips_loaders,
};
use bald_layout_script_state::{ObjSym, ScriptSymbols, evaluate_memory_regions};
use bald_script_sections::{Command, Sections};
use rustc_hash::FxHashMap;
use std::cell::RefCell;

pub struct DeclaredPhdrInputs<'a> {
    pub anchors: &'a [i64],
    pub sections: &'a Sections,
    pub output_sections: &'a [OutputSection],
    pub order: &'a [OutputSectionId],
    pub load_segments: &'a [Segment],
    pub symbols: ScriptSymbols<'a>,
    pub object_symbols: &'a FxHashMap<Vec<u8>, ObjSym>,
    pub headers_size: u64,
    pub page_size: u64,
    pub arch: bald_elf_types::Arch,
    pub lld: bool,
    pub relro: Option<(u64, u64)>,
}

/// Cold per-pass LLD declared LOAD bindings. Ordinary/GNU/partial walks allocate nothing.
pub struct LldLoadLmas {
    groups: Vec<Option<usize>>,
    /// Sections with their own `AT`/`AT>`, which keep that load address.
    explicit: Vec<bool>,
    /// Where a LOAD's sections load, and the regions if by an `AT>`.
    anchors: Vec<Option<(LoadAnchor, Option<RegionPair>)>>,
}
impl LldLoadLmas {
    pub fn for_pass(
        inputs: &bald_layout_script_state::PassInputs<'_>,
        outputs: &[OutputSection],
    ) -> Result<Option<Box<Self>>> {
        Self::new(inputs.layout.sections, outputs, inputs.layout.order, inputs.relocatable)
    }

    pub fn new(
        sc: &Sections,
        outputs: &[OutputSection],
        order: &[OutputSectionId],
        partial: bool,
    ) -> Result<Option<Box<Self>>> {
        if !sc.lld || partial {
            return Ok(None);
        }
        let has_load = sc.phdrs().iter().any(|decl| decl.p_type == PT_LOAD);
        if !has_load {
            return Ok(None);
        }
        // PHDR AT changes only segment paddr. Section LMAs stay identical to
        // VMAs unless an active output or an assignment anchor introduces AT.
        let active = order.iter().any(|section| {
            matches!(outputs[section.index()].script_index().and_then(|index| sc.commands().get(index)),
                Some(Command::Output(output)) if output.at.is_some() || output.lma_region.is_some())
        });
        let anchor = sc.commands().iter().any(|command| {
            matches!(command, Command::Output(output) if
                (output.at.is_some() || output.lma_region.is_some())
                && output.body.iter().any(|command| command.assign().is_some_and(|assign| !assign.is_dot())))
        });
        if !active && !anchor {
            return Ok(None);
        }
        let mut groups = load_members_with_anchors(sc, outputs, order, &[])?.owners;
        for &section in order {
            let output = &outputs[section];
            if output.size == 0
                && let Some(command) = output.script_index()
            {
                groups[section.index()] = load_binding(sc, command);
            }
        }
        let explicit = outputs
            .iter()
            .map(|output| {
                matches!(output.script_index().and_then(|index| sc.commands().get(index)),
                    Some(Command::Output(description)) if description.at.is_some() || description.lma_region.is_some())
            })
            .collect();
        Ok(Some(Box::new(Self { groups, explicit, anchors: vec![None; sc.phdrs().len()] })))
    }
    /// Where `section` loads. `region`, if given, is also filled from there.
    pub fn place(&mut self, section: OutputSectionId, proposed: &mut LoadAnchor, region: Option<LoadRegion>) -> Lma {
        let Some(group) = self.groups.get(section.index()).copied().flatten() else {
            return proposed.lma;
        };
        let anchor = &mut self.anchors[group];
        // `AT>` leaves the address to the linker. A segment loads all its
        // sections at one offset from their addresses: a section that goes
        // between the same regions as those before it takes that offset,
        // unless the load region is already filled past there.
        if let (Some((at, pair)), Some(region)) = (*anchor, region)
            && pair == Some(region.pair)
            && at.inherit(proposed.vma).get() >= region.filled
        {
            proposed.lma = at.inherit(proposed.vma);
            return proposed.lma;
        }
        // A section's own load address holds even inside one segment, as in
        // GNU ld; LLD gave every section of a LOAD its first section's
        // LMA-VMA offset (LLD #222593). Later members continue from it.
        if self.explicit.get(section.index()).copied().unwrap_or(false) {
            *anchor = Some((*proposed, region.map(|region| region.pair)));
            return proposed.lma;
        }
        anchor.get_or_insert((*proposed, None)).0.inherit(proposed.vma)
    }
}
fn load_binding(sc: &Sections, command: usize) -> Option<usize> {
    let output = sc.commands()[..=command].iter().rev().find_map(|command| {
        if let Command::Output(output) = command { (!output.phdrs.is_empty()).then_some(output) } else { None }
    })?;
    output
        .phdrs
        .iter()
        .rev()
        .find_map(|name| sc.phdrs().iter().position(|decl| decl.name == *name && decl.p_type == PT_LOAD))
}

/// A LOAD declaration and its (file-order position, section index) members.
pub type LoadGroup = (usize, Vec<(usize, usize)>);

/// File-layout groups, retaining declaration identity even for duplicate names.
/// GNU allocates a file range for every selected LOAD; the last range holds
/// shared section bytes. For LLD, only the last named LOAD places a section;
/// every named LOAD still retains its full header membership.
pub fn load_groups(
    sc: &Sections,
    outsecs: &[OutputSection],
    order: &[OutputSectionId],
    anchors: &[i64],
) -> Result<Vec<LoadGroup>> {
    load_groups_at(sc, outsecs, order, anchors, &[])
}

/// File-placement order after GNU PHDRS physical addresses have been evaluated.
pub fn load_groups_at(
    sc: &Sections,
    outsecs: &[OutputSection],
    order: &[OutputSectionId],
    anchors: &[i64],
    physical: &[Option<bases::Physical>],
) -> Result<Vec<LoadGroup>> {
    let (members, owners) = if sc.lld {
        let membership = load_members_with_anchors(sc, outsecs, order, anchors)?;
        (membership.members, membership.owners)
    } else {
        (phdr_members_with_anchors(sc, outsecs, order, anchors)?, Vec::new())
    };
    let mut position = vec![usize::MAX; outsecs.len()];
    for (at, section) in order.iter().enumerate() {
        position[section.index()] = at;
    }
    let mut groups = Vec::new();
    for (index, (declaration, members)) in sc.phdrs().iter().zip(members).enumerate() {
        if declaration.p_type != PT_LOAD || members.is_empty() {
            continue;
        }
        let mut group: Vec<_> = members
            .into_iter()
            .filter(|&section| !sc.lld || owners[section] == Some(index))
            .map(|section| (position[section], section))
            .collect();
        if group.is_empty() {
            continue;
        }
        if sc.lld {
            group.sort_by_key(|&(at, _)| at);
        } else {
            group.sort_by_key(|&(at, section)| (outsecs[section].lma, at));
        }
        groups.push((index, group));
    }
    groups.sort_by_key(|(index, group)| {
        (
            !sc.phdrs()[*index].filehdr,
            if sc.lld {
                group[0].0 as u64
            } else {
                physical.get(*index).copied().flatten().map_or(outsecs[group[0].1].lma.get(), |at| at.address)
            },
        )
    });
    Ok(groups)
}

/// Header expressions count declarations before unused LOADs are removed.
pub fn phdr_count(
    sc: &Sections,
    outsecs: &[OutputSection],
    order: &[OutputSectionId],
    arch: bald_elf_types::Arch,
) -> u64 {
    sc.phdrs().len() as u64 + implicit_phdrs(sc, outsecs, order, arch).len() as u64
}

fn implicit_phdrs(
    sc: &Sections,
    outputs: &[OutputSection],
    order: &[OutputSectionId],
    arch: bald_elf_types::Arch,
) -> Vec<Phdr> {
    order
        .iter()
        .filter_map(|&id| {
            let section = &outputs[id];
            let kind = match section.sh_type {
                bald_elf_arm::SHT_ARM_EXIDX if arch.is_arm() && section.size > 0 => bald_elf_arm::PT_ARM_EXIDX,
                bald_elf_types::SHT_RISCV_ATTRIBUTES if arch.is_riscv() => 0x7000_0003, // PT_RISCV_ATTRIBUTES
                _ => return None,
            };
            if sc.phdrs().iter().any(|decl| decl.p_type == kind) {
                return None;
            }
            Some(Phdr {
                p_type: kind,
                p_flags: bald_elf_types::PF_R,
                p_offset: section.offset.get(),
                p_vaddr: section.addr,
                p_paddr: section.lma.get(),
                p_filesz: section.size,
                p_memsz: section.size,
                p_align: section.align.max(1),
            })
        })
        .collect()
}

/// Build the program header table a `PHDRS` command declared: each segment
/// spans the sections assigned to it (`:name`, or the previous section's
/// assignment), and `FILEHDR`/`PHDRS` pull it down over the ELF header and
/// the table itself, which is how a PT_LOAD comes to start at file offset 0.
pub fn declared_phdrs(inputs: &DeclaredPhdrInputs<'_>) -> Result<(Vec<Phdr>, Vec<String>)> {
    let warnings = RefCell::new(Vec::new());
    let script = Some(phdr_expr::ScriptContext { source: inputs.sections, warnings: Some(&warnings) });
    let &DeclaredPhdrInputs {
        anchors,
        sections: sc,
        output_sections: outsecs,
        order,
        load_segments,
        symbols: syms,
        object_symbols: objsyms,
        headers_size,
        page_size: page,
        arch,
        lld,
        relro,
    } = inputs;
    let decls = sc.phdrs();
    let members = phdr_members_with_anchors(sc, outsecs, order, anchors)?;
    let physical = bases::load_addresses(sc, outsecs, syms, objsyms, headers_size, page, arch)?;
    let groups = load_groups_at(sc, outsecs, order, anchors, &physical)?;
    let first = load_segments
        .len()
        .checked_sub(groups.len())
        .ok_or_else(|| bald_error::implementation::missing("PHDRS LOAD groups exceed placed segments"))?;
    let mut loads = vec![None; decls.len()];
    for ((index, _), segment) in groups.iter().zip(&load_segments[first..]) {
        if !lld {
            loads[*index] = Some(segment);
        }
    }
    let regions = evaluate_memory_regions(sc, page, objsyms)?;
    let layout = FinalLayout::new(sc, outsecs, syms, objsyms, headers_size, page, regions);
    let empty = EmptySections::default();
    let mut out: Vec<Phdr> = Vec::with_capacity(decls.len());
    let mut headers_only = Vec::new();
    for (di, d) in decls.iter().enumerate() {
        let secs = &members[di];
        if !lld {
            bald_layout_script_phdr_members::gnu_segment_checks(di, (d.p_type, d.filehdr || d.phdrs), secs, outsecs)?;
        }
        let (mut vaddr, mut paddr): (Option<u64>, Option<u64>) = (None, None);
        let mut offset: Option<u64> = None;
        let mut file_end = 0u64;
        let mut mem_end = 0u64;
        // LOAD memory extents follow physical placement, including LMA holes.
        let mut lma_end = 0u128;
        // LLD starts every segment readable; GNU derives empty flags from zero.
        let mut flags = if lld { PF_R } else { 0 };
        let mut align = 0u64;
        // An empty member (an input's empty `.data` placed after `.text`)
        // puts nothing in the segment, so it gives no permission, unless
        // nothing else does.
        let sized = secs.iter().any(|&si| outsecs[si].size != 0);
        let mut loaded = false;
        for &si in secs {
            let o = &outsecs[si];
            vaddr = Some(vaddr.map_or(o.addr, |current| current.min(o.addr)));
            // An empty `.bss` behind an AT that did not hold has the address after that AT.
            if !(lld && loaded && o.size == 0) {
                paddr = Some(paddr.map_or(o.lma.get(), |current| current.min(o.lma.get())));
            }
            loaded |= o.size != 0;
            // `.tbss` takes no room outside PT_TLS: its range overlaps the
            // sections after it (BFD's ELF_TBSS_SPECIAL).
            let tbss = o.flags & SHF_TLS != 0 && o.is_nobits();
            if (lld || o.flags & SHF_ALLOC != 0) && (!tbss || d.p_type == PT_TLS) {
                mem_end = mem_end.max(o.addr + o.size);
                // An empty section's own AT loads nothing there.
                if !lld || o.size != 0 {
                    lma_end = lma_end.max(u128::from(o.lma.get()) + u128::from(o.size));
                }
            }
            if !o.is_nobits() {
                offset = Some(offset.map_or(o.offset.get(), |current| current.min(o.offset.get())));
                file_end = file_end.max((o.offset + o.size).get());
            }
            if o.size != 0 || !sized {
                flags |= o.perm().bits();
            }
            align = align.max(o.align);
        }
        let mut spanned = secs.as_slice();
        let moved = d.p_type == PT_LOAD && paddr != vaddr;
        if lld && sized && (moved || d.flags.is_none() && flags & PF_W == 0) {
            let end;
            (spanned, end) = bald_layout_script_phdr_members::without_empty_tail(outsecs, secs, moved);
            mem_end = end.unwrap_or(mem_end);
        }
        if lld && let (Some(&first), Some(&last)) = (spanned.first(), spanned.last()) {
            // LLD spans the first to the last member, with the bytes of interleaved sections, which can
            // leave a last NOBITS one an offset ahead of the data (LLD then refuses the link).
            offset = Some(outsecs[first].offset.get());
            let (last, filled) = (&outsecs[last], spanned.iter().map(|&si| &outsecs[si]).filter(|o| !o.is_nobits()));
            file_end = filled.map(|o| (o.offset + o.size).get()).fold(last.offset.get(), u64::max);
            mem_end = mem_end.max(last.addr + last.size);
        }
        if lld
            && d.p_type == bald_elf_types::PT_GNU_RELRO
            && !secs.is_empty()
            && let Some((start, end)) = relro
            && vaddr.is_some_and(|address| start <= address && address < end)
        {
            mem_end = mem_end.max(end);
        }
        if let Some(segment) = loads[di] {
            offset = (secs.iter().map(|&si| &outsecs[si]))
                .filter(|section| !section.is_nobits())
                .map(|section| segment.offset + (section.lma - Lma::new(segment.paddr)))
                .min();
            // NOBITS alone holds nothing in the file, whatever its group's
            // placed extent: a nonzero p_filesz would map file bytes over
            // its zeros.
            file_end = offset.map_or(0, |_| segment.offset + segment.filesz);
            let (_, group) = groups
                .iter()
                .find(|(index, _)| *index == di)
                .ok_or_else(|| bald_error::implementation::missing("PHDRS LOAD has no physical placement group"))?;
            lma_end = (group.iter().map(|&(_, index)| &outsecs[index]))
                .filter(|section| section.flags & SHF_TLS == 0 || !section.is_nobits())
                .fold(0, |end, section| u128::from(section.lma.get()).max(end) + u128::from(section.size));
        }
        let mut vaddr = vaddr.unwrap_or(0);
        let led = (lld && d.p_type == PT_LOAD).then(|| base_after_tbss(outsecs, secs.iter().copied(), vaddr));
        let mut paddr = led.flatten().or(paddr).unwrap_or(0);
        // A LOAD whose lowest section is NOBITS (`.stack (NOLOAD)` ahead of
        // `.data`) starts in the file where that section would sit, the file
        // holding its zeros, as ld lays a segment out (offset = p_offset +
        // lma - p_paddr): p_offset then matches p_vaddr, not the first
        // loaded section's address.
        if !lld
            && d.p_type == PT_LOAD
            && let Some(start) = (secs.iter().map(|&si| &outsecs[si]))
                .filter(|o| !o.is_nobits())
                .map(|o| {
                    (loads[di])
                        .map_or(o.offset.get(), |segment| segment.offset + (o.lma - Lma::new(segment.paddr)))
                        .saturating_sub(o.lma - Lma::new(paddr))
                })
                .min()
        {
            offset = Some(start);
        }
        // A LOAD with nothing in the file (NOBITS alone) still names an
        // offset congruent to its address, the lowest, as GNU ld does: 0
        // breaks p_offset = p_vaddr (mod p_align) and the loader refuses it.
        let mut offset = match offset {
            Some(offset) => offset,
            // With the headers, past them, which then go on the pages
            // below its sections rather than over them, as in ld.
            None if d.p_type == PT_LOAD && !secs.is_empty() && (d.filehdr || d.phdrs) => {
                let headers_end = if d.phdrs { headers_size } else { ehdr_size(arch) };
                congruent(headers_end, vaddr, page.max(align).max(1))
            }
            None if d.p_type == PT_LOAD && !secs.is_empty() => vaddr % page.max(align).max(1),
            None if !lld && d.p_type == PT_LOAD && !d.filehdr && !d.phdrs => {
                if d.at.is_some() {
                    load_segments.iter().map(|segment| segment.offset + segment.filesz).max().unwrap_or(headers_size)
                } else {
                    // ld.bfd's offset: the end of an earlier FILEHDR LOAD,
                    // the ELF header's after a PHDRS-only one, else the end
                    // of the headers.
                    (decls.iter().zip(&out))
                        .rfind(|(decl, header)| header.p_type == PT_LOAD && (decl.filehdr || decl.phdrs))
                        .map_or(headers_size, |(decl, header)| {
                            if decl.filehdr { header.p_offset + header.p_filesz } else { ehdr_size(arch) }
                        })
                }
            }
            None => 0,
        };
        // FILEHDR/PHDRS extend the segment back over the headers, which sit
        // at the very start of the file.
        if secs.is_empty() && (d.filehdr || d.phdrs) {
            // Only the headers: placed below, once the LOAD that holds them
            // is known.
            headers_only.push(out.len());
        } else if d.filehdr || d.phdrs {
            let head_len = if d.phdrs { headers_size } else { ehdr_size(arch) };
            let Some((back, distance)) = bases::header_rewind(offset, vaddr, paddr, arch, d.filehdr, d.p_type, lld)
            else {
                return Err(bald_error::implementation::literal(if lld {
                    "could not allocate headers"
                } else {
                    "not enough room for program headers in LOAD segment"
                }));
            };
            if lld && paddr < distance {
                lma_end += 1u128 << 64;
            }
            vaddr = vaddr.saturating_sub(distance);
            paddr = if lld { paddr.wrapping_sub(distance) } else { paddr.saturating_sub(distance) };
            offset = back;
            file_end = file_end.max(head_len);
            mem_end = mem_end.max(vaddr + head_len - back);
            lma_end = lma_end.max(u128::from(paddr) + u128::from(head_len - back));
        }
        let load_base = paddr;
        let uniform = bald_layout_script_phdr_members::one_load_distance(outsecs, secs);
        layout.with_env(vaddr, None, &empty, false, |env| -> Result<()> {
            if let Some(e) = &d.at {
                paddr = phdr_expr::evaluate::<false>(e, env, elf_class(arch), script)
                    .map_err(|m| bald_error::implementation::message(format!("PHDRS AT: {m}")))?;
            }
            if let Some(e) = &d.flags {
                flags = phdr_expr::evaluate::<true>(e, env, elf_class(arch), script)
                    .map_err(|m| bald_error::implementation::message(format!("PHDRS FLAGS: {m}")))?
                    as u32;
            } else if (secs.is_empty() && d.p_type == PT_PHDR) || d.filehdr || d.phdrs {
                // ld's default for the segment that describes the table, and
                // for one mapping the headers (BFD adds PF_R for FILEHDR and
                // PHDRS): the startup code reads them through AT_PHDR.
                flags |= PF_R;
            }
            Ok(())
        })?;
        out.push(Phdr {
            p_type: d.p_type,
            p_flags: flags,
            p_offset: offset,
            p_vaddr: vaddr,
            p_paddr: paddr,
            p_filesz: file_end.saturating_sub(offset),
            // Where the members keep different load-address offsets (OVERLAY
            // members, their own AT), the LOAD spans their load addresses as
            // in GNU ld, not the gap between their addresses (LLD #222593).
            p_memsz: if d.p_type == PT_LOAD && (!lld || !uniform) {
                u64::try_from(lma_end.saturating_sub(u128::from(load_base))).map_err(|error| {
                    bald_error::implementation::integer_context(
                        error,
                        "PHDRS load segment size exceeds the address space",
                    )
                })?
            } else {
                mem_end.saturating_sub(vaddr)
            },
            p_align: match d.p_type {
                PT_LOAD => align,
                // lld aligns a segment to its widest member, the headers
                // included: the table to the word, the ELF header to 1.
                _ if lld && d.phdrs => align.max(arch.word_size()),
                _ if lld && d.filehdr => align.max(1),
                _ if align == 0 => {
                    if lld {
                        0
                    } else {
                        arch.word_size()
                    }
                }
                _ => align,
            },
        });
    }
    // A LOAD's `AT` moves the load address of every section in it (BFD's
    // "lma adjusted"), so another segment over those sections — PT_TLS,
    // PT_NOTE — takes its p_paddr from the moved LOAD, as in GNU ld: BFD
    // tools derive the sections' load addresses from both.
    for (index, d) in decls.iter().enumerate() {
        if lld || d.p_type == PT_LOAD || d.at.is_some() || members[index].is_empty() {
            continue;
        }
        let vaddr = out[index].p_vaddr;
        let moved = (decls.iter().zip(&out))
            .find(|(load, p)| {
                load.p_type == PT_LOAD && load.at.is_some() && p.p_vaddr <= vaddr && vaddr < p.p_vaddr + p.p_memsz
            })
            .map(|(_, load)| load.p_paddr + (vaddr - load.p_vaddr));
        if let Some(paddr) = moved {
            out[index].p_paddr = paddr;
        }
    }
    // A segment of nothing but headers — `headers PT_PHDR PHDRS;` — is
    // where the LOAD that maps them puts them, and holds the table (and
    // the ELF header with FILEHDR) and nothing more.
    headers_only.sort_by_key(|&index| decls[index].p_type != PT_LOAD);
    for index in headers_only {
        let d = &decls[index];
        let start = if d.filehdr { 0 } else { ehdr_size(arch) };
        // BFD's section-less FILEHDR LOAD maps the complete header area,
        // including the program table even without the PHDRS keyword.
        let end = if d.phdrs || !lld && d.filehdr && d.p_type == PT_LOAD { headers_size } else { ehdr_size(arch) };
        let load = out.iter().enumerate().find_map(|(other, header)| {
            (other != index
                && header.p_type == PT_LOAD
                && header.p_offset <= start
                && end <= header.p_offset + header.p_filesz)
                .then_some(header)
        });
        let fallback = if lld && matches!(d.p_type, PT_LOAD | PT_PHDR) {
            out.iter()
                .enumerate()
                .filter(|(other, header)| !members[*other].is_empty() && header.p_type == PT_LOAD)
                .min_by_key(|(_, header)| header.p_vaddr)
                .map_or((0, 0), |(_, header)| {
                    (
                        header.p_vaddr.saturating_sub(header.p_offset) + start,
                        header.p_vaddr.saturating_sub(header.p_offset) + start,
                    )
                })
        } else {
            (0, 0)
        };
        let (vaddr, paddr) = load
            .map_or(fallback, |load| (load.p_vaddr + (start - load.p_offset), load.p_paddr + (start - load.p_offset)));
        let phdr = &mut out[index];
        if d.at.is_none() {
            phdr.p_paddr = paddr;
        }
        phdr.p_vaddr = vaddr;
        phdr.p_offset = start;
        phdr.p_filesz = end - start;
        phdr.p_memsz = end - start;
    }
    if lld && let Some((_, end)) = relro {
        // DATA_SEGMENT_RELRO_END's padding belongs to the explicit header,
        // even though the padding is not an output section member.
        for header in
            out.iter_mut().filter(|header| header.p_type == bald_elf_types::PT_GNU_RELRO && header.p_memsz != 0)
        {
            header.p_filesz = header.p_filesz.max(end.saturating_sub(header.p_vaddr));
            header.p_memsz = header.p_memsz.max(end.saturating_sub(header.p_vaddr));
        }
    }
    // lld allocates requested headers below the lowest section, or fails.
    if lld
        && decls.iter().any(|d| d.filehdr || d.phdrs)
        && outsecs.iter().filter(|o| o.flags & SHF_ALLOC != 0 && o.size != 0).any(|o| o.addr < headers_size)
    {
        return Err(bald_error::implementation::literal("could not allocate headers"));
    }
    if !lld {
        // A LOAD must map the headers' bytes at the PT_PHDR's address.
        for phdr in out.iter().filter(|header| header.p_type == PT_PHDR) {
            if !out.iter().any(|load| {
                load.p_type == PT_LOAD
                    && load.p_vaddr <= phdr.p_vaddr
                    && u128::from(phdr.p_vaddr) + u128::from(phdr.p_memsz)
                        <= u128::from(load.p_vaddr) + u128::from(load.p_memsz)
                    && phdr.p_offset.checked_sub(load.p_offset) == Some(phdr.p_vaddr - load.p_vaddr)
                    && phdr.p_offset + phdr.p_filesz <= load.p_offset + load.p_filesz
            }) {
                return Err(bald_error::implementation::literal("PHDR segment not covered by LOAD segment"));
            }
        }
        for (index, declaration) in decls.iter().enumerate() {
            if declaration.p_type != bald_elf_types::PT_GNU_RELRO {
                continue;
            }
            let first = relro.and_then(|(start, end)| {
                outsecs
                    .iter()
                    .filter(|section| {
                        section.size != 0
                            && section.flags & SHF_ALLOC != 0
                            && section.addr >= start
                            && section.addr < end
                    })
                    .min_by_key(|section| section.addr)
                    .map(|section| (section, end))
            });
            if let Some((section, end)) = first {
                let header = &mut out[index];
                header.p_offset = section.offset.get();
                header.p_vaddr = section.addr;
                header.p_paddr = section.lma.get();
                header.p_filesz = outsecs
                    .iter()
                    .filter(|other| !other.is_nobits() && other.addr >= section.addr && other.addr < end)
                    .map(|other| (other.addr + other.size).min(end))
                    .max()
                    .unwrap_or(section.addr)
                    .saturating_sub(section.addr);
                header.p_memsz = end - section.addr;
                header.p_align = 1;
                if declaration.flags.is_none() {
                    header.p_flags = PF_R;
                }
            } else {
                warnings.borrow_mut().push("unable to allocate any sections to PT_GNU_RELRO segment".to_owned());
                out[index] = Phdr {
                    p_type: 0,
                    p_flags: 0,
                    p_offset: 0,
                    p_vaddr: 0,
                    p_paddr: 0,
                    p_filesz: 0,
                    p_memsz: 0,
                    p_align: 0,
                };
            }
        }
    }
    warn_unallocatable(&members, outsecs, &out, &warnings);
    if lld {
        bald_layout_script_phdr_members::move_empty_loads_off_shared_pages(&mut out, page.max(1));
    }
    // Every declared segment is emitted, even a LOAD whose sections are all
    // empty, as GNU ld does: LLD dropped it (LLD #94668).
    out.extend(implicit_phdrs(sc, outsecs, order, arch));
    Ok((out, warnings.into_inner()))
}

/// A LOAD maps its file bytes linearly from p_vaddr. A member whose address
/// it does not cover, or whose bytes it maps at another address (its AT()
/// keeps a different load-address offset from its neighbours', GNU ld PR
/// 11219), is not where it says at run time: report it as GNU ld does. A
/// segment of packed overlays (members sharing an address) is checked by
/// file position only, as BFD does.
#[cold]
fn warn_unallocatable(
    members: &[Vec<usize>],
    outsecs: &[OutputSection],
    out: &[Phdr],
    warnings: &RefCell<Vec<String>>,
) {
    for (index, (members, header)) in members.iter().zip(out).enumerate() {
        if header.p_type != PT_LOAD {
            continue;
        }
        let held: Vec<&OutputSection> = (members.iter().map(|&si| &outsecs[si]))
            .filter(|o| o.size != 0 && o.flags & SHF_ALLOC != 0 && !(o.flags & SHF_TLS != 0 && o.is_nobits()))
            .collect();
        let overlays = held.windows(2).any(|pair| pair[0].addr == pair[1].addr);
        for o in held {
            let covered = header.p_vaddr <= o.addr
                && u128::from(o.addr) + u128::from(o.size) <= u128::from(header.p_vaddr) + u128::from(header.p_memsz);
            let mapped =
                o.is_nobits() || o.offset.get().wrapping_sub(header.p_offset) == o.addr.wrapping_sub(header.p_vaddr);
            if !(overlays || covered && mapped) || overlays && !o.is_nobits() && o.offset.get() < header.p_offset {
                warnings.borrow_mut().push(format!(
                    "section `{}' can't be allocated in segment {index}",
                    String::from_utf8_lossy(&o.name)
                ));
            }
        }
    }
}

/// Apply BFD's physical-address padding after all LOAD memberships are settled.
pub fn apply_at_padding(
    sc: &Sections,
    sections: &mut [OutputSection],
    order: &[OutputSectionId],
    anchors: &[i64],
    headers: &mut [Phdr],
    file_end: &mut u64,
    page: u64,
) -> Result<()> {
    padding::apply(sc, sections, order, anchors, headers, file_end, page)
}

/// A partial link emits no program headers, but still checks PHDR FLAGS in
/// the frontend's phase. AT remains a final-image expression and is unused.
pub fn validate_relocatable_flags(
    sc: &Sections,
    outsecs: &[OutputSection],
    symbols: ScriptSymbols<'_>,
    objsyms: &FxHashMap<Vec<u8>, ObjSym>,
    page: u64,
    arch: bald_elf_types::Arch,
) -> Result<Vec<String>> {
    if !sc.phdrs().iter().any(|d| d.flags.is_some()) {
        return Ok(Vec::new());
    }
    let warnings = RefCell::new(Vec::new());
    let script = Some(phdr_expr::ScriptContext { source: sc, warnings: Some(&warnings) });
    let headers_size = ehdr_size(arch);
    bases::with_env::<_, true>(sc, outsecs, symbols, objsyms, headers_size, page, |env| {
        for declaration in sc.phdrs() {
            if let Some(expression) = &declaration.flags {
                phdr_expr::evaluate_partial_flags(expression, env, elf_class(arch), script)
                    .map_err(|m| bald_error::implementation::message(format!("PHDRS FLAGS: {m}")))?;
            }
        }
        Ok(())
    })?;
    Ok(warnings.into_inner())
}

/// ld.lld's removeEmptyPTLoad drops a declared LOAD that nothing is assigned to, though the header
/// room stays reserved: kept, it maps at address zero past the other LOADs and the loader rejects
/// the image, as it does for one that trips loaders. Returns how many it dropped.
pub fn drop_memberless_loads(
    sc: Option<&Sections>,
    outputs: &[OutputSection],
    order: &[OutputSectionId],
    headers: Option<&mut Vec<Phdr>>,
) -> Result<u64> {
    let (Some(sc), Some(headers)) = (sc.filter(|sc| sc.lld), headers) else {
        return Ok(0);
    };
    let members = phdr_members(sc, outputs, order)?;
    let before = headers.len();
    // A statement naming the segment keeps it even when its section is
    // dropped as empty (LLD #94668).
    let outputs = sc.commands().iter().filter_map(bald_script_sections::Command::output);
    // Only an image that maps its headers is for such a loader.
    let loaded = sc.phdrs().iter().any(|decl| decl.p_type == PT_LOAD && (decl.filehdr || decl.phdrs));
    let trips = trips_loaders(headers).into_iter().map(|trips| loaded && trips);
    let mut kept = members.iter().zip(sc.phdrs()).zip(trips).map(|((members, decl), trips)| {
        decl.p_type != PT_LOAD
            || decl.filehdr
            || decl.phdrs
            || !trips && (!members.is_empty() || outputs.clone().any(|output| output.phdrs.contains(&decl.name)))
    });
    headers.retain(|_| kept.next().unwrap_or(true));
    Ok((before - headers.len()) as u64)
}

/// Nonallocated file offsets settle after the loaded layout and its PHDRs.
pub fn refresh_nonallocated(
    arch: bald_elf_types::Arch,
    sc: Option<&Sections>,
    outputs: &[OutputSection],
    order: &[OutputSectionId],
    headers: Option<&mut Vec<Phdr>>,
) -> Result<()> {
    let (Some(sc), Some(headers)) = (sc, headers) else {
        return Ok(());
    };
    let members = phdr_members(sc, outputs, order)?;
    for (header, sections) in headers.iter_mut().zip(members) {
        if header.p_type == PT_LOAD || !sections.iter().any(|&i| outputs[i].flags & SHF_ALLOC == 0) {
            continue;
        }
        if sc.lld {
            if let (Some(&first), Some(&last)) = (sections.first(), sections.last()) {
                let (first, last) = (&outputs[first], &outputs[last]);
                header.p_offset = first.offset.get();
                let end = last.offset.get() + if last.is_nobits() { 0 } else { last.size };
                header.p_filesz = end.saturating_sub(header.p_offset);
            }
            continue;
        }
        let mut offsets = sections.iter().map(|&i| &outputs[i]).filter(|s| !s.is_nobits());
        let Some(first) = offsets.next() else {
            continue;
        };
        let (mut start, mut end) = (first.offset.get(), (first.offset + first.size).get());
        for section in offsets {
            start = start.min(section.offset.get());
            end = end.max((section.offset + section.size).get());
        }
        header.p_offset = start;
        header.p_filesz = end.saturating_sub(start);
    }
    // Implicit architecture headers follow the explicit declarations and can
    // describe nonallocated metadata whose file offset has only now settled.
    for (header, refreshed) in headers.iter_mut().rev().zip(implicit_phdrs(sc, outputs, order, arch).into_iter().rev())
    {
        *header = refreshed;
    }
    Ok(())
}
