use anyhow::{Context, Result};
use bald_elf_abi::Rela;
use bald_elf_types::{Arch, EM_RISCV, R_RISCV_CALL, R_RISCV_CALL_PLT, R_RISCV_HI20, R_RISCV_RELAX, SHF_EXECINSTR};
use bald_input_types::{FileRef, InputSectionId, SectionId};
use bald_layout_bin_types::Bin;
use bald_layout_placement::Deletions;
use bald_layout_script_types::ScriptItem;
use bald_output_rel_metadata::unwind;
use rayon::prelude::{IndexedParallelIterator, ParallelIterator};
use rustc_hash::FxHashMap;

#[derive(Clone, Copy)]
pub struct Padding {
    pub input: InputSectionId,
    pub bytes: u64,
    pub relocation: u32,
}

/// Whether the output of a partial link says it has RISC-V compressed code.
pub fn compressed(files: &[FileRef<'_>]) -> bool {
    files.iter().any(|file| file.e_machine == EM_RISCV && file.e_flags & 1 != 0)
}

/// Code without compressed instructions says nothing of what it aligns to
/// four bytes, which its links keep. Merged with compressed code, it may no
/// longer have a call or `lui` made two bytes long: the final link would shift
/// a trap handler or a word after it by two. GNU ld and LLD both do.
pub struct Sizes {
    fixed: bool,
    shortened: Option<u64>,
}

impl Sizes {
    pub fn new(object: FileRef<'_>, compressed: bool) -> Self {
        Self { fixed: compressed && object.e_flags & 1 == 0, shortened: None }
    }

    /// `rela`, or a null record for the R_RISCV_RELAX of such an instruction.
    #[inline]
    pub fn keep(&mut self, rela: Rela) -> Rela {
        if !self.fixed {
            return rela;
        }
        match rela.rtype() {
            R_RISCV_CALL | R_RISCV_CALL_PLT | R_RISCV_HI20 => self.shortened = Some(rela.r_offset),
            R_RISCV_RELAX if self.shortened == Some(rela.r_offset) => return Rela { r_info: 0, ..rela },
            _ => {}
        }
        rela
    }
}

/// A partial link that puts an aligned input after relaxable code pads it
/// with an `R_RISCV_ALIGN` (LoongArch: `R_LARCH_ALIGN`) of worst-case NOPs,
/// so the final link's relaxation keeps it aligned. Relaxable code is what
/// that link may shorten, by an `ALIGN` of its own as well. Both personalities do
/// this: GNU ld's plain fill loses the alignment (PR 33236, 34175).
pub fn prepare(files: &[FileRef], bin: &mut Bin<'_>, arch: Arch) -> Result<Vec<Padding>> {
    if !(arch.is_riscv() || arch.is_loongarch()) {
        return Ok(Vec::new());
    }
    let riscv = arch.is_riscv();
    let minimum = if compressed(files) { 2 } else { 4 };
    let (relax, align) = if riscv { (51, 43) } else { (100, 102) };
    let effective: FxHashMap<_, _> =
        bin.script_plans
            .iter()
            .flat_map(|plan| &plan.items)
            .filter_map(|item| {
                if let ScriptItem::Input { section, align, .. } = item { Some((*section, *align)) } else { None }
            })
            .collect();
    let mut members = vec![Vec::new(); bin.outsecs.secs.len()];
    for (file, placements) in bin.placements.iter().enumerate() {
        for (section, placement) in placements.iter().enumerate() {
            let Some(out) = placement.out_sec.output_section() else {
                continue;
            };
            if bin.outsecs.secs[out.index()].flags & SHF_EXECINSTR != 0 {
                members[out.index()].push((placement.offset, file, section));
            }
        }
    }
    let mut pads = Vec::new();
    for (out, mut members) in members.into_iter().enumerate() {
        if members.len() < 2 {
            continue;
        }
        members.sort_by_key(|&(offset, file, section)| (offset, file, section));
        let (mut cursor, mut relaxable) = (0u64, false);
        for (_, file, section) in members {
            let object = files[file];
            let input = InputSectionId::from_usize_unchecked(file, section);
            let alignment = effective.get(&input).copied().unwrap_or(object.section_geometry(section).1).max(1);
            let relas = object.relas_for(section)?;
            // A RISC-V ALIGN at the start only stands in for the section's
            // alignment when its NOPs cover it: GAS also leaves a smaller
            // one there (`.p2align 3` after a `.option norelax` `.p2align 6`).
            let own_alignment = relas.iter().any(|r| {
                r.rtype() == align
                    && r.r_offset == 0
                    && (!riscv || u64::try_from(r.r_addend).is_ok_and(|nops| nops.saturating_add(minimum) >= alignment))
            });
            let padding = relaxable && alignment > minimum && !own_alignment;
            let offset = if padding {
                let bytes = alignment - minimum;
                pads.push(Padding {
                    input: InputSectionId::from_usize_unchecked(file, section),
                    bytes,
                    relocation: align,
                });
                cursor.checked_add(bytes).context("partial-link alignment padding overflows u64")?
            } else {
                bald_arithmetic::checked_align_up_pow2(cursor, alignment)
                    .context("partial-link section alignment overflows u64")?
            };
            bin.placements[file].set_offset(section, offset);
            cursor = offset
                .checked_add(object.section_geometry(section).0)
                .context("partial-link section extent overflows u64")?;
            // An ALIGN alone also shrinks its section: the final link drops
            // the NOPs its place does not need.
            relaxable |= relas.iter().any(|r| r.rtype() == relax || r.rtype() == align);
        }
        bin.outsecs.secs[out].size = cursor;
    }
    // Script replay must include the same padding before placing/evaluating
    // its input and symbol assignments. The final placement locates each pad.
    let padding: FxHashMap<_, _> = pads.iter().map(|pad| (pad.input, pad.bytes)).collect();
    for plan in &mut bin.script_plans {
        let mut items = Vec::with_capacity(plan.items.len());
        for mut item in std::mem::take(&mut plan.items) {
            if let ScriptItem::Input { section, align, .. } = &mut item
                && let Some(&bytes) = padding.get(section)
            {
                items.push(ScriptItem::Advance(bytes));
                *align = minimum;
            }
            items.push(item);
        }
        plan.items = items;
    }
    Ok(pads)
}

/// Round an `.eh_frame` that ends in a record up to its alignment; the copy
/// extends that record over the padding. A dropped FDE can leave the table four
/// bytes short, and the next linker's zero fill there would end it early
/// (GNU ld does not edit RISC-V tables, nor LLD those of a `-r` link).
pub fn unwind_tails(
    par: &bald_par::Par,
    files: &[FileRef<'_>],
    bin: &mut Bin<'_>,
    deletions: &Deletions,
) -> Result<()> {
    let mut last = vec![None; bin.outsecs.secs.len()];
    let inputs: Vec<_> = unwind::inputs(files).collect();
    let tables: Vec<_> = (par.iter(&inputs).with_max_len(8))
        .flat_map_iter(|&input| {
            let object = input.object();
            let bin = &*bin;
            object.eh_frame_sections().filter_map(move |section| {
                let placement = bin.placements[input.file().index()].at(section);
                let out = placement.out_sec.output_section()?;
                let id = SectionId::from_usize_unchecked(section);
                let size = object.section_geometry(section).0 - deletions.total(input.id(id));
                // Only the table's end matters: a script can put more after it.
                let output = &bin.outsecs.secs[out.index()];
                (size != 0 && !output.is_nobits() && placement.offset + size == output.size).then_some((out, input, id))
            })
        })
        .collect();
    for (out, input, id) in tables {
        last[out.index()] = Some((input, id));
    }
    for (output, last) in bin.outsecs.secs.iter_mut().zip(last) {
        let Some((input, section)) = last else { continue };
        let size = bald_arithmetic::checked_align_up_pow2(output.size, output.align.max(1))
            .context("partial-link .eh_frame size overflows u64")?;
        if size != output.size && unwind::ends_in_record(&input.bytes(section, deletions)?, input.object().big_endian) {
            output.size = size;
        }
    }
    Ok(())
}

/// A synthesized ALIGN covers real instructions, not the ordinary zero fill.
pub fn fill(
    pads: &[Padding],
    arch: Arch,
    bin: &Bin<'_>,
    offsets: &[u64],
    out: &mut bald_output_rel_copy::image::Image,
) -> Result<()> {
    for pad in pads {
        let placement = bin.placements[pad.input.file().index()].at(pad.input.section().index());
        let mut at = offsets[placement.out_sec.output_index()] + placement.offset - pad.bytes;
        let mut left = pad.bytes;
        let instruction: &[u8] = if arch.is_loongarch() {
            &[0, 0, 0x40, 3]
        } else if pad.bytes % 4 == 2 {
            &[1, 0]
        } else {
            &[0x13, 0, 0, 0]
        };
        let mut block = [0u8; 256];
        for bytes in block.chunks_exact_mut(instruction.len()) {
            bytes.copy_from_slice(instruction);
        }
        while left != 0 {
            let size = left.min(block.len() as u64) as usize;
            let start = usize::try_from(at)?;
            out.copy::<false>(start..start + size, &block[..size]);
            at += size as u64;
            left -= size as u64;
        }
    }
    Ok(())
}

/// GNU partial links retain explicitly requested section VMAs.
pub fn addresses(bin: &mut Bin<'_>, starts: &[(String, u64)], lld: bool) {
    if lld || starts.is_empty() {
        return;
    }
    // Script descriptions already consumed the override in their own walk;
    // repeated names must retain each subsequent description's address.
    // The first of a name counts.
    let starts: FxHashMap<&[u8], u64> = starts.iter().rev().map(|(name, at)| (name.as_bytes(), *at)).collect();
    for section in bin.outsecs.secs.iter_mut().filter(|section| section.script_index().is_none()) {
        if let Some(address) = starts.get(section.name.as_ref()) {
            section.addr = *address;
        }
    }
}
