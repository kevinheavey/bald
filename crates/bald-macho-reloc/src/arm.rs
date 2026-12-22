use anyhow::{Context, Result, ensure};
use bald_macho_core::Placement;
use bald_macho_ids::{InputSectionId, ObjectId, SymbolId};
use bald_macho_types::{
    ARM_RELOC_BR24, ARM_RELOC_HALF, ARM_RELOC_HALF_SECTDIFF, ARM_RELOC_LOCAL_SECTDIFF, ARM_RELOC_PAIR,
    ARM_RELOC_PB_LA_PTR, ARM_RELOC_SECTDIFF, ARM_RELOC_VANILLA, ARM_THUMB_32BIT_BRANCH, ARM_THUMB_RELOC_BR22,
};

use super::{RelocContext, reloc_target, relocation_field, section_in_addr};
use bald_macho_arm::{
    arm_branch_disp, arm_mov_imm, arm_set_branch_disp, arm_set_mov_imm, branch_bias, branch_opcode, branch_pc,
    import_entry,
};

pub fn apply(
    output: &mut [u8],
    ctx: &RelocContext<'_>,
    object: ObjectId,
    section: InputSectionId,
    placement: Placement,
) -> Result<()> {
    let obj = &ctx.objects[object.index()];
    let sec = &obj.sections[section.index()];
    let out = &ctx.out_secs[placement.out_sec.index()];
    let base = out.addr + placement.offset;
    let offset = out.offset as usize + placement.offset as usize;
    let target_ctx = ctx.target_context();
    let lookup = |value: u32| ctx.sections.addr_in_object(ctx.out_secs, ctx.placements, object, u64::from(value));
    let resolve = |value: u32| {
        lookup(value).with_context(|| format!("{}: ARM relocation targets unplaced input address {value:#x}", obj.name))
    };
    let shift = |from: u32, to: u32| {
        (bald_macho_reloc_target::liveness::scattered_shift(obj, lookup, from, to))
            .with_context(|| format!("{}: ARM relocation targets unplaced input address {from:#x}", obj.name))
    };
    for (index, &r) in sec.relocs.iter().enumerate() {
        let kind = r.r_type();
        if kind == ARM_RELOC_PAIR {
            continue;
        }
        let site = r.r_address as u64;
        let p = (base + site) as i64;
        let input_p = (sec.addr + site) as i64;
        let at = offset + site as usize;
        let symbol = r.is_extern().then(|| SymbolId::from_raw(r.symbolnum()));
        let name = symbol.map(|id| ctx.symbol_name(object, id));
        let scattered = !r.is_extern() && r.symbolnum() & bald_macho_types::ARM_NORMALIZED_SCATTERED != 0;
        // Ordinary R_ABS: symbol field 0, no marker; the field content is
        // the input address (ld64 resolves it to the absolute symbol there).
        let absolute = !r.is_extern() && !scattered && r.symbolnum() == 0;
        let s_in = sec.reloc_value(index) as u32;
        let target = || reloc_target(&target_ctx, object, r).map(|addr| addr as i64);
        // The relocation names its section. The address alone does not: just
        // past the section's end (`&array[N]`) or before its start, another
        // section may lie, to be placed elsewhere. Splitting leaves a section
        // so named whole, so its one placement covers every offset.
        let named = InputSectionId::from_macho_ordinal(r.symbolnum())
            .filter(|_| !r.is_extern())
            .and_then(|id| obj.sections.get(id.index()));
        let local = |value: i64| -> Result<i64> {
            if named.is_none()
                && let Some(addr) = lookup(value as u32)
            {
                return Ok(addr as i64);
            }
            Ok(target()? + value - section_in_addr(ctx.objects, object, r) as i64)
        };
        let local_thumb = |value: u32| {
            let value = u64::from(value);
            named.is_none_or(|section| value >= section.addr && value - section.addr < section.size)
                && ctx.sections.is_thumb(object, value)
        };
        // This object's own copy is Thumb, whose bit its addends then hold.
        let own_thumb = |id: SymbolId| {
            let sym = &obj.symbols[id.index()];
            sym.is_defined_sect() && sym.n_desc & bald_macho_types::N_ARM_THUMB_DEF != 0
        };
        // A global takes the chosen copy's mode: a weak one's may differ.
        let thumb_symbol = |id: SymbolId| match ctx.globals.get(&ctx.symbol_name(object, id)) {
            Some(bald_macho_core::Def::Section { obj: at, value, .. }) if obj.symbols[id.index()].is_ext() => {
                ctx.sections.is_thumb(*at, *value)
            }
            _ => own_thumb(id),
        };
        match kind {
            ARM_RELOC_VANILLA | ARM_RELOC_PB_LA_PTR => {
                if kind == ARM_RELOC_VANILLA && symbol.is_some_and(|id| ctx.import_name(object, id).is_some()) {
                    ensure!(
                        !r.pcrel() && r.field_width() == 4,
                        "{}: imported ARM pointer must be absolute and 4 bytes",
                        obj.name
                    );
                    continue;
                }
                let mut field = relocation_field(output, at, r.width(), &obj.name)?;
                let old = field.read_signed() as i64;
                let mut value = if kind == ARM_RELOC_PB_LA_PTR {
                    let id = symbol.context("ARM PB_LA_PTR must name a symbol")?;
                    let slot = name
                        .and_then(|name| ctx.imports.got.get(&name).copied())
                        .or_else(|| ctx.slot::<false>(object, id));
                    slot.context("ARM PB_LA_PTR is missing its pointer slot")? as i64 + old
                } else if scattered {
                    shift(s_in, if r.pcrel() { s_in } else { old as u32 })? + old + if r.pcrel() { input_p } else { 0 }
                } else if absolute && kind == ARM_RELOC_VANILLA {
                    let input = old as u32;
                    if let Some(addr) = lookup(input) {
                        // Addend is zero: the field held the input address.
                        addr as i64
                    } else if obj.symbols.iter().any(|s| s.is_absolute() && s.n_value == u64::from(input)) {
                        // The value already is the absolute symbol's address.
                        old
                    } else {
                        anyhow::bail!("{}: R_ABS relocation has no symbol at {input:#x}", obj.name)
                    }
                } else if let Some(id) = symbol {
                    let old = if own_thumb(id) && !r.pcrel() { old & !1 } else { old };
                    let addr = ctx
                        .symbol_plus(object, symbol, old)
                        .map_or_else(|| target().map(|x| x + old), |a| Ok(a as i64))?;
                    addr | i64::from(thumb_symbol(id) && !r.pcrel())
                } else {
                    local(if r.pcrel() { old + input_p } else { old as u32 as i64 })?
                };
                if !r.pcrel() && kind == ARM_RELOC_VANILLA && symbol.is_none() {
                    let input = if scattered { s_in } else { old as u32 };
                    value |= i64::from(local_thumb(input));
                }
                if r.pcrel() {
                    value -= p;
                }
                field.write_signed(value);
            }
            ARM_RELOC_SECTDIFF | ARM_RELOC_LOCAL_SECTDIFF | ARM_RELOC_HALF | ARM_RELOC_HALF_SECTDIFF => {
                let pair = sec.relocs[index + 1];
                let b_in = sec.reloc_value(index + 1) as u32;
                let halves = matches!(kind, ARM_RELOC_HALF | ARM_RELOC_HALF_SECTDIFF);
                let thumb = r.length() & 2 != 0;
                let upper = r.length() & 1 != 0;
                let raw = bald_binary_read::read_u32_le(output, at).unwrap();
                // The PAIR's low 16 address bits store the other half of the addend.
                let encoded = if halves {
                    let half = arm_mov_imm(raw, thumb);
                    let other = if scattered { pair.symbolnum() & 0xffff } else { b_in & 0xffff };
                    if upper { u32::from(half) << 16 | other } else { other << 16 | u32::from(half) }
                } else {
                    raw
                };
                let value = if scattered {
                    // A difference's field holds a constant beside the target
                    // (a PC bias): as in ld64, it moves with `r_value`'s piece.
                    let mut value = encoded.wrapping_add((resolve(s_in)? as u32).wrapping_sub(s_in));
                    if kind != ARM_RELOC_HALF {
                        value = value.wrapping_sub((resolve(b_in)? as u32).wrapping_sub(b_in));
                    }
                    value | u32::from(ctx.sections.is_thumb(object, u64::from(s_in)))
                } else if kind == ARM_RELOC_HALF {
                    let address = if let Some(id) = symbol {
                        let encoded = if own_thumb(id) { encoded & !1 } else { encoded };
                        target()? + i64::from(encoded as i32)
                    } else {
                        local(i64::from(encoded))?
                    };
                    (address as u32) | u32::from(symbol.map_or_else(|| local_thumb(encoded), thumb_symbol))
                } else {
                    anyhow::bail!("{}: non-scattered ARM section difference relocation", obj.name);
                };
                let half = (value >> if upper { 16 } else { 0 }) as u16;
                let word = if halves { arm_set_mov_imm(raw, thumb, half) } else { value };
                output[at..at + 4].copy_from_slice(&word.to_le_bytes());
            }
            ARM_RELOC_BR24 | ARM_THUMB_RELOC_BR22 | ARM_THUMB_32BIT_BRANCH => {
                let raw = bald_binary_read::read_u32_le(output, at).unwrap();
                let thumb = kind != ARM_RELOC_BR24;
                let old_disp = arm_branch_disp(raw, thumb);
                let bias = branch_bias(thumb);
                let was_blx = if thumb { raw & 0xd000_0000 == 0xc000_0000 } else { raw >> 28 == 15 };
                let old_pc = if thumb && was_blx { (input_p + bias) & !3 } else { input_p + bias };
                let operand = old_pc + old_disp;
                let (dest, target_thumb) = if let Some(id) = symbol {
                    // The instruction stores a wrapped branch addend, not an
                    // address, when its input section exceeds the branch range.
                    let (limit, mask) =
                        if thumb { (0x0100_0000u32, 0xfe00_0000u32) } else { (0x0200_0000, 0xfc00_0000) };
                    let source = input_p as u32;
                    let wrap = if source > limit { source.wrapping_add(limit - 1) & mask } else { 0 };
                    let addend = i64::from((operand as u32).wrapping_sub(wrap) as i32);
                    let n = ctx.symbol_name(object, id);
                    let imports = ctx.imports;
                    // A local symbol never binds to a same-named global's stub.
                    let stub = obj.symbols[id.index()]
                        .is_ext()
                        .then(|| imports.objc_stub.get(&n).or_else(|| imports.stub.get(&n)))
                        .flatten();
                    if let Some(&addr) = stub {
                        let (entry, tail) = import_entry(raw, thumb, addr, || imports.thumb_tails.get(&n).copied());
                        let entry = entry.context("missing Thumb tail veneer")?;
                        (entry as i64 + addend, tail)
                    } else {
                        (target()? + addend, thumb_symbol(id))
                    }
                } else {
                    // The assembler leaves a local call's opcode as written:
                    // the mode of the function it names decides the opcode.
                    let mode = ctx.sections.mode(object, operand as u64);
                    (local(operand)?, mode.unwrap_or(thumb != was_blx))
                };
                let new_pc = branch_pc(p + bias, thumb, target_thumb);
                let disp = dest - new_pc;
                let opcode = branch_opcode(raw, thumb, target_thumb)
                    .with_context(|| format!("{}: ARM branch needs an interworking veneer", obj.name))?;
                let word =
                    arm_set_branch_disp(opcode, thumb, thumb != target_thumb, i128::from(disp)).with_context(|| {
                        format!("{}: ARM branch displacement {disp} is misaligned or out of range", obj.name)
                    })?;
                output[at..at + 4].copy_from_slice(&word.to_le_bytes());
            }
            _ => anyhow::bail!("{}: unsupported ARM relocation type {kind}", obj.name),
        }
    }
    Ok(())
}
