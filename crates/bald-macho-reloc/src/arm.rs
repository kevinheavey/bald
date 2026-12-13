use anyhow::{Context, Result, ensure};
use bald_macho_core::Placement;
use bald_macho_ids::{InputSectionId, ObjectId, SymbolId};
use bald_macho_types::{
    ARM_RELOC_BR24, ARM_RELOC_HALF, ARM_RELOC_HALF_SECTDIFF, ARM_RELOC_LOCAL_SECTDIFF, ARM_RELOC_PAIR,
    ARM_RELOC_PB_LA_PTR, ARM_RELOC_SECTDIFF, ARM_RELOC_VANILLA, ARM_THUMB_32BIT_BRANCH, ARM_THUMB_RELOC_BR22,
};

use super::{RelocContext, reloc_target, relocation_field, section_in_addr};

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
        let local = |value: i64| -> Result<i64> {
            if let Some(addr) = lookup(value as u32) {
                return Ok(addr as i64);
            }
            Ok(target()? + value - section_in_addr(ctx.objects, object, r) as i64)
        };
        let thumb_symbol = |id: SymbolId| {
            let sym = &obj.symbols[id.index()];
            if sym.is_defined_sect() {
                return sym.n_desc & bald_macho_types::N_ARM_THUMB_DEF != 0;
            }
            if let Some(bald_macho_core::Def::Section { obj, sect, value }) =
                ctx.globals.get(&ctx.symbol_name(object, id))
            {
                let owner = &ctx.objects[obj.index()];
                return owner.symbols.iter().zip(&owner.sym_sect).any(|(s, i)| {
                    i == sect && s.n_value == *value && s.n_desc & bald_macho_types::N_ARM_THUMB_DEF != 0
                });
            }
            false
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
                let mut field = relocation_field(output, at, r.field_width(), &obj.name)?;
                let old = field.read_signed() as i64;
                let mut value = if kind == ARM_RELOC_PB_LA_PTR {
                    let id = symbol.context("ARM PB_LA_PTR must name a symbol")?;
                    let slot = name
                        .and_then(|name| ctx.imports.got.get(&name).copied())
                        .or_else(|| ctx.slot::<false>(object, id));
                    slot.context("ARM PB_LA_PTR is missing its pointer slot")? as i64 + old
                } else if scattered {
                    resolve(s_in)? as i64 + old - i64::from(s_in) + if r.pcrel() { input_p } else { 0 }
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
                    let addr = ctx
                        .symbol_plus(object, symbol, old)
                        .map_or_else(|| target().map(|x| x + old), |a| Ok(a as i64))?;
                    addr | i64::from(thumb_symbol(id) && !r.pcrel())
                } else {
                    local(if r.pcrel() { old + input_p } else { old as u32 as i64 })?
                };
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
                let raw = read32(output, at);
                // The PAIR's low 16 address bits store the other half of the addend.
                let encoded = if halves {
                    let half = mov_imm(raw, thumb);
                    let other = if scattered { pair.symbolnum() & 0xffff } else { b_in & 0xffff };
                    if upper { u32::from(half) << 16 | other } else { other << 16 | u32::from(half) }
                } else {
                    raw
                };
                let value = if scattered {
                    let mut value = encoded.wrapping_add((resolve(s_in)? as u32).wrapping_sub(s_in));
                    if kind != ARM_RELOC_HALF {
                        value = value.wrapping_sub((resolve(b_in)? as u32).wrapping_sub(b_in));
                    }
                    value
                } else if kind == ARM_RELOC_HALF {
                    let address = if symbol.is_some() {
                        target()? + i64::from(encoded as i32)
                    } else {
                        local(i64::from(encoded))?
                    };
                    (address as u32) | u32::from(symbol.is_some_and(thumb_symbol))
                } else {
                    anyhow::bail!("{}: non-scattered ARM section difference relocation", obj.name);
                };
                let word =
                    if halves { set_mov_imm(raw, thumb, (value >> if upper { 16 } else { 0 }) as u16) } else { value };
                output[at..at + 4].copy_from_slice(&word.to_le_bytes());
            }
            ARM_RELOC_BR24 | ARM_THUMB_RELOC_BR22 | ARM_THUMB_32BIT_BRANCH => {
                let raw = read32(output, at);
                let thumb = kind != ARM_RELOC_BR24;
                let old_disp = if thumb {
                    thumb_disp(raw)
                } else {
                    ((raw << 8) as i32 >> 6) as i64 + i64::from((raw >> 23) & 2) * i64::from(raw >> 28 == 15)
                };
                let bias = if thumb { 4 } else { 8 };
                let stub = name.and_then(|name| {
                    ctx.imports
                        .objc_stub
                        .get(&name)
                        .or_else(|| ctx.imports.weak_stub.get(&name))
                        .or_else(|| ctx.imports.stub.get(&name))
                        .copied()
                });
                let was_blx = if thumb { raw & 0x1000_0000 == 0 } else { raw >> 28 == 15 };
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
                    if let Some(addr) = stub {
                        (addr as i64 + addend, false)
                    } else {
                        (target()? + addend, thumb_symbol(id))
                    }
                } else {
                    (local(operand)?, thumb != was_blx)
                };
                let new_pc = if thumb && !target_thumb { (p + bias) & !3 } else { p + bias };
                let disp = dest - new_pc;
                let word = if thumb {
                    ensure!(
                        (-(1 << 24)..(1 << 24)).contains(&disp) && disp % if target_thumb { 2 } else { 4 } == 0,
                        "{}: Thumb branch displacement {disp} is misaligned or out of range",
                        obj.name
                    );
                    set_thumb_disp(raw, disp as u32, target_thumb)
                } else {
                    ensure!(
                        (-(1 << 25)..(1 << 25)).contains(&disp) && disp % if target_thumb { 2 } else { 4 } == 0,
                        "{}: ARM branch displacement {disp} is misaligned or out of range",
                        obj.name
                    );
                    if target_thumb {
                        ensure!(raw >> 24 >= 0xeb, "{}: cannot interwork an ARM jump to Thumb", obj.name);
                        0xfa00_0000 | ((disp as u32 & 2) << 23) | ((disp as u32 >> 2) & 0xff_ffff)
                    } else {
                        (if raw >> 28 == 15 { 0xeb00_0000 } else { raw & 0xff00_0000 })
                            | ((disp as u32 >> 2) & 0xff_ffff)
                    }
                };
                output[at..at + 4].copy_from_slice(&word.to_le_bytes());
            }
            _ => anyhow::bail!("{}: unsupported ARM relocation type {kind}", obj.name),
        }
    }
    Ok(())
}

fn read32(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap())
}

fn mov_imm(word: u32, thumb: bool) -> u16 {
    if thumb {
        (((word & 0xf) << 12) | ((word & 0x0400) << 1) | ((word >> 20) & 0x0700) | ((word >> 16) & 0xff)) as u16
    } else {
        (((word >> 4) & 0xf000) | (word & 0x0fff)) as u16
    }
}

fn set_mov_imm(word: u32, thumb: bool, value: u16) -> u32 {
    let i = u32::from(value);
    if thumb {
        (word & !0x70ff_040f) | ((i >> 12) & 0xf) | ((i >> 1) & 0x0400) | ((i & 0x0700) << 20) | ((i & 0xff) << 16)
    } else {
        (word & !0x000f_0fff) | ((i & 0xf000) << 4) | (i & 0x0fff)
    }
}

fn thumb_disp(word: u32) -> i64 {
    let s = (word >> 10) & 1;
    let i1 = 1 ^ s ^ ((word >> 29) & 1);
    let i2 = 1 ^ s ^ ((word >> 27) & 1);
    let bits = (s << 24) | (i1 << 23) | (i2 << 22) | ((word & 0x3ff) << 12) | ((word >> 15) & 0xffe);
    i64::from((bits << 7) as i32 >> 7)
}

fn set_thumb_disp(word: u32, disp: u32, thumb: bool) -> u32 {
    let s = (disp >> 24) & 1;
    let j1 = 1 ^ s ^ ((disp >> 23) & 1);
    let j2 = 1 ^ s ^ ((disp >> 22) & 1);
    (word & 0xc000_f800)
        | (s << 10)
        | ((disp >> 12) & 0x3ff)
        | (j1 << 29)
        | (j2 << 27)
        | (u32::from(thumb) << 28)
        | ((disp & 0xffe) << 15)
}
