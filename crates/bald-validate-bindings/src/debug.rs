//! Separate non-allocated DWARF metadata from runtime obligations.
//! These checks cover isolation and the ELF envelope only. We make no
//! claim about DWARF contents, output debug ranges or debugger behavior.
use crate::Error;
use bald_validate_elf::{Elf, Section};

/// Input payload bytes exclude the relocation tables, counted by rows.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Exclusions {
    pub sections: usize,
    pub bytes: u64,
    pub fields: usize,
}

pub fn is_debug(s: &Section<'_>) -> bool {
    if s.kind != 1 || s.addr != 0 || s.link != 0 || s.info != 0 || s.size != s.data.len() as u64 {
        return false;
    }
    let Some(name) = s.name.strip_prefix(b".debug_") else { return false };
    let strings = matches!(name, b"str" | b"line_str");
    let plain = matches!(name, b"abbrev" | b"addr" | b"aranges" | b"frame" | b"info" | b"line")
        || matches!(name, b"names" | b"gnu_pubnames" | b"gnu_pubtypes" | b"pubnames")
        || matches!(name, b"loc" | b"loclists" | b"ranges" | b"rnglists" | b"str_offsets");
    ((plain || strings) && s.flags == 0 && s.entsize == 0)
        || (strings && s.flags == 0x30 && s.entsize == 1 && s.align == 1 && s.data.last().is_none_or(|&b| b == 0))
}

fn debug_table(name: &[u8]) -> bool {
    name.starts_with(b".rela.debug_") || name.starts_with(b".crel.debug_")
}

fn inspect(obj: &Elf<'_>, excluded: &mut Exclusions) -> Result<(), &'static str> {
    let mut records = 0;
    for s in &obj.sections {
        // rustc emits a separate *allocated* debugger-script reference.
        // Leave it and its users in the ordinary GC, binding and byte checks.
        if s.name == b".debug_gdb_scripts" && s.kind == 1 && s.flags == 0x32 {
            continue;
        }
        if s.name.starts_with(b".debug_") {
            if !is_debug(s) {
                return Err("unrecognized or allocated DWARF section");
            }
            excluded.sections += 1;
            excluded.bytes = excluded.bytes.checked_add(s.size).ok_or("debug size overflow")?;
        }
        let target = obj.sections.get(s.info);
        // The ELF reader has decoded both explicit-addend formats. Require
        // the matching envelope and count fields from the original header.
        let format = match s.kind {
            4 => Some((b".rela".as_slice(), 24, 8)),
            0x4000_0014 => Some((b".crel".as_slice(), 1, 1)),
            _ => None,
        };
        if debug_table(s.name) || format.is_some() && target.is_some_and(is_debug) {
            let invalid = "invalid DWARF relocation table";
            let (prefix, width, align) = format.ok_or(invalid)?;
            if s.addr != 0
                || !matches!(s.flags, 0 | 0x40)
                || s.entsize != width
                || s.size != s.data.len() as u64
                || !s.size.is_multiple_of(width)
                || s.align != align
                || !obj.sections.get(s.link).is_some_and(|t| t.kind == 2)
                || !target.is_some_and(|t| is_debug(t) && s.name.strip_prefix(prefix) == Some(t.name))
            {
                return Err(invalid);
            }
            records += bald_validate_elf_tables::relocations::advertised(s.kind, s.data).ok_or(invalid)?;
        }
    }
    for sym in &obj.symbols {
        if obj.sections.get(sym.section).is_some_and(is_debug)
            && ((sym.bind, sym.kind, sym.vis, sym.value, sym.size) != (0, 3, 0, 0, 0) || !sym.name.is_empty())
        {
            return Err("expected only local section symbols in DWARF metadata");
        }
    }
    let mut spans = Vec::new();
    for r in &obj.relas {
        let source = obj.sections.get(r.section).ok_or("invalid relocation section")?;
        let symbol = obj.symbols.get(r.symbol).ok_or("invalid relocation symbol")?;
        let target = obj.sections.get(symbol.section);
        if !is_debug(source) {
            if target.is_some_and(is_debug) {
                return Err("non-DWARF relocation points into excluded metadata");
            }
            continue;
        }
        // Clang emits external addresses directly or by index without a
        // code use. Keep the symbol and every runtime use for resolution.
        let external = matches!(source.name, b".debug_info" | b".debug_addr")
            && (r.kind, r.addend, symbol.section, symbol.kind, symbol.value, symbol.size) == (1, 0, 0, 0, 0, 0)
            && matches!((symbol.bind, symbol.vis), (1, 0 | 2) | (2, 0))
            && !symbol.name.is_empty();
        if !external && !target.is_some_and(|s| is_debug(s) || s.flags & 2 != 0) {
            return Err("DWARF reference outside defined sections");
        }
        let width = match r.kind {
            1 => 8,                                                                      // R_X86_64_64
            10 => 4,                                                                     // R_X86_64_32
            17 if symbol.kind == 6 && target.is_some_and(|s| s.flags & 0x400 != 0) => 8, // DTPOFF64
            21 if symbol.kind == 6 && target.is_some_and(|s| s.flags & 0x400 != 0) => 4, // DTPOFF32
            _ => return Err("unsupported DWARF relocation kind"),
        };
        let end = r.offset.checked_add(width).filter(|&v| v <= source.size).ok_or("DWARF field outside section")?;
        spans.push((r.section, r.offset, end));
    }
    spans.sort_unstable();
    if spans.len() != records || spans.windows(2).any(|p| p[0].0 == p[1].0 && p[0].2 > p[1].1) {
        return Err("incomplete or overlapping DWARF relocation records");
    }
    excluded.fields += records;
    Ok(())
}

/// Remove only debug-origin edges before the ordinary liveness and field
/// checks. Preserve all original section and symbol indices.
pub fn exclude(objects: &mut [Elf<'_>]) -> Result<Exclusions, Error> {
    let mut excluded = Exclusions::default();
    for (file, obj) in objects.iter_mut().enumerate() {
        if obj.sections.iter().any(|s| s.name.starts_with(b".debug_") || debug_table(s.name)) {
            inspect(obj, &mut excluded).map_err(|why| Error::Unsupported(format!("input {file}: {why}")))?;
            obj.relas.retain(|r| !is_debug(&obj.sections[r.section]));
            // Large debug archives can have many more metadata rows than
            // runtime fields. Release their space before constructing GC edges.
            obj.relas.shrink_to_fit();
        }
    }
    Ok(excluded)
}
