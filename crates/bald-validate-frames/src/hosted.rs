//! A partial, named-handler check for a hosted x86-64 PIE. This does
//! not establish startup, PLT call targets, dynamic symbol versions,
//! provider selection, or any unrelated function's correspondence.
use crate::{Contradiction, Error, Handlers, Unsupported, except, header, records, section, sources, word};
use bald_validate_elf::{Elf, Section, Symbol, dynamic, parse, parse_pie};
use std::collections::BTreeMap;

type Check<T> = Result<T, &'static str>;

// The selected handler is a complete function-section contribution.
fn function<'a>(obj: &Elf<'a>, name: &[u8]) -> Check<Symbol<'a>> {
    let mut matching = obj.symbols.iter().filter(|s| s.name == name);
    let symbol = *matching.next().ok_or("missing handler function")?;
    let code = obj.sections.get(symbol.section).ok_or("missing handler code")?;
    if matching.next().is_some()
        || (symbol.bind, symbol.kind) != (1, 2)
        || (code.kind, code.flags) != (1, 6)
        || symbol.size == 0
    {
        return Err("expected one global function");
    }
    Ok(symbol)
}

// Verify the referenced bytes are backed by the named read-only,
// executable or writable load. This is local to the selected sections.
fn mapped(image: &Elf<'_>, s: Section<'_>, flags: u32) -> Check<()> {
    let mut loads = image
        .segments
        .iter()
        .filter(|p| p.kind == 1 && s.addr < p.vaddr.saturating_add(p.memsz) && p.vaddr < s.addr.saturating_add(s.size));
    let p = loads.next().ok_or("unmapped section")?;
    let delta = s.addr.checked_sub(p.vaddr).ok_or("partial section mapping")?;
    if loads.next().is_some()
        || p.flags != flags
        || p.memsz < p.filesz
        || p.offset.checked_add(delta) != Some(s.offset)
        || delta.checked_add(s.size).is_none_or(|end| end > p.filesz)
    {
        return Err("wrong backing or permissions");
    }
    Ok(())
}

fn frame(image: &Elf<'_>, start: u64, expected: &crate::Frame<'_>) -> Check<Handlers> {
    let (_, hdr) = section(image, b".eh_frame_hdr")?.ok_or("missing search table")?;
    let (_, unwind) = section(image, b".eh_frame")?.ok_or("missing frames")?;
    mapped(image, hdr, 4)?;
    mapped(image, unwind, 4)?;
    let mut pointers = image.segments.iter().filter(|p| p.kind == 0x6474_e550);
    let h = pointers.next().ok_or("missing PT_GNU_EH_FRAME")?;
    if pointers.next().is_some()
        || (h.vaddr, h.offset, h.memsz, h.filesz, h.flags) != (hdr.addr, hdr.offset, hdr.size, hdr.size, 4)
    {
        return Err("PT_GNU_EH_FRAME disagrees with search table");
    }
    let mut index = BTreeMap::new();
    let mut found = None;
    for record in records(unwind.data, true, Some(unwind.addr))? {
        let at = unwind.addr + record.offset as u64;
        let pc = (at + 8).checked_add_signed(record.initial.into()).ok_or("PC overflow")?;
        if index.insert(pc, at).is_some() {
            return Err("duplicate frame");
        }
        let current = record.frame;
        if pc == start {
            if current.range != expected.range
                || current.instructions != expected.instructions
                || current.common != expected.common
            {
                return Err("wrong handler frame");
            }
            found = current.handlers;
        } else if current.handlers.is_some()
            || pc < start + u64::from(expected.range) && pc.saturating_add(u64::from(current.range)) > start
        {
            return Err("unexpected or overlapping handler frame");
        }
    }
    header(hdr, unwind.addr, &index)?;
    found.filter(|h| h.indirect).ok_or("missing indirect handler")
}

fn qword(bytes: &[u8]) -> u64 {
    u64::from_le_bytes(bytes[..8].try_into().unwrap())
}

// Match each pointer cell to its runtime R_X86_64_64 import. A nearby
// GLOB_DAT or PLT slot with the same spelling cannot stand in for it.
fn imports(image: &Elf<'_>, cells: &BTreeMap<u64, &[u8]>) -> Check<()> {
    let mut view = dynamic::read(image, |n| {
        matches!(
            n,
            b".dynsym"
                | b".dynstr"
                | b".dynamic"
                | b".interp"
                | b".gnu.hash"
                | b".hash"
                | b".gnu.version"
                | b".gnu.version_r"
                | b".rela.dyn"
                | b".rela.plt"
                | b".got.plt"
        )
    })
    .map_err(|_| "invalid dynamic tables")?;
    let relas = view.section(b".rela.dyn").ok_or("missing dynamic relocations")?;
    let plt = view.section(b".rela.plt").ok_or("missing PLT relocations")?;
    mapped(image, view.section(b".dynamic").ok_or("missing dynamic section")?, 6)?;
    for s in [view.symbols, view.strings, relas, plt] {
        mapped(image, s, 4)?;
    }
    // DT_RELA, DT_RELASZ, DT_RELAENT. The DT_RELACOUNT prefix is
    // resolved without looking up symbols.
    // Also rule out an alternate REL/RELR table or an overlapping
    // DT_JMPREL write that could change an otherwise correct reference.
    if [17, 18, 19, 35, 36, 37].iter().any(|&tag| view.tags.take(tag).is_some()) {
        return Err("unsupported alternate relocation table");
    }
    for (tag, value) in [(7, relas.addr), (8, relas.size), (9, 24), (23, plt.addr), (2, plt.size), (20, 7)] {
        view.tags.require(tag, value).map_err(|_| "wrong dynamic relocation table")?;
    }
    let relative = view.tags.take(0x6fff_fff9).unwrap_or_default();
    let mut data = image.sections.iter().copied().filter(|s| s.name == b".data");
    let storage = data.next().ok_or("missing indirect reference storage")?;
    if data.next().is_some() || (storage.kind, storage.flags) != (1, 3) {
        return Err("invalid data section");
    }
    mapped(image, storage, 6)?;
    for (&addr, &name) in cells {
        if addr < storage.addr
            || addr.checked_add(8).is_none_or(|end| end > storage.addr + storage.size)
            || !addr.is_multiple_of(8)
        {
            return Err("invalid indirect reference address");
        }
        if plt.data.as_chunks::<24>().0.iter().any(|r| qword(r).abs_diff(addr) < 8 || word(r, 8) != Ok(7)) {
            return Err("unexpected PLT write");
        }
        let mut candidates =
            relas.data.as_chunks::<24>().0.iter().enumerate().filter(|(_, r)| qword(&r[..]).abs_diff(addr) < 8);
        let (index, r) = candidates.next().ok_or("missing pointer relocation")?;
        if candidates.next().is_some()
            || qword(r) != addr
            || (index as u64) < relative
            || word(r, 8)? != 1
            || qword(&r[16..]) != 0
        {
            return Err("expected one R_X86_64_64 without addend");
        }
        let sym = view.symbols.data.as_chunks::<24>().0.get(word(r, 12)? as usize).ok_or("bad dynamic symbol")?;
        let expected = if name.starts_with(b"_ZTI") { 0x11 } else { 0x12 };
        if sym[4] != expected
            || sym[5..] != [0; 19]
            || view
                .strings
                .data
                .get(word(sym, 0)? as usize..)
                .and_then(|s| s.strip_prefix(name))
                .and_then(|s| s.first())
                != Some(&0)
        {
            return Err("wrong imported handler or type");
        }
    }
    Ok(())
}

fn verify(input: &Elf<'_>, image: &Elf<'_>, name: &[u8], source: &crate::Source<'_>, table: usize) -> Check<()> {
    let function = function(image, name)?;
    let code = image.sections[function.section];
    mapped(image, code, 5)?;
    if function.size != u64::from(source.frame.range) {
        return Err("wrong function size");
    }
    let offset = function.value.checked_sub(code.addr).ok_or("function below code")? as usize;
    let mut linked =
        code.data.get(offset..).and_then(|b| b.get(..function.size as usize)).ok_or("function above code")?.to_owned();
    let original = input.sections[source.code].data;
    // Mask only the input's PC-relative call displacements. PLT and
    // provider binding are separate checks outside this property.
    for r in input.relas.iter().filter(|r| r.section == source.code) {
        let at = usize::try_from(r.offset).map_err(|_| "call offset")?;
        if r.kind != 4
            || r.addend != -4
            || at == 0
            || original.get(at - 1) != Some(&0xe8)
            || at > original.len()
            || original.len() - at < 4
        {
            return Err("unsupported handler relocation");
        }
        linked[at..at + 4].copy_from_slice(&original[at..at + 4]);
    }
    if linked != original {
        return Err("wrong handler code");
    }
    let h = frame(image, function.value, &source.frame)?;
    let (_, lsda) = section(image, b".gcc_except_table")?.ok_or("missing LSDA")?;
    mapped(image, lsda, 4)?;
    let original = input.sections[table].data;
    if h.lsda != lsda.addr || lsda.data.len() != original.len() {
        return Err("wrong LSDA pointer or extent");
    }
    let mut linked = lsda.data.to_owned();
    let named_cell = |addr, spelling| {
        let mut rows = image.symbols.iter().filter(|s| s.name == spelling);
        let s = rows.next().ok_or("missing exception cell symbol")?;
        if rows.next().is_some()
            || !matches!(s.bind, 0 | 2)
            || (s.value, s.kind, s.vis, s.size) != (addr, 1, 2, 8)
            || image.sections.get(s.section).is_none_or(|t| t.name != b".data")
        {
            return Err("wrong exception cell symbol");
        }
        Ok(())
    };
    named_cell(h.personality, b"DW.ref.__gxx_personality_v0".as_slice())?;
    let mut cells = BTreeMap::from([(h.personality, b"__gxx_personality_v0".as_slice())]);
    for r in input.relas.iter().filter(|r| r.section == table) {
        let target = bald_validate_lsda::target(input, r, true)?;
        let at = r.offset as usize;
        let cell = except::pointer(Some(lsda.addr), at, word(&linked, at)?, true)?;
        let slot = input.symbols[r.symbol];
        if slot.bind != 0 {
            named_cell(cell, slot.name)?;
        }
        if cells.insert(cell, target).is_some_and(|prior| prior != target) {
            return Err("aliased handler cells");
        }
        linked[at..at + 4].copy_from_slice(&original[at..at + 4]);
    }
    if linked != original {
        return Err("wrong LSDA bytes");
    }
    imports(image, &cells)
}

/// Check one whole PIC C++ handler in a hosted PIE with a single LSDA.
/// This is a property of that handler, not a verdict on the whole image.
pub fn check_handler(object: &[u8], output: &[u8], name: &[u8]) -> Result<(), Error> {
    let unsupported = |why: &str| Unsupported(format!("handler input: {why}"));
    let input = parse(object).map_err(|e| unsupported(&e.to_string()))?;
    let symbol = function(&input, name).map_err(unsupported)?;
    let sources = sources(&input).map_err(unsupported)?;
    let [source] = sources.as_slice() else {
        return Err(unsupported("expected one input FDE"));
    };
    let Some((personality, _, table)) = source.refs else {
        return Err(unsupported("missing personality"));
    };
    if input.kind != 1
        || symbol.section != source.code
        || symbol.value != 0
        || symbol.size != input.sections[source.code].size
        || source.delta != 0
        || symbol.size != u64::from(source.frame.range)
        || input.symbols[personality].name != b"DW.ref.__gxx_personality_v0"
    {
        return Err(unsupported("expected one PIC C++ handler"));
    }
    let bad = |why: &str| Contradiction(format!("hosted handler: {why}"));
    let image = parse_pie(output).map_err(|e| bad(&e.to_string()))?;
    verify(&input, &image, name, source, table).map_err(bad)
}
