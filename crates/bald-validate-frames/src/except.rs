//! Translation of GCC/Clang x86-64 C cleanup and C++ exception references. For these
//! encodings the LSDA is ordinary read-only data. Only its type slots can
//! be relocated. The enclosing field checker verifies their exact targets
//! and all other bytes against the original contribution.
use bald_validate_elf::{Elf, Rela};

type Result<T> = std::result::Result<T, &'static str>;

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub(super) struct Handlers {
    pub indirect: bool,
    pub personality: u64,
    pub lsda: u64,
}

pub(super) fn pointer(base: Option<u64>, at: usize, value: u32, relative: bool) -> Result<u64> {
    match base {
        None if value != 0 => Err("expected zero in exception reference before relocation"),
        Some(addr) if relative => addr
            .checked_add(at as u64)
            .and_then(|v| v.checked_add_signed(value as i32 as i64))
            .ok_or("exception reference overflow"),
        _ => Ok(value.into()),
    }
}

// An indirect encoding points at a relocated, pointer-sized cell. GCC
// uses a hidden weak COMDAT. Clang also uses local cells for type info.
pub(super) fn target<'a>(obj: &Elf<'a>, field: &Rela, indirect: bool) -> Result<&'a [u8]> {
    let symbol = obj.symbols.get(field.symbol).ok_or("missing exception reference")?;
    if field.addend != 0 {
        return Err("exception reference with offset");
    }
    if !indirect {
        return Ok(symbol.name);
    }
    let slot = obj.sections.get(symbol.section).ok_or("missing indirect reference cell")?;
    let named = (symbol.bind, symbol.kind, symbol.vis, symbol.size) == (2, 1, 2, 8);
    if symbol.value != 0
        || slot.data != [0; 8]
        || slot.flags & !0x200 != 3
        || slot.kind != 1
        || !named && (symbol.bind, symbol.kind) != (0, 3)
    {
        return Err("unsupported indirect reference cell");
    }
    let mut fields = obj.relas.iter().filter(|r| r.section == symbol.section);
    let r = fields.next().ok_or("missing indirect reference relocation")?;
    let target = obj.symbols.get(r.symbol).ok_or("missing indirect reference target")?.name;
    if fields.next().is_some()
        || (r.offset, r.kind, r.addend) != (0, 1, 0)
        || named && symbol.name.strip_prefix(b"DW.ref.") != Some(target)
    {
        return Err("wrong indirect reference relocation");
    }
    Ok(target)
}

pub(super) fn references(obj: &Elf<'_>, personality: &Rela, table: &Rela, indirect: bool, range: u32) -> Result<usize> {
    let symbol = obj.symbols.get(personality.symbol).ok_or("missing personality")?;
    let handler = target(obj, personality, indirect)?;
    if !matches!(handler, b"__gxx_personality_v0" | b"__gcc_personality_v0") || symbol.bind == 0 {
        return Err("unsupported personality reference");
    }
    let symbol = obj.symbols.get(table.symbol).ok_or("missing LSDA")?;
    let index = symbol.section;
    let section = obj.sections.get(index).ok_or("missing LSDA section")?;
    if (symbol.bind, symbol.kind, symbol.value) != (0, 3, 0)
        || !(section.name == b".gcc_except_table" || section.name.starts_with(b".gcc_except_table."))
        || section.flags & !0x200 != 2
        || section.kind != 1
    {
        return Err("expected an LSDA section symbol");
    }
    let fields = obj.relas.iter().filter(|r| r.section == index);
    if handler == b"__gcc_personality_v0" {
        if fields.count() != 0 {
            return Err("relocation in cleanup table");
        }
        let offset = usize::try_from(table.addend).map_err(|_| "invalid cleanup offset")?;
        let data = cleanup(section.data, offset)?;
        lsda(data, std::iter::empty(), range, indirect)?;
        return Ok(index);
    }
    if table.addend != 0 {
        return Err("nonzero C++ LSDA addend");
    }
    for field in fields.clone() {
        if !target(obj, field, indirect)?.starts_with(b"_ZTI") {
            return Err("expected C++ type information");
        }
    }
    lsda(section.data, fields, range, indirect)?;
    Ok(index)
}

struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Reader<'_> {
    fn byte(&mut self) -> Result<u8> {
        let b = *self.bytes.get(self.at).ok_or("truncated LSDA")?;
        self.at += 1;
        Ok(b)
    }

    fn leb(&mut self, signed: bool) -> Result<i64> {
        let mut v = 0;
        for shift in [0, 7, 14, 21, 28] {
            let b = self.byte()?;
            v |= i64::from(b & 0x7f) << shift;
            if b < 128 {
                return Ok(if signed && b & 0x40 != 0 { v - (128_i64 << shift) } else { v });
            }
        }
        Err("oversized LSDA LEB128")
    }

    fn unsigned(&mut self) -> Result<usize> {
        usize::try_from(self.leb(false)?).map_err(|_| "LSDA offset overflow")
    }

    fn end(&mut self) -> Result<usize> {
        self.unsigned()?.checked_add(self.at).filter(|v| *v <= self.bytes.len()).ok_or("truncated LSDA table")
    }
}

// GCC can emit a second cleanup table for a split cold path. With
// no action or type data, each table ends just after the call sites.
// Never accept an offset into the middle of an existing record.
fn cleanup(bytes: &[u8], offset: usize) -> Result<&[u8]> {
    let mut input = Reader { bytes, at: 0 };
    loop {
        let start = input.at;
        if start > offset || !bytes[start..].starts_with(&[0xff, 0xff, 1]) {
            return Err("not a cleanup table boundary");
        }
        input.at += 3;
        input.at = input.end()?;
        if start == offset {
            return Ok(&bytes[start..input.at]);
        }
    }
}

// One function per LSDA. Omitted LPStart means that a
// landing pad and every protected interval are offsets from the FDE PC.
fn lsda<'a>(bytes: &[u8], relocs: impl Iterator<Item = &'a Rela>, range: u32, indirect: bool) -> Result<()> {
    let mut input = Reader { bytes, at: 0 };
    if input.byte()? != 0xff {
        return Err("explicit LSDA landing pad base");
    }
    let encoding = input.byte()?;
    let base = match encoding {
        0xff => None,
        n if n == if indirect { 0x9b } else { 3 } => Some(input.end()?),
        _ => return Err("unknown LSDA type encoding"),
    };
    if input.byte()? != 1 {
        return Err("expected ULEB128 call-site fields");
    }
    let actions = input.end()?;
    let mut end = 0;
    let mut pending = Vec::new();
    while input.at < actions {
        let start = input.unsigned()?;
        let length = input.unsigned()?;
        let landing = input.unsigned()?;
        let action = input.unsigned()?;
        if start < end
            || start > range as usize
            || length > range as usize - start
            || landing >= range as usize
            || landing == 0 && action != 0
        {
            return Err("LSDA call site outside FDE or overlapping");
        }
        end = start + length;
        if action != 0 {
            pending.push(actions.checked_add(action - 1).ok_or("LSDA action overflow")?);
        }
    }
    if input.at != actions {
        return Err("partial LSDA call site");
    }
    // Positive filters index backwards in four-byte units from TType.
    // The displacement to another action is relative to the second SLEB.
    let mut seen = std::collections::BTreeSet::new();
    let mut slots = std::collections::BTreeSet::new();
    let mut end = actions;
    for mut pos in pending {
        let mut path = std::collections::BTreeSet::new();
        loop {
            if pos < actions || !path.insert(pos) {
                return Err("invalid or cyclic LSDA action");
            }
            if !seen.insert(pos) {
                break;
            }
            input.at = pos;
            let filter = usize::try_from(input.leb(true)?).map_err(|_| "negative LSDA exception specification")?;
            if filter != 0 {
                let slot = filter
                    .checked_mul(4)
                    .and_then(|delta| base?.checked_sub(delta))
                    .ok_or("invalid LSDA type index")?;
                slots.insert(slot);
            }
            let next = input.at;
            let delta = isize::try_from(input.leb(true)?).map_err(|_| "LSDA action displacement overflow")?;
            end = end.max(input.at);
            if delta == 0 {
                break;
            }
            pos = next.checked_add_signed(delta).ok_or("LSDA action overflow")?;
        }
    }
    if end > slots.first().copied().or(base).unwrap_or(bytes.len()) {
        return Err("LSDA action overlaps type table");
    }
    for field in relocs {
        let at = usize::try_from(field.offset).map_err(|_| "LSDA relocation offset")?;
        if field.kind != if indirect { 2 } else { 10 } || !slots.remove(&at) {
            return Err("relocation outside LSDA type table");
        }
    }
    for at in slots {
        if bytes[at..at + 4] != [0; 4] {
            return Err("nonzero unrelocated exception type");
        }
    }
    Ok(())
}

#[test]
#[cfg(not(kani))]
fn call_sites_actions_and_type_references_are_bounded_by_their_owner() {
    // One protected byte. A catch-all follows the typed handler.
    let bytes = [0xff, 3, 21, 1, 4, 1, 1, 2, 3, 2, 0, 1, 0x7d, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    let field = Rela { section: 0, offset: 20, kind: 10, symbol: 1, addend: 0 };
    let check = |data: &[u8], r| lsda(data, std::iter::once(&r), 3, false);
    check(&bytes, field).unwrap();
    for end in 0..bytes.len() {
        assert!(check(&bytes[..end], field).is_err());
    }
    for (pos, value) in [
        (1, 0x9b),  // indirect type encoding in a direct CIE
        (4, 3),     // partial call site
        (6, 3),     // protected range too large
        (7, 3),     // landing pad just past end
        (8, 24),    // action beyond table
        (11, 0x7f), // negative filter
        (11, 4),    // type overlaps call-site table
        (12, 0x7f), // cycle back to itself
        (16, 1),    // unrelocated nonzero type
    ] {
        let mut bad = bytes;
        bad[pos] = value;
        assert!(check(&bad, field).is_err(), "{pos}");
    }
    assert!(check(&bytes, Rela { offset: 12, ..field }).is_err());
    assert!(check(&bytes, Rela { kind: 2, ..field }).is_err());
}

#[test]
#[cfg(not(kani))]
fn a_cold_cleanup_starts_after_the_previous_call_sites() {
    let data = [0xff, 0xff, 1, 4, 1, 2, 4, 0, 0xff, 0xff, 1, 4, 0, 2, 0, 0];
    assert_eq!(cleanup(&data, 0).unwrap(), &data[..8]);
    assert_eq!(cleanup(&data, 8).unwrap(), &data[8..]);
    for offset in [1, 3, 5, 9, 15, 16, usize::MAX] {
        assert!(cleanup(&data, offset).is_err());
    }
    for end in 0..data.len() {
        assert!(cleanup(&data[..end], 8).is_err());
    }
}
