//! Translation of GCC/Clang x86-64 C cleanup and C++ exception references. For these
//! encodings the LSDA is ordinary read-only data. Only its type slots can
//! be relocated. The enclosing field checker verifies their exact targets
//! and all other bytes against the original contribution.
#![forbid(unsafe_code)]
use bald_validate_elf::{Elf, Rela};
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, &'static str>;

// A single input section can contain consecutive records for different
// functions or hot and cold ranges. Keep the range and encoding of the
// owning FDE for each distinct start offset.
pub struct Tables<'a> {
    obj: &'a Elf<'a>,
    relas: Vec<&'a Rela>,
    entries: BTreeMap<usize, BTreeMap<usize, Record>>,
}
struct Record {
    rust: bool,
    c_cleanup: bool,
    indirect: bool,
    range: u32,
}

impl<'a> Tables<'a> {
    /// Build one ordered index for this object's personality cells,
    /// type references and table records. Preserve duplicate offsets so
    /// each checker can require exactly the expected multiplicity.
    pub fn new(obj: &'a Elf<'a>) -> Self {
        let mut relas: Vec<_> = obj.relas.iter().collect();
        relas.sort_unstable_by_key(|r| (r.section, r.offset));
        Self { obj, relas, entries: BTreeMap::new() }
    }

    fn fields(&self, section: usize) -> &[&'a Rela] {
        let start = self.relas.partition_point(|r| r.section < section);
        let end = self.relas.partition_point(|r| r.section <= section);
        &self.relas[start..end]
    }

    // An internal-linkage type can use a section relocation. Require
    // an exact, whole-section local typeinfo object at the same address.
    fn type_name(&self, r: &Rela) -> Result<&'a [u8]> {
        let sym = self.obj.symbols.get(r.symbol).ok_or("missing type symbol")?;
        if (sym.bind, sym.kind, sym.value) != (0, 3, 0) {
            return Ok(sym.name);
        }
        let section = self.obj.sections.get(sym.section).ok_or("missing local type section")?;
        let name = section.name.strip_prefix(b".data.rel.ro.").ok_or("expected local type in relro")?;
        let mut matches = self.obj.symbols.iter().filter(|s| s.section == sym.section && s.name == name);
        if !name.starts_with(b"_ZTI")
            || section.kind != 1
            || section.flags != 3
            || section.size == 0
            || !matches.next().is_some_and(|s| (s.bind, s.kind, s.vis, s.value, s.size) == (0, 1, 0, 0, section.size))
            || matches.next().is_some()
        {
            return Err("unproved local type object");
        }
        Ok(name)
    }

    // An indirect encoding points at a relocated, pointer-sized cell. GCC
    // uses a hidden weak COMDAT. Clang also uses local cells for type info.
    pub fn target(&self, field: &Rela, indirect: bool) -> Result<&'a [u8]> {
        let obj = self.obj;
        let symbol = obj.symbols.get(field.symbol).ok_or("missing exception reference")?;
        // Clang places indirect type pointers alongside ordinary .data.
        // Prove the field's own cell here. Ordinary placement, byte and
        // field checks still cover the whole input contribution.
        if indirect
            && (symbol.bind, symbol.kind, symbol.value) == (0, 3, 0)
            && let Some(s) = obj.sections.get(symbol.section)
            && s.name == b".data"
            && s.size > 8
        {
            let at = usize::try_from(field.addend).map_err(|_| "negative type pointer")?;
            let end = at.checked_add(8).ok_or("type pointer overflow")?;
            if s.flags != 3
                || s.kind != 1
                || s.align < 8
                || s.size != s.data.len() as u64
                || !at.is_multiple_of(8)
                || s.data.get(at..end) != Some(&[0; 8])
            {
                return Err("unsupported indirect type array");
            }
            // No other supported x86-64 field (at most eight bytes)
            // can touch this pointer, even at a duplicate offset.
            let fields = self.fields(symbol.section);
            let first = fields.partition_point(|r| r.offset.saturating_add(8) <= at as u64);
            let last = fields.partition_point(|r| r.offset < end as u64);
            let [r] = &fields[first..last] else { return Err("missing or overlapping type relocation") };
            if (r.offset, r.kind, r.addend) != (at as u64, 1, 0) {
                return Err("wrong indirect type relocation");
            }
            return self.type_name(r);
        }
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
        let mut fields = self.fields(symbol.section).iter();
        let r = fields.next().ok_or("missing indirect reference relocation")?;
        let target = self.type_name(r)?;
        if fields.next().is_some()
            || (r.offset, r.kind, r.addend) != (0, 1, 0)
            || named && symbol.name.strip_prefix(b"DW.ref.") != Some(target)
        {
            return Err("wrong indirect reference relocation");
        }
        Ok(target)
    }

    /// Inspect a CIE personality and FDE table relocation. Returns the
    /// section index used to derive the relocated LSDA address.
    pub fn add(&mut self, personality: &Rela, table: &Rela, indirect: bool, range: u32) -> Result<usize> {
        let obj = self.obj;
        let symbol = obj.symbols.get(personality.symbol).ok_or("missing personality")?;
        let handler = self.target(personality, indirect)?;
        if !matches!(handler, b"__gxx_personality_v0" | b"__gcc_personality_v0" | b"rust_eh_personality")
            || symbol.bind == 0
        {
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
        let offset = usize::try_from(table.addend).map_err(|_| "invalid LSDA offset")?;
        let record = Record {
            rust: handler == b"rust_eh_personality",
            c_cleanup: handler == b"__gcc_personality_v0",
            indirect,
            range,
        };
        if offset >= section.data.len() || self.entries.entry(index).or_default().insert(offset, record).is_some() {
            return Err("invalid or duplicate LSDA offset");
        }
        Ok(index)
    }

    /// Require every referenced section to be partitioned into complete
    /// records. The inner length and type offsets must agree with the outer
    /// FDE boundaries. Relocation offsets are relative to the whole section.
    pub fn finish(self) -> Result<()> {
        let obj = self.obj;
        for (&index, records) in &self.entries {
            let data = obj.sections.get(index).ok_or("missing LSDA section")?.data;
            let mut end = data.len();
            let mut remaining = self.fields(index);
            if remaining.last().is_some_and(|r| r.offset >= end as u64) {
                return Err("incomplete LSDA coverage");
            }
            for (&start, record) in records.iter().rev() {
                let bytes = data.get(start..end).ok_or("invalid LSDA bounds")?;
                if record.c_cleanup && !bytes.starts_with(&[0xff, 0xff]) {
                    return Err("unexpected type table in C cleanup");
                }
                let mut fields = Vec::new();
                // Walk backward with the records. The remaining fields
                // all precede end, including for shared LSDA sections.
                let split = remaining.partition_point(|r| r.offset < start as u64);
                for &r in &remaining[split..] {
                    if !self.target(r, record.indirect)?.starts_with(b"_ZTI") {
                        return Err("expected C++ type information");
                    }
                    fields.push(Rela { offset: r.offset - start as u64, ..*r });
                }
                remaining = &remaining[..split];
                if record.rust && (!fields.is_empty() || !record.indirect) {
                    return Err("unsupported Rust LSDA reference");
                }
                let aligned = obj.sections[index].align >= 4 && start.is_multiple_of(4);
                check_record(bytes, fields.iter(), record.range, record.indirect, record.rust, aligned)?;
                end = start;
            }
            if end != 0 || !remaining.is_empty() {
                return Err("incomplete LSDA coverage");
            }
        }
        Ok(())
    }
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

    // DW_EH_PE_udata2/4/8 and DW_EH_PE_uleb128. The action
    // index following three encoded fields is always a ULEB128.
    fn offset(&mut self, encoding: u8) -> Result<usize> {
        if encoding == 1 {
            return self.unsigned();
        }
        let mut bytes = [0; 8];
        for byte in &mut bytes[..1 << (encoding - 1)] {
            *byte = self.byte()?;
        }
        usize::try_from(u64::from_le_bytes(bytes)).map_err(|_| "LSDA offset overflow")
    }

    fn end(&mut self) -> Result<usize> {
        self.unsigned()?.checked_add(self.at).filter(|v| *v <= self.bytes.len()).ok_or("truncated LSDA table")
    }
}

// One function per LSDA. Omitted LPStart means that a
// landing pad and every protected interval are offsets from the FDE PC.
fn check_record<'a>(
    bytes: &[u8],
    relocs: impl Iterator<Item = &'a Rela>,
    range: u32,
    indirect: bool,
    rust: bool,
    aligned: bool,
) -> Result<()> {
    let mut input = Reader { bytes, at: 0 };
    if input.byte()? != 0xff {
        return Err("explicit LSDA landing pad base");
    }
    let encoding = input.byte()?;
    let (base, width, relocation) = match (encoding, indirect) {
        (0xff, _) => (None, 4, 0),
        (0x9b, true) => (Some(input.end()?), 4, 2),
        (3, false) => (Some(input.end()?), 4, 10),
        (0 | 4, false) => (Some(input.end()?), 8, 1),
        _ => return Err("unknown LSDA type encoding"),
    };
    let encoding = input.byte()?;
    if !(1..=4).contains(&encoding) {
        return Err("unsupported LSDA call-site encoding");
    }
    let actions = input.end()?;
    let mut end = 0;
    // A filter of -1 names the exception specification beginning at
    // the type table base. GCC and Clang encode a zero-terminated list
    // of type indices here. Rust emits only the empty specification.
    let extent = base.unwrap_or(actions);
    let specification = base.is_some() && bytes.len() > extent;
    let mut types = BTreeSet::new();
    let mut tail = Reader { bytes, at: extent };
    if specification {
        loop {
            let index = tail.unsigned()?;
            if index == 0 {
                break;
            }
            if rust {
                return Err("nonempty Rust exception specification");
            }
            let slot =
                index.checked_mul(width).and_then(|n| extent.checked_sub(n)).ok_or("invalid specification type")?;
            types.insert(slot);
        }
    }
    // GCC leaves the final specification unpadded. Clang and rustc
    // round up to four bytes, including for cleanup-only records.
    let size = if rust || aligned && (base.is_none() || specification) && bytes.len().is_multiple_of(4) {
        tail.at.next_multiple_of(4)
    } else {
        tail.at
    };
    if size != bytes.len() || actions > extent || bytes[tail.at..].iter().any(|&b| b != 0) {
        return Err("LSDA extent disagrees with FDE boundary");
    }
    let mut pending = BTreeSet::new();
    while input.at < actions {
        let start = input.offset(encoding)?;
        let length = input.offset(encoding)?;
        let landing = input.offset(encoding)?;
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
            pending.insert(actions.checked_add(action - 1).ok_or("LSDA action overflow")?);
        }
    }
    if input.at != actions {
        return Err("partial LSDA call site");
    }
    // GCC can duplicate the action table on the split cold path even
    // when it is only referenced from the hot path. Decode complete
    // records sequentially, including those unused type slots. The
    // displacement to another action is relative to the second SLEB.
    let mut links = BTreeMap::new();
    let mut slots = types.clone();
    let mut limit = slots.first().copied().unwrap_or(extent);
    if actions > limit {
        return Err("specification type overlaps call sites");
    }
    let mut used_specification = false;
    while input.at < limit {
        let pos = input.at;
        if limit - pos < width && bytes[pos..limit].iter().all(|&b| b == 0) && !pending.contains(&pos) {
            break; // alignment before the first type slot
        }
        let filter = match input.leb(true)? {
            -1 if specification => {
                used_specification = true;
                0
            }
            n => usize::try_from(n).map_err(|_| "negative LSDA exception specification")?,
        };
        if filter != 0 {
            let slot = filter
                .checked_mul(width)
                .and_then(|delta| base?.checked_sub(delta))
                .ok_or("invalid LSDA type index")?;
            slots.insert(slot);
            limit = limit.min(slot);
        }
        let next = input.at;
        let delta = isize::try_from(input.leb(true)?).map_err(|_| "LSDA action displacement overflow")?;
        if input.at > limit {
            return Err("LSDA action overlaps type table");
        }
        let target =
            if delta == 0 { None } else { Some(next.checked_add_signed(delta).ok_or("LSDA action overflow")?) };
        links.insert(pos, target);
        pending.remove(&pos);
    }
    if used_specification != specification {
        return Err("unreferenced exception specification");
    }
    if !pending.is_empty() {
        return Err("call site references a missing action");
    }
    // Follow every chain at most once. A jump into an operand cannot
    // masquerade as an independently decodable action.
    let mut complete = BTreeSet::new();
    for &pos in links.keys() {
        let mut path = BTreeSet::new();
        let mut next = Some(pos);
        while let Some(at) = next {
            if complete.contains(&at) {
                break;
            }
            if !path.insert(at) {
                return Err("cyclic action chain");
            }
            next = *links.get(&at).ok_or("not an action boundary")?;
        }
        complete.extend(path);
    }
    for field in relocs {
        let at = usize::try_from(field.offset).map_err(|_| "LSDA relocation offset")?;
        if field.kind != relocation || !slots.remove(&at) {
            return Err("relocation outside LSDA type table");
        }
    }
    for at in slots {
        if types.contains(&at) {
            return Err("unrelocated exception specification type");
        }
        if bytes[at..at + width].iter().any(|&v| v != 0) {
            return Err("nonzero unrelocated exception type");
        }
    }
    Ok(())
}

#[cfg(all(test, not(kani)))]
fn lsda<'a>(bytes: &[u8], relocs: impl Iterator<Item = &'a Rela>, range: u32, indirect: bool) -> Result<()> {
    check_record(bytes, relocs, range, indirect, false, false)
}

#[test]
#[cfg(not(kani))]
fn rust_empty_exception_specification_is_separate_from_action_padding() {
    let bytes = [0xff, 0x9b, 9, 1, 4, 35, 10, 47, 1, 0x7f, 0, 0, 0, 0, 0, 0];
    let check = |data: &[u8]| check_record(data, std::iter::empty(), 60, true, true, true);
    check(&bytes).unwrap();
    assert!(check(&bytes[..12]).is_err());
    for (pos, value) in [(2, 8), (9, 0x7e), (9, 0), (11, 1), (12, 1), (15, 1)] {
        let mut bad = bytes;
        bad[pos] = value;
        assert!(check(&bad).is_err(), "{pos}");
    }
    check(&[0xff, 0xff, 1, 5, 0, 130, 0, 0, 0, 0, 0, 0]).unwrap();
}

#[test]
#[cfg(not(kani))]
fn exception_specifications_require_a_complete_relocated_type_list() {
    let bytes = [0xff, 3, 17, 1, 4, 4, 5, 14, 1, 0x7f, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0];
    let fields = [12, 16].map(|offset| Rela { section: 0, offset, kind: 10, symbol: 1, addend: 0 });
    let check = |data: &[u8]| check_record(data, fields.iter(), 20, false, false, true);
    check(&bytes).unwrap();
    check(&bytes[..23]).unwrap();
    assert!(check(&bytes[..22]).is_err());
    assert!(lsda(&bytes[..23], fields[..1].iter(), 20, false).is_err());
    for (at, value) in [(9, 0x7e), (9, 0), (21, 3), (21, 9), (23, 1)] {
        let mut wrong = bytes;
        wrong[at] = value;
        assert!(check(&wrong).is_err(), "{at}");
    }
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
    let check = |bytes: &[u8]| lsda(bytes, std::iter::empty(), 5, true);
    check(&data[..8]).unwrap();
    check(&data[8..]).unwrap();
    for offset in 0..=data.len() {
        if offset != 8 {
            assert!(check(&data[..offset]).is_err());
        }
    }
}

#[test]
#[cfg(not(kani))]
fn split_handler_keeps_unused_type_info_on_the_cold_path() {
    let bytes = [0xff, 0x9b, 21, 1, 4, 36, 5, 0, 0, 2, 0, 1, 0x7d, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    let r = Rela { section: 1, offset: 20, kind: 2, symbol: 0, addend: 0 };
    lsda(&bytes, std::iter::once(&r), 51, true).unwrap();
    let mut invalid = bytes;
    invalid[12] = 0x7e; // second byte of an action
    assert!(lsda(&invalid, std::iter::once(&r), 51, true).is_err());
}

#[test]
#[cfg(not(kani))]
fn clang_cleanup_padding_ends_at_the_next_four_byte_boundary() {
    let mut bytes = [0xff, 0xff, 1, 5, 0, 0x80, 1, 0, 0, 0, 0, 0];
    let check = |data: &[u8], aligned| check_record(data, std::iter::empty(), 128, true, false, aligned);
    check(&bytes[..9], false).unwrap();
    check(&bytes, true).unwrap();
    assert!(check(&bytes, false).is_err());
    assert!(check(&bytes[..11], true).is_err());
    bytes[10] = 1;
    assert!(check(&bytes, true).is_err());
}

#[test]
#[cfg(not(kani))]
fn unsorted_fields_and_shared_cells_remain_owned_exactly_once() {
    use bald_validate_elf::{Section, Symbol};
    // Two separately owned 24-byte records with one indirect type slot
    // each. Both point at the same local type-info reference cell.
    let record = [0xff, 0x9b, 21, 1, 4, 36, 5, 0, 0, 2, 0, 1, 0x7d, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    let bytes = record.repeat(2);
    let table = Section {
        name: b".gcc_except_table",
        kind: 1,
        flags: 2,
        addr: 0,
        offset: 0,
        size: 48,
        align: 4,
        entsize: 0,
        link: 0,
        info: 0,
        data: &bytes,
    };
    let cell = Section { name: b".data", flags: 3, size: 8, data: &[0; 8], ..table };
    let local = Symbol { name: b"", bind: 0, kind: 3, vis: 0, section: 1, value: 0, size: 0 };
    let handler =
        Symbol { name: b"DW.ref.__gxx_personality_v0", bind: 2, kind: 1, vis: 2, size: 8, section: 2, ..local };
    let imported = Symbol { name: b"__gxx_personality_v0", bind: 1, kind: 0, section: 0, ..local };
    let slot = Rela { section: 1, offset: 20, kind: 2, symbol: 3, addend: 0 };
    let personality = Rela { section: 2, offset: 0, kind: 1, symbol: 4, addend: 0 };
    let mut obj = Elf {
        kind: 1,
        entry: 0,
        phoff: 0,
        segments: vec![],
        sections: vec![Section { flags: 0, ..table }, table, cell, cell],
        symbols: vec![
            Symbol { section: 0, kind: 0, ..local },
            local,
            handler,
            Symbol { section: 3, ..local },
            imported,
            Symbol { name: b"_ZTIi", ..imported },
        ],
        relas: vec![Rela { offset: 44, ..slot }, personality, slot, Rela { section: 3, symbol: 5, ..personality }],
    };
    let check = |obj: &Elf<'_>| -> Result<()> {
        let mut tables = Tables::new(obj);
        for addend in [0, 24] {
            tables.add(&Rela { symbol: 2, ..slot }, &Rela { symbol: 1, addend, ..slot }, true, 51)?;
        }
        tables.finish()
    };
    check(&obj).unwrap();
    for extra in
        [slot, personality, Rela { offset: 24, ..slot }, Rela { offset: 48, ..slot }, Rela { offset: u64::MAX, ..slot }]
    {
        obj.relas.push(extra);
        assert!(check(&obj).is_err());
        obj.relas.pop();
    }
    // Two independently addressed slots in Clang's packed .data.
    obj.sections[3] = Section { data: &[0; 16], size: 16, align: 8, ..cell };
    let second = Rela { section: 3, symbol: 5, offset: 8, ..personality };
    obj.relas.push(second);
    obj.relas[0].addend = 8;
    check(&obj).unwrap();
    for offset in [-8, 1, 7, 9, 16, i64::MAX] {
        obj.relas[0].addend = offset;
        assert!(check(&obj).is_err());
    }
    obj.relas[0].addend = 8;
    for bad in [
        Rela { offset: 0, ..second },
        Rela { kind: 2, ..second },
        Rela { addend: 1, ..second },
        Rela { symbol: 4, ..second },
    ] {
        obj.relas[4] = bad;
        assert!(check(&obj).is_err());
    }
    obj.relas[4] = second;
    obj.sections[3].data = &[1; 16];
    assert!(check(&obj).is_err());
    obj.sections[3].data = &[0; 16];
    // Both type cells follow unrelated initialized data.
    obj.sections[3].data = &[1, 2, 3, 4, 5, 6, 7, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    obj.sections[3].size = 24;
    obj.relas[0].addend = 16;
    obj.relas[2].addend = 8;
    obj.relas[3].offset = 8;
    obj.relas[4].offset = 16;
    check(&obj).unwrap();
    for offset in [1, 7, 8, 9, 15, 16, 21] {
        obj.relas.push(Rela { offset, ..second });
        assert!(check(&obj).is_err());
        obj.relas.pop();
    }
    obj.relas[2].addend = 0;
    obj.relas[2].symbol = 2;
    assert!(check(&obj).is_err());
    obj.relas[2] = Rela { addend: 8, ..slot };
    obj.sections.push(Section { name: b".data.rel.ro._ZTIlocal", ..cell });
    obj.symbols.push(Symbol { section: 4, ..local });
    obj.symbols.push(Symbol { section: 4, kind: 1, name: b"_ZTIlocal", size: 8, ..local });
    obj.relas[4].symbol = 6;
    check(&obj).unwrap();
    obj.symbols[7].size = 7;
    assert!(check(&obj).is_err());
    obj.symbols[7].size = 8;
    obj.symbols[7].name = b"_ZTIother";
    assert!(check(&obj).is_err());
}

#[test]
#[cfg(not(kani))]
fn fixed_width_sites_bound_every_interval_and_preserve_uleb_actions() {
    for encoding in 2..=4 {
        let width = 1usize << (encoding - 1);
        let mut bytes = vec![0xff, 0xff, encoding, (3 * width + 1) as u8];
        for offset in [251u64, 6, 257] {
            bytes.extend_from_slice(&offset.to_le_bytes()[..width]);
        }
        bytes.push(0);
        let check = |data: &[u8]| lsda(data, std::iter::empty(), 258, false);
        check(&bytes).unwrap();
        for i in 0..bytes.len() {
            assert!(check(&bytes[..i]).is_err());
        }
        for field in 0..3 {
            let mut bad = bytes.clone();
            bad[4 + width * field] += 2;
            assert_eq!(check(&bad), Err("LSDA call site outside FDE or overlapping"));
        }
        bytes[4..4 + width].fill(255);
        assert!(check(&bytes).is_err());
    }
}

#[test]
#[cfg(not(kani))]
fn gcc_large_model_absolute_typeinfo_chain() {
    // g++ -O1 -mcmodel=large -fno-pic. Two handlers, int then long,
    // with a backwards action chain and seven alignment bytes.
    let mut data = [0u8; 40];
    data[..17].copy_from_slice(&[0xff, 0, 37, 1, 8, 11, 2, 22, 3, 47, 2, 0, 0, 2, 0, 1, 0x7d]);
    let fields = [24, 32].map(|offset| Rela { section: 1, offset, kind: 1, symbol: 1, addend: 0 });
    let check = |data: &[u8], fields: &[Rela]| lsda(data, fields.iter(), 60, false);
    check(&data, &fields).unwrap();
    assert!(check(&data, &[fields[0], Rela { kind: 10, ..fields[1] }]).is_err());
    assert!(check(&data, &[fields[0], Rela { offset: 28, ..fields[1] }]).is_err());
    data[1] = 0x13;
    assert_eq!(check(&data, &fields), Err("unknown LSDA type encoding"));
    data[1] = 0;
    data[13] = 6;
    assert_eq!(check(&data, &fields), Err("invalid LSDA type index"));
}
