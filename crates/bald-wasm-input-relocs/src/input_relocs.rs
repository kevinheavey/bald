use crate::discarded;
use crate::object::{Chunk, Custom, Object, Reloc, relocations};
use anyhow::{Context, Result, bail, ensure};
use bald_wasm_binary::binary::Reader;
use bald_wasm_reloc_field::{Addend, Operand};

/// A complete wire operand, validated against the owning target namespace.
/// Never stored in a chunk or the compact relocation array.
struct ValidatedOperand {
    kind: u8,
    offset: usize,
    index: usize,
    addend: i64,
}

impl ValidatedOperand {
    #[inline(always)]
    fn read(s: &mut Reader<'_>, symbols: &[crate::Symbol<'_>], types: usize) -> Result<Self> {
        let kind = s.byte()?;
        let operand = Operand::decode(kind).with_context(|| format!("unsupported WebAssembly relocation {kind}"))?;
        let offset = s.u32()? as usize;
        let index = s.u32()? as usize;
        let addend = read_addend(s, operand)?;
        check_target(operand, index, symbols, types)?;
        Ok(Self { kind, offset, index, addend })
    }
}

#[inline(always)]
fn read_addend(s: &mut Reader<'_>, operand: Operand) -> Result<i64> {
    match operand.addend() {
        Addend::Bits32 => Ok(i64::from(s.i32()?)),
        Addend::Bits64 => s.i64(),
        Addend::Absent => Ok(0),
    }
}

#[inline(always)]
fn check_target(operand: Operand, index: usize, symbols: &[crate::Symbol<'_>], types: usize) -> Result<()> {
    if operand == Operand::Type {
        ensure!(index < types, "invalid relocation type index");
    } else {
        let sym = symbols.get(index).context("invalid relocation symbol index")?;
        ensure!(operand.accepts(sym.kind), "relocation/symbol kind mismatch");
    }
    Ok(())
}

pub fn parse_relocations(
    object: &mut Object<'_>,
    sections: &[u8],
    mut relocations: Vec<&[u8]>,
    strip_debug: bool,
) -> Result<()> {
    object.code_ref_funcs = false;
    object.custom_type_relocs = false;
    if strip_debug {
        discarded::filter(object, sections.len(), &mut relocations);
    }
    read_relocations(object, sections, &relocations)
}

fn read_relocations(object: &mut Object<'_>, sections: &[u8], relocations: &[&[u8]]) -> Result<()> {
    if decode_relocations::<relocations::Narrow>(object, sections, relocations)? {
        Ok(())
    } else {
        replay(object, sections, relocations)
    }
}

/// Read the relocations again after an addend that a compact record cannot
/// hold, which is rare. No records have been published, so only the
/// provisional ranges of the chunks go.
#[cold]
fn replay(object: &mut Object<'_>, sections: &[u8], relocations: &[&[u8]]) -> Result<()> {
    forget(&mut object.code);
    forget(&mut object.data);
    forget(&mut object.defined_globals);
    for custom in &mut object.custom {
        custom.chunk.relocs = 0..0;
    }
    let complete = decode_relocations::<relocations::Wide>(object, sections, relocations)?;
    debug_assert!(complete);
    Ok(())
}

fn forget(chunks: &mut [Chunk<'_>]) {
    for chunk in chunks {
        chunk.relocs = 0..0;
    }
}

#[inline(never)]
fn decode_relocations<R: relocations::Representation>(
    o: &mut Object<'_>,
    sections: &[u8],
    relocations: &[&[u8]],
) -> Result<bool> {
    let customs = customs_by_section(&o.custom, sections.len());
    let mut out = Decoded::default();
    let mut seen_targets = vec![false; sections.len()];
    for bytes in relocations {
        if !decode_list::<R>(o, sections, &customs, bytes, &mut seen_targets, &mut out)? {
            return Ok(false);
        }
    }
    o.code_ref_funcs |= out.code_ref_funcs;
    o.custom_type_relocs |= out.custom_type_relocs;
    if !out.extra_runs.is_empty() || out.overlap {
        settle::<R>(o, &mut out)?;
        return Ok(true);
    }
    o.relocations = R::finish(out.records);
    Ok(true)
}

/// Relocations that are not in the order of their chunks and offsets.
#[cold]
fn settle<R: relocations::Representation>(o: &mut Object<'_>, out: &mut Decoded<R::Record>) -> Result<()> {
    if !out.extra_runs.is_empty() {
        regroup(o, out);
    }
    o.relocations = R::finish(std::mem::take(&mut out.records));
    if out.overlap { check_overlaps(o) } else { Ok(()) }
}

/// The number of the custom section that each section is, if it is kept.
fn customs_by_section(customs: &[Custom<'_>], sections: usize) -> Vec<Option<usize>> {
    let mut found = vec![None; sections];
    for (index, custom) in customs.iter().enumerate() {
        found[custom.section] = Some(index);
    }
    found
}

/// Read one relocation section. Returns false if a record does not fit the
/// representation.
fn decode_list<R: relocations::Representation>(
    o: &mut Object<'_>,
    sections: &[u8],
    customs: &[Option<usize>],
    bytes: &[u8],
    seen_targets: &mut [bool],
    out: &mut Decoded<R::Record>,
) -> Result<bool> {
    let mut s = Reader::new(bytes);
    let target = s.u32()? as usize;
    let section = *sections.get(target).context("invalid relocation section index")?;
    // A monotonic list proves disjointness while its bounds are hot.
    // Repeated target sections and unordered records keep the general
    // per-chunk check, including its diagnostic precedence.
    out.overlap |= std::mem::replace(&mut seen_targets[target], true);
    // Chunks are numbered in this order.
    let data_base = o.code.len();
    let global_base = data_base + o.data.len();
    let custom_base = global_base + o.defined_globals.len();
    let types = o.type_info.len();
    let complete = match section {
        10 => decode_section::<R>(&mut s, &o.symbols, types, section, 0, &mut o.code, out)?,
        11 => decode_section::<R>(&mut s, &o.symbols, types, section, data_base, &mut o.data, out)?,
        6 => decode_section::<R>(&mut s, &o.symbols, types, section, global_base, &mut o.defined_globals, out)?,
        0 => {
            let Some(index) = customs[target] else {
                // "linking", "producers" and the like are rebuilt, not
                // relocated: these relocations were meant for another section.
                ensure!(s.u32()? == 0, "relocations against a metadata section");
                return Ok(true);
            };
            let chunk = std::slice::from_mut(&mut o.custom[index].chunk);
            decode_section::<R>(&mut s, &o.symbols, types, section, custom_base + index, chunk, out)?
        }
        _ => bail!("invalid relocation target"),
    };
    if complete {
        s.finish()?;
    }
    Ok(complete)
}

/// Ordinary chunks already have ranges into the final allocation. Only inputs
/// that revisit a chunk need regrouping. Sort runs, rather than individual
/// relocations, preserving original per-chunk order.
fn regroup<T: Clone>(o: &mut Object<'_>, out: &mut Decoded<T>) {
    let mut runs: Vec<_> = o
        .code
        .iter()
        .chain(&o.data)
        .chain(&o.defined_globals)
        .chain(o.custom.iter().map(|custom| &custom.chunk))
        .enumerate()
        .filter(|(_, chunk)| !chunk.relocs.is_empty())
        .map(|(index, chunk)| (index, chunk.relocs.clone()))
        .collect();
    runs.append(&mut out.extra_runs);
    runs.sort_by_key(|(index, _)| *index);
    let mut ordered_ranges = Vec::with_capacity(runs.len());
    let mut position = 0;
    let mut runs = runs.into_iter().peekable();
    for (index, chunk) in o
        .code
        .iter_mut()
        .chain(&mut o.data)
        .chain(&mut o.defined_globals)
        .chain(o.custom.iter_mut().map(|custom| &mut custom.chunk))
        .enumerate()
    {
        let start = position;
        while runs.peek().is_some_and(|(key, _)| *key == index) {
            let (_, range) = runs.next().unwrap();
            position += range.len();
            ordered_ranges.push(range);
        }
        chunk.relocs = start..position;
    }
    debug_assert!(runs.next().is_none());
    debug_assert_eq!(position, out.records.len());
    let mut regrouped = Vec::with_capacity(out.records.len());
    for range in ordered_ranges {
        regrouped.extend_from_slice(&out.records[range]);
    }
    out.records = regrouped;
}

/// Preserve input relocation order, but validate overlap in offset order.
/// Large C++ debug sections can have thousands of relocations; rescanning
/// every earlier relocation for each one is quadratic.
fn check_overlaps(o: &Object<'_>) -> Result<()> {
    for chunk in
        o.code.iter().chain(&o.data).chain(&o.defined_globals).chain(o.custom.iter().map(|custom| &custom.chunk))
    {
        // Compiler-produced relocations are normally already ordered.
        // Prove disjointness directly without allocating/sorting a second
        // range list; unordered inputs still take the general path below.
        let mut previous_end = 0;
        if o.relocs(chunk).into_iter().all(|rel| {
            let disjoint = previous_end <= rel.offset;
            previous_end = rel.offset + rel.width();
            disjoint
        }) {
            continue;
        }
        let mut ranges: Vec<_> =
            o.relocs(chunk).iter().map(|reloc| (reloc.offset, reloc.offset + reloc.width())).collect();
        ranges.sort_unstable();
        ensure!(ranges.windows(2).all(|pair| pair[0].1 <= pair[1].0), "overlapping relocations");
    }
    Ok(())
}

/// What the relocation sections read so far say.
struct Decoded<T> {
    records: Vec<T>,
    /// Fields could overlap: they are not in the order of their offsets.
    overlap: bool,
    /// More runs of records, for chunks that have others already.
    extra_runs: Vec<(usize, std::ops::Range<usize>)>,
    code_ref_funcs: bool,
    custom_type_relocs: bool,
}
impl<T> Default for Decoded<T> {
    fn default() -> Self {
        Self {
            records: Vec::new(),
            overlap: false,
            extra_runs: Vec::new(),
            code_ref_funcs: false,
            custom_type_relocs: false,
        }
    }
}

/// Read the relocations of one section, whose items are `chunks`. The first
/// has number `base` among all chunks of the object. Returns false if a
/// record does not fit the representation.
// Keep the loop's live state separate from section/type parsing. Large
// objects spend most parser time here; sharing its register pressure with
// the full object decoder causes repeated spills in optimized builds.
#[inline(never)]
fn decode_section<R: relocations::Representation>(
    s: &mut Reader<'_>,
    symbols: &[crate::Symbol<'_>],
    types: usize,
    section: u8,
    base: usize,
    chunks: &mut [Chunk<'_>],
    out: &mut Decoded<R::Record>,
) -> Result<bool> {
    let count = s.u32()? as usize;
    // Every record needs at least kind, offset and index bytes. Do not
    // let an unchecked declared count request an enormous allocation.
    out.records.reserve(count.min((s.bytes.len() - s.pos) / 3));
    let mut previous_end = 0;
    // An empty range that holds no field, as chunks begin after a count.
    let mut home = Home { index: usize::MAX, start: 1, end: 0 };
    for _ in 0..count {
        let ValidatedOperand { kind, offset, index, addend } = ValidatedOperand::read(s, symbols, types)?;
        // R_WASM_TYPE_INDEX_LEB
        out.custom_type_relocs |= section == 0 && kind == 6;
        let width = Reloc::width_for(kind);
        let end = offset.checked_add(width).context("relocation offset overflow")?;
        out.overlap |= offset < previous_end;
        previous_end = end;
        home = home.or_find(chunks, section == 10, offset, end).context("relocation outside function/data body")?;
        let position = out.records.len();
        let offset = offset - home.start;
        let field = add_field(&mut chunks[home.index], section == 10, kind, offset, width, position)?;
        out.code_ref_funcs |= field.ref_func;
        if field.apart {
            extend_runs(&mut out.extra_runs, base + home.index, position);
        }
        // Both section-relative positions are ULEB32; the checked
        // containing range above proves start <= offset. Their
        // difference therefore retains the encoded u32 domain.
        let Some(record) = R::encode(kind, offset as u32, index as u32, addend) else {
            return Ok(false);
        };
        out.records.push(record);
    }
    Ok(true)
}

/// What a field says beyond its record.
struct Field {
    /// It is the operand of a `ref.func` instruction.
    ref_func: bool,
    /// The chunk has a run of records already, which ended before this one.
    apart: bool,
}

/// Give a chunk the field at `offset` in it, whose record has number
/// `position` among those of the object.
#[inline(always)]
fn add_field(c: &mut Chunk<'_>, code: bool, kind: u8, offset: usize, width: usize, position: usize) -> Result<Field> {
    // Alignment uses at most six bits, even for memory64. Retain
    // this classification in the same byte for later layout scans.
    if matches!(kind, 1 | 2 | 7 | 12 | 13 | 18 | 19 | 24) {
        c.alignment_and_flags.require_table_or_got();
    }
    // A valid ref.func operand is relocated just after opcode 0xd2.
    // Classify it while its field is hot, avoiding another code scan
    // for ordinary objects that only make direct calls.
    let ref_func = code && kind == 0 && offset != 0 && c.bytes[offset - 1] == 0xd2;
    ensure!(padded(c.bytes, offset, width), "relocation requires padded LEB128");
    let mut apart = false;
    if c.relocs.is_empty() {
        c.relocs = position..position + 1;
    } else if c.relocs.end == position {
        c.relocs.end = position + 1;
    } else {
        apart = true;
    }
    Ok(Field { ref_func, apart })
}

/// A chunk and its range in the contents of its section.
#[derive(Clone, Copy)]
struct Home {
    index: usize,
    start: usize,
    end: usize,
}
impl Home {
    #[inline(always)]
    fn of(chunks: &[Chunk<'_>], index: usize) -> Self {
        let c = &chunks[index];
        Self { index, start: c.start as usize, end: c.start as usize + c.bytes.len() }
    }
    #[inline(always)]
    fn holds(self, offset: usize, end: usize) -> bool {
        self.start <= offset && end <= self.end
    }
    /// The chunk that holds a field, which is often the same as before.
    #[inline(always)]
    fn or_find(self, chunks: &[Chunk<'_>], code: bool, offset: usize, end: usize) -> Option<Self> {
        if self.holds(offset, end) { Some(self) } else { Self::find(chunks, self.index, code, offset, end) }
    }
    /// The chunk that holds a field.
    // Relocations usually cluster within a function or segment, and the
    // caller reuses its checked range. Compiler output commonly advances
    // one body at a time, so try the one after `last` before a binary
    // search. Arbitrary order and skipped bodies still work.
    #[inline(always)]
    fn find(chunks: &[Chunk<'_>], last: usize, code: bool, offset: usize, end: usize) -> Option<Self> {
        let next = last.wrapping_add(1);
        if code && next < chunks.len() {
            let home = Self::of(chunks, next);
            if home.holds(offset, end) {
                return Some(home);
            }
        }
        Self::search(chunks, offset, end)
    }
    #[inline(always)]
    fn search(chunks: &[Chunk<'_>], offset: usize, end: usize) -> Option<Self> {
        let after = chunks.partition_point(|c| c.start as usize <= offset);
        if after == 0 {
            return None;
        }
        let home = Self::of(chunks, after - 1);
        home.holds(offset, end).then_some(home)
    }
}

/// Whether a field that holds a LEB128 number has the longest spelling. Its
/// width tells the kind of field.
#[inline(always)]
fn padded(bytes: &[u8], offset: usize, width: usize) -> bool {
    if width != 5 && width != 10 {
        return true;
    }
    let field = &bytes[offset..offset + width];
    field[..width - 1].iter().all(|b| b & 128 != 0) && field[width - 1] & 128 == 0
}

/// Note a record for a chunk whose first run has ended.
#[cold]
fn extend_runs(runs: &mut Vec<(usize, std::ops::Range<usize>)>, chunk: usize, position: usize) {
    if let Some((key, range)) = runs.last_mut()
        && *key == chunk
        && range.end == position
    {
        range.end += 1;
    } else {
        runs.push((chunk, position..position + 1));
    }
}

#[test]
fn all_operand_classes_preserve_addend_and_target_error_order() {
    for kind in 28..=255u8 {
        assert!(Operand::decode(kind).is_none());
    }
    for kind in 0..=27u8 {
        let mut record = vec![0, 1, kind, 0, 0];
        let parse = |bytes: &[u8], symbol| {
            let mut object = Object::default();
            if let Some(kind) = symbol {
                object.symbols.push(crate::Symbol {
                    kind,
                    flags: 0,
                    index: 0,
                    offset: 0,
                    size: 0,
                    alignment: 0,
                    name: "s",
                });
            }
            parse_relocations(&mut object, &[10], vec![bytes], false).unwrap_err().to_string()
        };
        if matches!(kind, 3..=5 | 8 | 9 | 11 | 14..=17 | 21..=23 | 25 | 27) {
            assert!(!parse(&record, None).contains("index"));
            record.push(0);
        }
        if kind == 6 {
            assert_eq!(parse(&record, None), "invalid relocation type index");
            continue;
        }
        assert_eq!(parse(&record, None), "invalid relocation symbol index");
        for symbol in 0..=5 {
            let valid = match symbol {
                0 => matches!(kind, 0..=2 | 7 | 8 | 12 | 13 | 18 | 19 | 22 | 24 | 26),
                1 => matches!(kind, 3..=5 | 7 | 11 | 13..=17 | 21 | 23 | 25 | 27),
                2 => matches!(kind, 7 | 13),
                3 => kind == 9,
                4 => kind == 10,
                _ => kind == 20,
            };
            let expected =
                if valid { "relocation outside function/data body" } else { "relocation/symbol kind mismatch" };
            assert_eq!(parse(&record, Some(symbol)), expected, "kind {kind}, symbol {symbol}");
        }
    }
}
