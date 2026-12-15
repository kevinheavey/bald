use crate::discarded;
use crate::object::{Chunk, Object, Reloc, relocations};
use anyhow::{Context, Result, ensure};
use bald_wasm_binary::binary::Reader;
/// Operand shapes on the wire. The kind byte is retained for compact storage,
/// but only a decoded shape determines how much to read and what index to check.
#[derive(Clone, Copy)]
enum Operand {
    Function,
    Function32,
    Function64,
    Data32,
    Data64,
    Type,
    Global,
    Section32,
    Tag,
    Table,
}

impl Operand {
    #[inline(always)]
    fn decode(kind: u8) -> Result<Self> {
        Ok(match kind {
            0..=2 | 12 | 18 | 19 | 24 | 26 => Self::Function,
            8 => Self::Function32,
            22 => Self::Function64,
            3..=5 | 11 | 21 | 23 => Self::Data32,
            14..=17 | 25 | 27 => Self::Data64,
            6 => Self::Type,
            7 | 13 => Self::Global,
            9 => Self::Section32,
            10 => Self::Tag,
            20 => Self::Table,
            _ => anyhow::bail!("unsupported WebAssembly relocation {kind}"),
        })
    }
}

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
    fn read(
        s: &mut Reader<'_>,
        symbols: &[crate::Symbol<'_>],
        types: usize,
        section: u8,
        custom_type_relocs: &mut bool,
    ) -> Result<Self> {
        let kind = s.byte()?;
        let operand = Operand::decode(kind)?;
        let offset = s.u32()? as usize;
        let index = s.u32()? as usize;
        let addend = match operand {
            Operand::Function32 | Operand::Data32 | Operand::Section32 => i64::from(s.i32()?),
            Operand::Function64 | Operand::Data64 => s.i64()?,
            Operand::Function | Operand::Type | Operand::Global | Operand::Tag | Operand::Table => 0,
        };
        let expected = match operand {
            Operand::Type => {
                ensure!(index < types, "invalid relocation type index");
                *custom_type_relocs |= section == 0;
                return Ok(Self { kind, offset, index, addend });
            }
            Operand::Function | Operand::Function32 | Operand::Function64 => 0,
            Operand::Data32 | Operand::Data64 => 1,
            Operand::Global => 2,
            Operand::Section32 => 3,
            Operand::Tag => 4,
            Operand::Table => 5,
        };
        let sym = symbols.get(index).context("invalid relocation symbol index")?;
        ensure!(
            sym.kind == expected || (matches!(operand, Operand::Global) && matches!(sym.kind, 0 | 1)),
            "relocation/symbol kind mismatch"
        );
        Ok(Self { kind, offset, index, addend })
    }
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
    if !decode_relocations::<relocations::Narrow>(object, sections, &relocations)? {
        // A wide addend is rare. Replay from the same input and reset only
        // provisional chunk ranges; no parsed records have been published.
        for chunk in object
            .code
            .iter_mut()
            .chain(&mut object.data)
            .chain(&mut object.defined_globals)
            .chain(object.custom.iter_mut().map(|c| &mut c.chunk))
        {
            chunk.relocs = 0..0;
        }
        let complete = decode_relocations::<relocations::Wide>(object, sections, &relocations)?;
        debug_assert!(complete);
    }
    Ok(())
}

// Keep the relocation loop's live state separate from section/type parsing.
// Large objects spend most parser time here; sharing its register pressure
// with the full object decoder causes repeated spills in optimized builds.
#[inline(never)]
fn decode_relocations<R: relocations::Representation>(
    o: &mut Object<'_>,
    sections: &[u8],
    relocations: &[&[u8]],
) -> Result<bool> {
    let mut custom_by_section = vec![None; sections.len()];
    for (index, custom) in o.custom.iter().enumerate() {
        custom_by_section[custom.section] = Some(index);
    }
    let data_base = o.code.len();
    let global_base = data_base + o.data.len();
    let custom_base = global_base + o.defined_globals.len();
    let mut decoded = Vec::new();
    let mut seen_targets = vec![false; sections.len()];
    let mut disjoint = true;
    let mut extra_runs: Vec<(usize, std::ops::Range<usize>)> = Vec::new();
    for bytes in relocations {
        let mut s = Reader::new(bytes);
        let target = s.u32()? as usize;
        let section = *sections.get(target).context("invalid relocation section index")?;
        let custom = custom_by_section.get(target).copied().flatten();
        if section == 0 && custom.is_none() {
            continue;
        }
        ensure!(matches!(section, 0 | 6 | 10 | 11), "invalid relocation target");
        // The target section is constant for this entire relocation list.
        let (base, chunks): (usize, &mut [Chunk]) = if let Some(index) = custom {
            (custom_base + index, std::slice::from_mut(&mut o.custom[index].chunk))
        } else if section == 6 {
            (global_base, &mut o.defined_globals)
        } else if section == 10 {
            (0, &mut o.code)
        } else {
            (data_base, &mut o.data)
        };
        // A monotonic list proves disjointness while its bounds are hot.
        // Repeated target sections and unordered records keep the general
        // per-chunk check below, including its diagnostic precedence.
        disjoint &= !std::mem::replace(&mut seen_targets[target], true);
        let mut previous_end = 0;
        let mut last_chunk: Option<(usize, usize, usize)> = None;
        let count = s.u32()? as usize;
        // Every record needs at least kind, offset and index bytes. Do not
        // let an unchecked declared count request an enormous allocation.
        decoded.reserve(count.min((s.bytes.len() - s.pos) / 3));
        for _ in 0..count {
            let ValidatedOperand { kind, offset, index, addend } =
                ValidatedOperand::read(&mut s, &o.symbols, o.type_info.len(), section, &mut o.custom_type_relocs)?;
            let width = Reloc::width_for(kind);
            let end = offset.checked_add(width).context("relocation offset overflow")?;
            disjoint &= previous_end <= offset;
            previous_end = end;
            // Relocations usually cluster within a function or segment.
            // Reuse its checked range or the adjacent chunk's range before
            // binary search. Compiler output commonly advances one body
            // at a time; arbitrary order and skipped bodies still work.
            let chunk = match last_chunk {
                Some((index, start, limit)) if start <= offset && end <= limit => index,
                previous => {
                    let chunk = previous
                        .filter(|_| section == 10)
                        .and_then(|(index, _, _)| {
                            let next = index + 1;
                            let c = chunks.get(next)?;
                            (c.start as usize <= offset && end <= c.start as usize + c.bytes.len()).then_some(next)
                        })
                        .or_else(|| {
                            chunks
                                .partition_point(|c| c.start as usize <= offset)
                                .checked_sub(1)
                                .filter(|&index| end <= chunks[index].start as usize + chunks[index].bytes.len())
                        })
                        .context("relocation outside function/data body")?;
                    let c = &chunks[chunk];
                    last_chunk = Some((chunk, c.start as usize, c.start as usize + c.bytes.len()));
                    chunk
                }
            };
            let c = &mut chunks[chunk];
            // Alignment uses at most six bits, even for memory64. Retain
            // this classification in the same byte for later layout scans.
            if matches!(kind, 1 | 2 | 7 | 12 | 13 | 18 | 19 | 24) {
                c.alignment_and_flags.require_table_or_got();
            }
            let offset = offset - c.start as usize;
            // A valid ref.func operand is relocated just after opcode 0xd2.
            // Classify it while its field is hot, avoiding another code scan
            // for ordinary objects that only make direct calls.
            if section == 10 && kind == 0 && offset != 0 && c.bytes[offset - 1] == 0xd2 {
                o.code_ref_funcs = true;
            }
            if width == 5 || width == 10 {
                let field = &c.bytes[offset..offset + width];
                ensure!(
                    field[..width - 1].iter().all(|b| b & 128 != 0) && field[width - 1] & 128 == 0,
                    "relocation requires padded LEB128"
                );
            }
            let position = decoded.len();
            if c.relocs.is_empty() {
                c.relocs = position..position + 1;
            } else if c.relocs.end == position {
                c.relocs.end += 1;
            } else if let Some((key, range)) = extra_runs.last_mut()
                && *key == base + chunk
                && range.end == position
            {
                range.end += 1;
            } else {
                extra_runs.push((base + chunk, position..position + 1));
            }
            // Both section-relative positions are ULEB32; the checked
            // containing range above proves start <= offset. Their
            // difference therefore retains the encoded u32 domain.
            let Some(record) = R::encode(kind, offset as u32, index as u32, addend) else {
                return Ok(false);
            };
            decoded.push(record);
        }
        s.finish()?;
    }
    // Ordinary chunks already have ranges into the final allocation.
    // Only inputs that revisit a chunk need regrouping. Sort runs, rather
    // than individual relocations, preserving original per-chunk order.
    if !extra_runs.is_empty() {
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
        runs.extend(extra_runs);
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
        debug_assert_eq!(position, decoded.len());
        let mut regrouped = Vec::with_capacity(decoded.len());
        for range in ordered_ranges {
            regrouped.extend_from_slice(&decoded[range]);
        }
        decoded = regrouped;
    }
    o.relocations = R::finish(decoded);
    if disjoint {
        return Ok(true);
    }
    // Preserve input relocation order, but validate overlap in offset
    // order. Large C++ debug sections can have thousands of relocations;
    // rescanning every earlier relocation for each one is quadratic.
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
    Ok(true)
}

#[test]
fn all_operand_classes_preserve_addend_and_target_error_order() {
    for kind in 28..=255u8 {
        assert!(Operand::decode(kind).is_err());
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
