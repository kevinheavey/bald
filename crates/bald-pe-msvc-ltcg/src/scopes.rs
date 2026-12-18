//! Inlined calls across compilation units use CodeView cross-scope IDs.
//! Resolve the referenced function records and their type dependencies
//! before handing each independent stream to the ordinary PDB merger.
use super::put;
use anyhow::{Context, Result, ensure};
use bald_codeview_types::{FIRST, cstring_end, parse_record, record_iter, records, u16_at, u32_at};
use bald_coff::CoffObject;
use rustc_hash::FxHashMap;

const CROSS: u32 = 0x8000_0000;

#[derive(Default)]
pub(super) struct Module<'a> {
    name: &'a [u8],
    strings: &'a [u8],
    imports: &'a [u8],
    exports: FxHashMap<u32, u32>,
    types: Vec<&'a [u8]>,
}

pub(super) fn subsections(data: &[u8], mut visit: impl FnMut(u32, usize, &[u8]) -> Result<()>) -> Result<()> {
    ensure!(u32_at(data, 0)? == 4, "expected C13 symbols in MSVC LTCG object");
    let mut at = 4;
    while at < data.len() {
        let kind = u32_at(data, at)?;
        let len = u32_at(data, at + 4)? as usize;
        at += 8;
        let end = at.checked_add(len).context("invalid C13 length")?;
        visit(kind, at, data.get(at..end).context("truncated C13 subsection")?)?;
        at = end.next_multiple_of(4);
    }
    Ok(())
}

fn string(bytes: &[u8], offset: usize) -> Result<&[u8]> {
    Ok(&bytes[offset..cstring_end(bytes, offset)? - 1])
}

pub(super) fn modules<'a>(obj: &CoffObject<'a>, groups: &[Vec<usize>]) -> Result<Vec<Module<'a>>> {
    let mut result = Vec::new();
    for group in groups {
        let types = obj.section_data(&obj.sections[group[1]]);
        ensure!(u32_at(types, 0)? == 4, "expected C13 types in MSVC LTCG object");
        let mut module = Module { types: records(&types[4..])?, ..Module::default() };
        let symbols = obj.section_data(&obj.sections[group[0]]);
        // Offsets into this immutable stream stay valid for the entire link.
        subsections(symbols, |kind, base, data| {
            let body = &symbols[base..base + data.len()];
            match kind {
                0xf1 if u16_at(body, 2)? == 0x1101 => module.name = string(body, 8)?,
                0xf3 => module.strings = body,
                0xf7 => module.imports = body,
                0xf8 => {
                    ensure!(body.len().is_multiple_of(8), "truncated cross-scope exports");
                    for pair in body.as_chunks::<8>().0 {
                        module.exports.insert(u32_at(pair, 4)?, u32_at(pair, 0)?);
                    }
                }
                _ => {}
            }
            Ok(())
        })?;
        result.push(module);
    }
    Ok(result)
}

// Copy only the referenced records, retaining their original relative order.
// The worklist handles recursive type graphs without recursive traversal.
fn import(module: &Module<'_>, ids: &[u32], types: &mut Vec<u8>, next: &mut u32) -> Result<Vec<u32>> {
    let mut roots = Vec::new();
    for &id in ids {
        let exported = *module.exports.get(&id).context("missing cross-scope export")?;
        roots.push(exported & !CROSS);
    }
    let mut pending = roots.clone();
    let mut offsets = FxHashMap::default();
    while let Some(id) = pending.pop() {
        if id < FIRST || offsets.contains_key(&id) {
            continue;
        }
        let record = module.types.get((id - FIRST) as usize).context("invalid imported CodeView type")?;
        let mut refs = Vec::new();
        parse_record(record, &mut refs)?;
        for r in &refs {
            pending.push(u32_at(record, r.at as usize)?);
        }
        offsets.insert(id, refs);
    }
    let mut order: Vec<_> = offsets.keys().copied().collect();
    order.sort_unstable();
    let mut mapping = FxHashMap::default();
    for &id in &order {
        mapping.insert(id, *next);
        *next = next.checked_add(1).context("too many imported CodeView types")?;
    }
    for id in order {
        let start = types.len();
        types.extend_from_slice(module.types[(id - FIRST) as usize]);
        for r in &offsets[&id] {
            let at = start + r.at as usize;
            let target = u32_at(types, at)?;
            if target >= FIRST {
                put(types, at, mapping[&target]);
            }
        }
    }
    roots.iter().map(|id| mapping.get(id).copied().context("invalid imported CodeView ID")).collect()
}

fn imports(modules: &[Module<'_>], local: &Module<'_>, types: &mut Vec<u8>) -> Result<Vec<Vec<u32>>> {
    let mut next = FIRST.checked_add(u32::try_from(local.types.len())?).context("too many CodeView types")?;
    let mut result = Vec::new();
    let mut data = local.imports;
    while !data.is_empty() {
        let name = string(local.strings, u32_at(data, 0)? as usize)?;
        let count = u32_at(data, 4)? as usize;
        let mut candidates = modules.iter().filter(|m| m.name.eq_ignore_ascii_case(name));
        let module = candidates.next().context("missing LTCG cross-scope module")?;
        ensure!(candidates.next().is_none(), "ambiguous LTCG cross-scope module");
        data = &data[8..];
        let len = count.checked_mul(4).context("invalid cross-scope count")?;
        let (ids, rest) = data.split_at_checked(len).context("truncated cross-scope imports")?;
        let ids = ids.as_chunks::<4>().0.iter().map(|id| u32_at(id, 0)).collect::<Result<Vec<_>>>()?;
        result.push(import(module, &ids, types, &mut next)?);
        data = rest;
    }
    Ok(result)
}

fn patches(kind: u32, base: usize, data: &[u8], out: &mut Vec<usize>) -> Result<()> {
    if kind == 0xf1 {
        let mut at = base;
        for record in record_iter(data) {
            let record = record?;
            match u16_at(record, 2)? {
                0x1106..=0x1109 | 0x110c | 0x110d | 0x1112 | 0x1113 | 0x112d | 0x113e | 0x1153 | 0x114c | 0x1169 => {
                    u32_at(record, 4)?;
                    out.push(at + 4);
                }
                0x110b | 0x1111 | 0x1171 => {
                    u32_at(record, 8)?;
                    out.push(at + 8);
                }
                0x110f | 0x1110 | 0x1146 | 0x1147 | 0x1155 | 0x1156 => {
                    u32_at(record, 28)?;
                    out.push(at + 28);
                }
                0x1139 | 0x115e | 0x114d | 0x115d => {
                    u32_at(record, 12)?;
                    out.push(at + 12);
                }
                0x115a | 0x115b | 0x1168 => {
                    let count = u32_at(record, 4)? as usize;
                    ensure!(count <= (record.len() - 8) / 4, "truncated inline IDs");
                    out.extend((0..count).map(|i| at + 8 + 4 * i));
                }
                _ => {}
            }
            at += record.len();
        }
    } else if kind == 0xf6 {
        let signature = u32_at(data, 0)?;
        ensure!(signature <= 1, "unknown inlinee line format");
        let mut pos = 4;
        while pos < data.len() {
            ensure!(data.len() - pos >= 12, "truncated inlinee line");
            out.push(base + pos);
            pos += 12;
            if signature == 1 {
                let count = u32_at(data, pos)? as usize;
                pos += 4;
                ensure!(count <= (data.len() - pos) / 4, "truncated inlinee file list");
                pos += 4 * count;
            }
        }
    }
    Ok(())
}

pub(super) fn resolve(modules: &[Module<'_>], i: usize, streams: &mut [Vec<u8>]) -> Result<()> {
    if modules[i].imports.is_empty() {
        return Ok(());
    }
    let scopes = imports(modules, &modules[i], &mut streams[1])?;
    for (index, data) in streams.iter_mut().enumerate() {
        if index == 1 {
            continue;
        }
        let mut sites = Vec::new();
        subsections(data, |kind, base, bytes| patches(kind, base, bytes, &mut sites))?;
        for at in sites {
            let id = u32_at(data, at)?;
            if id & CROSS != 0 {
                let scope = ((id & !CROSS) >> 20) as usize;
                let slot = (id & 0xfffff) as usize;
                let new = scopes.get(scope).and_then(|s| s.get(slot)).context("invalid cross-scope inlinee ID")?;
                put(data, at, *new);
            }
        }
    }
    Ok(())
}

// C2 can decline incremental generation (for example, /Gy-), leaving no
// module database. A full-codegen module always starts with a symbol/type
// pair. With mixed /Gy flags, bind outlying procedure streams only when
// their function ID and name identify exactly one module's type table.
pub(super) fn full_groups(obj: &CoffObject<'_>) -> Result<Vec<Vec<usize>>> {
    let mut units = Vec::new();
    let mut extra = Vec::new();
    let mut i = 0;
    while i < obj.sections.len() {
        let name = obj.section_name_at(i);
        ensure!(name != super::TYPES, "unpaired LTCG type stream");
        if name == super::SYMBOLS {
            if i + 1 < obj.sections.len() && obj.section_name_at(i + 1) == super::TYPES {
                units.push(vec![i, i + 1]);
                i += 1;
            } else {
                extra.push(i);
            }
        }
        i += 1;
    }
    if extra.is_empty() {
        return Ok(units);
    }
    let mut owners = FxHashMap::default();
    for (index, unit) in units.iter().enumerate() {
        let types = obj.section_data(&obj.sections[unit[1]]);
        ensure!(u32_at(types, 0)? == 4, "expected C13 types in MSVC LTCG object");
        for (slot, record) in record_iter(&types[4..]).enumerate() {
            let record = record?;
            if matches!(u16_at(record, 2)?, 0x1601 | 0x1602) {
                let key = (FIRST + u32::try_from(slot)?, string(record, 12)?);
                owners.entry(key).and_modify(|v| *v = None).or_insert(Some(index));
            }
        }
    }
    for section in extra {
        let symbols = obj.section_data(&obj.sections[section]);
        let mut owner = None;
        subsections(symbols, |kind, _, body| {
            if kind == 0xf1 {
                for record in record_iter(body) {
                    let record = record?;
                    if matches!(u16_at(record, 2)?, 0x1146 | 0x1147) {
                        let key = (u32_at(record, 28)?, string(record, 39)?);
                        let unit =
                            owners.get(&key).copied().flatten().context("ambiguous LTCG procedure without IPDB")?;
                        ensure!(owner.is_none_or(|old| old == unit), "conflicting LTCG procedure owners");
                        owner = Some(unit);
                    }
                }
            }
            Ok(())
        })?;
        units[owner.context("unowned LTCG debug section without IPDB")?].push(section);
    }
    Ok(units)
}

#[cfg(test)]
mod tests {
    use super::{Module, import, patches, subsections};
    use bald_codeview_types::{FIRST, u32_at};

    #[test]
    fn imported_function_rebases_its_type_dependencies_once() {
        let args = [6, 0, 1, 18, 0, 0, 0, 0]; // LF_ARGLIST
        let proc = [14, 0, 8, 16, 0x74, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0]; // LF_PROCEDURE
        let id = [14, 0, 1, 22, 0, 0, 0, 0, 1, 16, 0, 0, b'f', 0, 0, 0]; // LF_FUNC_ID
        let mut module = Module { types: vec![&args, &proc, &id], ..Module::default() };
        module.exports.insert(9, 0x80001002);
        let mut types = Vec::new();
        let mut next = FIRST + 32;
        let ids = import(&module, &[9, 9], &mut types, &mut next).unwrap();
        assert_eq!(ids, [FIRST + 34, FIRST + 34]);
        assert_eq!(next, FIRST + 35);
        assert_eq!(u32_at(&types, 20).unwrap(), FIRST + 32);
        assert_eq!(u32_at(&types, 32).unwrap(), FIRST + 33);
        assert!(import(&module, &[7], &mut types, &mut next).is_err());
    }

    #[test]
    fn malformed_c13_records_cannot_redirect_patches() {
        let mut sites = Vec::new();
        assert!(patches(0xf1, 0, &[6, 0, 0x68, 0x11, 1, 0, 0, 0], &mut sites).is_err());
        assert!(patches(0xf6, 0, &[0; 5], &mut sites).is_err());
        assert!(subsections(&[4, 0, 0, 0, 0xf1, 0, 0, 0, 1, 0, 0, 0], |_, _, _| Ok(())).is_err());
        assert!(sites.is_empty());
    }
}
