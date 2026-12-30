//! Inlining across translation units uses CodeView cross-scope indices.
//! Match object names and export keys here. After PDB type merging the
//! symbol writer can translate each slot using the exporting module's map.
use anyhow::{Context, Result, ensure};
use bald_codeview_types::{cstring_end, record_iter, u16_at, u32_at};
use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_SCN_MEM_EXECUTE, IMAGE_SYM_CLASS_STATIC, Symbol};
use bald_pdb_model::TypeImport;
use rustc_hash::FxHashMap;

#[derive(Default)]
struct Module<'a> {
    name: &'a [u8],
    strings: &'a [u8],
    imports: &'a [u8],
    exports: FxHashMap<u32, u32>,
    index: usize,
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

fn parse(index: usize, symbols: &[u8]) -> Result<Module<'_>> {
    let mut module = Module { index, ..Module::default() };
    subsections(symbols, |kind, base, part| {
        let body = &symbols[base..base + part.len()];
        match kind {
            0xf1 if u16_at(body, 2)? == 0x1101 => module.name = string(body, 8)?,
            0xf3 => module.strings = body,
            0xf7 => module.imports = body,
            0xf8 => {
                let (pairs, rest) = body.as_chunks::<8>();
                ensure!(rest.is_empty(), "truncated cross-scope exports");
                for pair in pairs {
                    let key = u32_at(pair, 4)?;
                    let local = u32_at(pair, 0)?;
                    ensure!(
                        module.exports.insert(key, local).is_none_or(|prior| prior == local),
                        "conflicting cross-scope exports"
                    );
                }
            }
            _ => {}
        }
        Ok(())
    })?;
    Ok(module)
}

fn bind(modules: &[Module<'_>], count: usize) -> Result<Vec<Vec<TypeImport>>> {
    if modules.iter().all(|m| m.imports.is_empty()) {
        return Ok(Vec::new());
    }
    let mut names = FxHashMap::default();
    for m in modules {
        names.entry(m.name.to_ascii_lowercase()).and_modify(|slot| *slot = None).or_insert(Some(m));
    }
    let mut result = (0..count).map(|_| Vec::new()).collect::<Vec<_>>();
    for local in modules {
        let mut data = local.imports;
        while !data.is_empty() {
            let name = string(local.strings, u32_at(data, 0)? as usize)?;
            let count = u32_at(data, 4)? as usize;
            let owner = names
                .get(&name.to_ascii_lowercase())
                .context("missing LTCG cross-scope module")?
                .context("ambiguous LTCG cross-scope module")?;
            let len = count.checked_mul(4).context("invalid cross-scope count")?;
            let (ids, rest) = data[8..].split_at_checked(len).context("truncated cross-scope imports")?;
            let mut indices = Vec::with_capacity(count);
            for id in ids.as_chunks::<4>().0 {
                indices.push(*owner.exports.get(&u32::from_le_bytes(*id)).context("missing cross-scope export")?);
            }
            result[local.index].push(TypeImport { module: owner.index, indices });
            data = rest;
        }
    }
    Ok(result)
}

/// Use the final PDB order, which can omit hidden inputs and LTO summary
/// objects. Only the first symbol stream of a split compiland owns scopes.
pub(super) fn imports(objects: &[CoffObject<'_>], pdb_objects: &[usize]) -> Result<Vec<Vec<TypeImport>>> {
    let mut modules = Vec::new();
    for (index, &slot) in pdb_objects.iter().enumerate() {
        let obj = objects.get(slot).context("invalid PDB module index")?;
        if obj.sections.last().is_some_and(|s| &s.name == super::MAP) {
            ensure!(obj.section_name_at(0) == super::SYMBOLS, "missing LTCG symbol stream");
            modules.push(parse(index, obj.section_data(&obj.sections[0]))?);
        }
    }
    bind(&modules, pdb_objects.len())
}

// A compiland without debug information can have just S_OBJNAME and
// S_COMPILE3. Other C13 symbol sections belong to individual COMDATs.
pub(super) fn header(obj: &CoffObject<'_>, i: usize) -> Option<std::ops::Range<usize>> {
    if obj.section_name_at(i) != super::SYMBOLS {
        return None;
    }
    if i + 1 < obj.sections.len() && super::is_types(obj.section_name_at(i + 1)) {
        return Some(i..i + 2);
    }
    let data = obj.section_data(&obj.sections[i]);
    (u32_at(data, 0).ok()? == 4
        && u32_at(data, 4).ok()? == 0xf1
        && u32_at(data, 8).ok()? >= 9
        && u16_at(data, 14).ok()? == 0x1101)
        .then_some(i..i + 1)
}

/// C2 emits specialized copies like walk$s$0 after their original
/// within a compiland. Find the nearest preceding matching definition.
fn original(obj: &CoffObject<'_>, copy: &Symbol) -> Option<usize> {
    let name = obj.symbol_name(copy);
    let digits = name.iter().rev().take_while(|byte| byte.is_ascii_digit()).count();
    let name = name[..name.len() - digits].strip_suffix(b"$s$").filter(|_| digits != 0)?;
    (obj.symbols.iter())
        .filter(|symbol| symbol.section_number > 0 && symbol.section_number < copy.section_number)
        .filter(|symbol| symbol.storage_class == copy.storage_class && obj.symbol_name(symbol) == name)
        .map(|symbol| symbol.section_number as usize)
        .max()
}

// Full generation (including /Gy- fallback) emits headers in input order.
// Omit unused static data with ambiguous owners, as seen in harfbuzz.
pub(super) fn full_groups(obj: &CoffObject<'_>, sections: &[u8], unknown: &mut Vec<usize>) -> Result<Vec<Vec<usize>>> {
    let mut units = Vec::new();
    let mut extra = Vec::new();
    let mut i = 0;
    while i < obj.sections.len() {
        let name = obj.section_name_at(i);
        ensure!(!super::is_types(name), "unpaired LTCG type stream");
        if let Some(range) = header(obj, i) {
            i = range.end - 1;
            units.push(range.collect::<Vec<_>>());
        } else if name == super::SYMBOLS {
            extra.push(i);
        }
        i += 1;
    }
    if !extra.is_empty() && !sections.is_empty() {
        ensure!(
            sections.len() == 4 * (obj.sections.len() + 1) && u32_at(sections, 0)? as usize == units.len(),
            "inconsistent C2 module map"
        );
        let runs = std::cell::OnceCell::new();
        let lookup = std::cell::OnceCell::new();
        for section in extra {
            let first = obj.relocs(section).next().context("unowned C2 debug section")?;
            let symbol = obj.symbols.get(first.symbol.index()).context("invalid C2 debug relocation")?;
            let target = usize::try_from(symbol.section_number)?;
            ensure!(target != 0 && target <= obj.sections.len(), "invalid C2 debug owner");
            let mut index = u32_at(sections, 4 * target)? as usize;
            if index == 0
                && let Some(original) = original(obj, &symbol)
            {
                index = u32_at(sections, 4 * original)? as usize;
            }
            if index == 0 && symbol.storage_class == IMAGE_SYM_CLASS_STATIC {
                if obj.sections[target - 1].characteristics & IMAGE_SCN_MEM_EXECUTE == 0 {
                    unknown.push(section);
                    continue;
                }
                // PGO can omit static code owners. Index types only on the first omission.
                let resolve = lookup.get_or_init(|| procedures(obj, &units, true));
                let code = runs.get_or_init(|| {
                    bald_pdb_type_server::procedures::CodeRuns::new(sections, units.len(), |i| {
                        obj.sections[i].characteristics & IMAGE_SCN_MEM_EXECUTE != 0
                    })
                });
                if let Some(unit) = resolve.as_ref().ok().and_then(|find| find(section, code.between(target)).ok()) {
                    index = unit + 1;
                }
            }
            ensure!(
                index != 0 && index <= units.len(),
                "C2 does not say which object `{}` is from (section {target}, storage class {})",
                String::from_utf8_lossy(obj.symbol_name(&symbol)),
                symbol.storage_class
            );
            units[index - 1].push(section);
        }
    } else if !extra.is_empty() {
        let find = procedures(obj, &units, false)?;
        for section in extra {
            units[find(section, None)?].push(section);
        }
    }
    Ok(units)
}

// Never infer uniqueness across missing or precompiled type
// streams. Legacy helpers without any module map retain their old rules.
fn procedures<'a>(
    obj: &'a CoffObject<'_>,
    units: &[Vec<usize>],
    strict: bool,
) -> Result<impl Fn(usize, Option<usize>) -> Result<usize> + 'a> {
    let mut owners = bald_pdb_type_server::procedures::Procedures::default();
    for (index, unit) in units.iter().enumerate() {
        let has_types = unit.get(1).is_some_and(|&i| obj.section_name_at(i) == b".debug$T");
        ensure!(!strict || has_types, "incomplete CodeView types");
        let Some(&slot) = unit.get(1) else { continue };
        let types = obj.section_data(&obj.sections[slot]);
        owners.add(index, types, strict)?;
    }
    Ok(move |section: usize, bracket| {
        let symbols = obj.section_data(&obj.sections[section]);
        let mut owner = None;
        subsections(symbols, |kind, _, body| {
            if kind == 0xf1 {
                for record in record_iter(body) {
                    let record = record?;
                    if matches!(u16_at(record, 2)?, 0x1146 | 0x1147) {
                        let unit = owners.owner_in(u32_at(record, 28)?, string(record, 39)?, bracket)?;
                        ensure!(owner.is_none_or(|old| old == unit), "conflicting LTCG procedure owners");
                        owner = Some(unit);
                    }
                }
            }
            Ok(())
        })?;
        owner.context("unowned LTCG debug section without IPDB")
    })
}

#[cfg(test)]
mod tests {
    use super::{Module, TypeImport, bind, parse, subsections};

    #[test]
    fn imports_use_export_keys_and_the_final_module_order() {
        let mut exporter = Module { index: 3, name: b"File.obj", ..Module::default() };
        exporter.exports.insert(7, 0x1040);
        exporter.exports.insert(9, 0x80001040);
        let bytes = [0, 2, 9, 7].map(u32::to_le_bytes).concat();
        let local = Module { index: 1, strings: b"file.OBJ\0", imports: &bytes, ..Module::default() };
        let mut modules = [local, exporter];
        let scopes = bind(&modules, 4).unwrap();
        assert_eq!(scopes[1], [TypeImport { module: 3, indices: vec![0x80001040, 0x1040] }]);
        modules[0].imports = &bytes[..13];
        assert!(bind(&modules, 4).is_err());
        modules[0].imports = &bytes;
        modules[1].exports.clear();
        assert!(bind(&modules, 4).is_err());
        modules[0].name = b"file.obj";
        assert!(bind(&modules, 4).is_err());
    }

    #[test]
    fn malformed_c13_records_cannot_redirect_imports() {
        assert!(parse(0, &[4, 0, 0, 0, 0xf8, 0, 0, 0, 1, 0, 0, 0, 0]).is_err());
        assert!(subsections(&[4, 0, 0, 0, 0xf1, 0, 0, 0, 1, 0, 0, 0], |_, _, _| Ok(())).is_err());
    }
}
