//! MSVC packs several independent CodeView modules into one generated
//! object. Give Bald's PDB writer a regular debug-only COFF input per module.
//! Keep code, public symbols and all image relocations in the original object.
use anyhow::{Context, Result, ensure};
use bald_codeview_types::u32_at;
use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_FILE_MACHINE_I386, IMAGE_SCN_LNK_REMOVE};
use rustc_hash::FxHashMap;

mod ipdb;
pub mod reuse;
mod scopes;

const SYMBOLS: &[u8] = b".debug$S";
// With /Z7 the /Yc provider owns .debug$P, and its /Yu consumers
// start .debug$T with LF_PRECOMP. Both occupy the module's type slot.
fn is_types(name: &[u8]) -> bool {
    matches!(name, b".debug$T" | b".debug$P")
}

fn groups(obj: &CoffObject<'_>, db: &[u8]) -> Result<Vec<Vec<usize>>> {
    let tables = ipdb::tables(db, obj.header.machine)?;
    let mut units = Vec::new();
    let mut by_id = FxHashMap::default();
    let mut owners = FxHashMap::default();
    for record in tables.modules {
        let id = u32_at(record, 0)?;
        let start = u32_at(record, 12)? as usize;
        ensure!(start > 0 && start <= obj.sections.len(), "invalid LTCG module section");
        let headers = scopes::header(obj, start - 1).context("expected LTCG CodeView module header")?;
        ensure!(by_id.insert(id, units.len()).is_none(), "duplicate LTCG module ID");
        units.push(headers.collect::<Vec<_>>());
    }
    // Function and data records share the module, type and symbol prefix.
    for record in tables.functions.chain(tables.data) {
        let reference = u32_at(record, 8)?;
        // The high bit distinguishes a COFF symbol index from an IPDB offset.
        if reference & 0x8000_0000 == 0 {
            continue;
        }
        let slot = (reference & 0x7fff_ffff) as usize;
        let unit = *by_id.get(&u32_at(record, 0)?).context("missing LTCG module")?;
        ensure!(slot < obj.symbols.len() && owners.insert(slot, unit).is_none(), "invalid LTCG symbol");
    }
    let mut claimed = vec![false; obj.sections.len()];
    for unit in &units {
        for &section in unit {
            ensure!(!std::mem::replace(&mut claimed[section], true), "duplicate LTCG debug section");
        }
    }
    for (section, taken) in claimed.into_iter().enumerate() {
        if taken {
            continue;
        }
        let name = obj.section_name_at(section);
        ensure!(!is_types(name), "unmapped LTCG type section");
        if name == SYMBOLS {
            // The first relocation identifies the owning function or data symbol.
            let first = obj.relocs(section).next().context("unowned LTCG CodeView section")?;
            let unit = owners.get(&first.symbol.index()).context("missing LTCG owner")?;
            units[*unit].push(section);
        }
    }
    Ok(units)
}

fn put(bytes: &mut [u8], at: usize, value: u32) {
    bytes[at..at + 4].copy_from_slice(&value.to_le_bytes());
}

// The final .bald$cv section maps each debug stream back to its section
// in the original object. That object's relocation table can name static
// symbols, labels and associative COMDATs that have no external name.
const MAP: &[u8; 8] = b".bald$cv";
const ORIGINAL: &[u8; 8] = b".ltcg$cv";

fn debug_object(obj: &CoffObject<'_>, sections: &[usize]) -> Result<Vec<u8>> {
    let count = sections.len() + 1;
    let big = count > 0xfeff;
    let header = if big { 56 } else { 20 };
    let mut out = vec![0; header + 40 * count];
    if big {
        out[2..6].copy_from_slice(&[255, 255, 2, 0]);
        out[6..8].copy_from_slice(&obj.header.machine.to_le_bytes());
        // A sidecar can only need extended numbering when its owner is bigobj.
        ensure!(bald_coff_archive::is_bigobj(obj.data), "invalid LTCG bigobj owner");
        out[12..28].copy_from_slice(&obj.data[12..28]);
        put(&mut out, 44, u32::try_from(count)?);
    } else {
        out[..2].copy_from_slice(&obj.header.machine.to_le_bytes());
        out[2..4].copy_from_slice(&u16::try_from(count)?.to_le_bytes());
    }
    let mut append = |i: usize, name: &[u8], data: &[u8], flags: u32| -> Result<()> {
        let at = header + 40 * i;
        out[at..at + 8].copy_from_slice(name);
        put(&mut out, at + 16, u32::try_from(data.len())?);
        let offset = u32::try_from(out.len())?;
        put(&mut out, at + 20, offset);
        put(&mut out, at + 36, flags);
        out.extend_from_slice(data);
        Ok(())
    };
    let mut map = Vec::new();
    for (i, &section) in sections.iter().enumerate() {
        let data = obj.section_data(&obj.sections[section]);
        append(i, obj.section_name_at(section), data, 0x4210_0040)?;
        map.extend_from_slice(&u32::try_from(section)?.to_le_bytes());
    }
    append(sections.len(), MAP, &map, IMAGE_SCN_LNK_REMOVE)?;
    if obj.header.machine == IMAGE_FILE_MACHINE_I386 {
        // The debug-only sidecar has no code or exception handlers. The
        // native object's own /SAFESEH status is checked independently.
        let offset = u32::try_from(out.len())?;
        let symbols = if big { 48 } else { 8 };
        put(&mut out, symbols, offset);
        put(&mut out, symbols + 4, 1);
        out.extend_from_slice(b"@feat.00");
        out.extend_from_slice(&1u32.to_le_bytes());
        if big {
            out.extend_from_slice(&(-1i32).to_le_bytes());
        } else {
            out.extend_from_slice(&(-1i16).to_le_bytes());
        }
        out.extend_from_slice(&[0, 0, 3, 0]);
        out.extend_from_slice(&4u32.to_le_bytes());
    }
    Ok(out)
}

/// A C2 link emits one native object. Its split debug modules share
/// that object's relocation tables, even when collected in parallel.
pub struct Sources<'a> {
    objects: &'a [CoffObject<'a>],
    owner: bald_par::Once<Result<usize, &'static str>>,
}

impl<'a> Sources<'a> {
    pub fn new(objects: &'a [CoffObject<'a>]) -> Self {
        Self { objects, owner: bald_par::Once::new() }
    }

    /// Whether an object names its sections in another, which its module's
    /// types may then come from.
    pub fn any(objects: &[CoffObject<'_>]) -> bool {
        objects.iter().any(|object| object.sections.last().is_some_and(|section| &section.name == MAP))
    }

    pub fn imports(&self, pdb_objects: &[usize]) -> Result<Vec<Vec<bald_pdb_model::TypeImport>>> {
        if self.owner.get().is_none() {
            return Ok(Vec::new());
        }
        scopes::imports(self.objects, pdb_objects)
    }

    /// Scan for a unique original once, only when a sidecar was seen.
    /// Every borrowed section is still validated against that owner.
    pub fn source(&self, module: &CoffObject<'_>) -> Result<Option<(usize, Vec<usize>)>> {
        let Some(last) = module.sections.last().filter(|s| &s.name == MAP) else { return Ok(None) };
        let index = (*self.owner.get_or_init(|| {
            let mut owners =
                self.objects.iter().enumerate().filter(|(_, o)| o.sections.iter().any(|s| &s.name == ORIGINAL));
            let (index, _) = owners.next().ok_or("missing LTCG debug owner")?;
            if owners.next().is_some() {
                return Err("ambiguous LTCG debug owner");
            }
            Ok(index)
        }))
        .map_err(anyhow::Error::msg)?;
        let original = &self.objects[index];
        let map = module.section_data(last);
        ensure!(map.len() == 4 * (module.sections.len() - 1), "invalid LTCG debug map");
        let mut result = Vec::new();
        for (i, entry) in map.as_chunks::<4>().0.iter().enumerate() {
            let section = u32::from_le_bytes(*entry) as usize;
            let header = original.sections.get(section).context("invalid LTCG debug section")?;
            ensure!(
                &header.name == ORIGINAL
                    && (module.section_name_at(i) == SYMBOLS || is_types(module.section_name_at(i))),
                "invalid LTCG debug owner"
            );
            ensure!(
                header.size_of_raw_data == module.sections[i].size_of_raw_data,
                "LTCG debug relocation size mismatch"
            );
            result.push(section);
        }
        Ok(Some((index, result)))
    }
}

// An untouched IPDB refers to slots in the original IOBJ. C2 can issue
// different slots for the same symbols during a copy. Use the original
// module assignments only after checking each stream's new owner.
fn copied_groups(obj: &CoffObject<'_>, db: &[u8], previous: &[u8]) -> Result<Vec<Vec<usize>>> {
    let old = CoffObject::parse("previous.iobj", previous).map_err(|e| e.into_anyhow())?;
    ensure!(obj.sections.len() == old.sections.len(), "changed LTCG section layout");
    let units = groups(&old, db)?;
    for (i, _) in old.sections.iter().enumerate() {
        let name = old.section_name_at(i);
        ensure!(name == obj.section_name_at(i), "changed LTCG section order");
        if name == SYMBOLS {
            let before = old.relocs(i).next().map(|r| reuse::symbol(&old, r.symbol.index()));
            let after = obj.relocs(i).next().map(|r| reuse::symbol(obj, r.symbol.index()));
            ensure!(before == after && before != Some(None), "changed LTCG section owner");
        }
    }
    Ok(units)
}

pub fn split(bytes: &mut [u8], ipdb: Option<&[u8]>, previous: Option<&[u8]>, owners: &[u8]) -> Result<Vec<Vec<u8>>> {
    split_with(bytes, ipdb, previous, owners, None, |_| {})
}

pub fn split_with(
    bytes: &mut [u8],
    ipdb: Option<&[u8]>,
    previous: Option<&[u8]>,
    owners: &[u8],
    cached: Option<Vec<Vec<usize>>>,
    record: impl FnOnce(&[Vec<usize>]),
) -> Result<Vec<Vec<u8>>> {
    let obj = CoffObject::parse("generated.iobj", bytes).map_err(|e| e.into_anyhow())?;
    // A single type stream can still have siblings without any types.
    let mut headers = (0..obj.sections.len()).filter(|&i| scopes::header(&obj, i).is_some());
    if headers.nth(1).is_none() {
        return Ok(Vec::new());
    }
    let header =
        if bald_coff_archive::is_bigobj(bytes) { 56 } else { 20 + usize::from(obj.header.size_of_optional_header) };
    let mut unknown = Vec::new();
    let units = if let Some(units) = cached {
        let mut claimed = vec![false; obj.sections.len()];
        for &section in units.iter().flatten() {
            ensure!(
                section < claimed.len()
                    && !std::mem::replace(&mut claimed[section], true)
                    && (is_types(obj.section_name_at(section)) || obj.section_name_at(section) == SYMBOLS),
                "invalid cached CodeView section"
            );
        }
        units
    } else {
        match ipdb {
            // The previous database may be untouched if C2 reused all code.
            // A new data-only module can then lack an entry in that database.
            Some(db) if db.get(10..12) == Some(&[1, 0]) => match previous {
                Some(old) => copied_groups(&obj, db, old),
                None => groups(&obj, db),
            }
            .or_else(|_| scopes::full_groups(&obj, owners, &mut unknown))?,
            Some(db) => groups(&obj, db)?,
            None => scopes::full_groups(&obj, owners, &mut unknown)?,
        }
    };
    if ipdb.is_some() && unknown.is_empty() {
        record(&units);
    }
    // Keep cross-scope references intact until the PDB writer has both
    // the embedded records and the external compiler PDBs' type maps.
    let parts = units.iter().map(|sections| debug_object(&obj, sections)).collect::<Result<Vec<_>>>()?;
    // Preserve section numbers, including all original COMDAT associations.
    // The original streams must no longer reach the single-module collector.
    for section in units.into_iter().flatten().chain(unknown) {
        let at = header + 40 * section;
        bytes[at..at + 8].copy_from_slice(ORIGINAL);
        let flags = u32_at(bytes, at + 36)?;
        put(bytes, at + 36, flags | IMAGE_SCN_LNK_REMOVE);
    }
    Ok(parts)
}

#[cfg(test)]
mod tests {
    use super::{CoffObject, SYMBOLS, Sources, groups, put};

    #[test]
    fn invalid_ipdb_ranges_and_layouts_fail_closed() {
        let db = [0u8; 64];
        let mut header = [0u8; 20];
        header[..2].copy_from_slice(&0x8664u16.to_le_bytes());
        let obj = CoffObject::parse("input", &header).unwrap();
        assert!(groups(&obj, &db).is_err());
    }

    #[test]
    fn large_x86_debug_sidecar_has_extended_sections_and_safe_seh_symbol() {
        let mut data = vec![0; 56 + 40];
        data[2..8].copy_from_slice(&[255, 255, 2, 0, 0x4c, 1]);
        data[12..28].copy_from_slice(&[
            0xc7, 0xa1, 0xba, 0xd1, 0xee, 0xba, 0xa9, 0x4b, 0xaf, 0x20, 0xfa, 0xf6, 0x6a, 0xa4, 0xdc, 0xb8,
        ]);
        put(&mut data, 44, 1);
        data[56..64].copy_from_slice(SYMBOLS);
        let obj = CoffObject::parse("owner", &data).unwrap();
        // Reuse an empty stream to exercise both encodings at the boundary.
        for count in [0xfefe, 0xfeff, 65536] {
            let bytes = super::debug_object(&obj, &vec![0; count]).unwrap();
            assert_eq!(bald_coff_archive::is_bigobj(&bytes), count >= 0xfeff);
            let part = CoffObject::parse("module", &bytes).unwrap();
            assert_eq!(part.sections.len(), count + 1);
            assert_eq!(part.section_name_at(count), super::MAP);
            assert_eq!(part.symbols.at(0).section_number, -1);
            assert_eq!(part.symbol_name(&part.symbols.at(0)), b"@feat.00");
        }
    }

    #[test]
    fn debug_map_requires_a_valid_owner_and_section() {
        let mut data = vec![0; 20 + 40 + 4];
        data[..2].copy_from_slice(&0x8664u16.to_le_bytes());
        data[2] = 1;
        data[20..28].copy_from_slice(super::ORIGINAL);
        put(&mut data, 36, 4);
        put(&mut data, 40, 60);
        let obj = CoffObject::parse("native", &data).unwrap();
        let mut debug = data.clone();
        debug[20..28].copy_from_slice(SYMBOLS);
        let input = CoffObject::parse("before", &debug).unwrap();
        let empty = Sources::new(&[]);
        assert!(empty.source(&input).unwrap().is_none());
        assert!(empty.owner.get().is_none());
        let mut bytes = super::debug_object(&input, &[0]).unwrap();
        let split = CoffObject::parse("split", &bytes).unwrap();
        assert!(empty.source(&split).is_err());
        let duplicate = [CoffObject::parse("first", &data).unwrap(), CoffObject::parse("second", &data).unwrap()];
        assert!(Sources::new(&duplicate).source(&split).is_err());
        let objects = [obj];
        let sources = Sources::new(&objects);
        assert_eq!(sources.source(&split).unwrap(), Some((0, vec![0])));
        drop(split);
        *bytes.last_mut().unwrap() = 1;
        let invalid = CoffObject::parse("invalid", &bytes).unwrap();
        assert!(sources.source(&invalid).is_err());
    }
}
