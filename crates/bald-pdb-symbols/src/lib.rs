use bald_binary_read::endian::{ByteOrder, Le};
pub mod symbols;
use anyhow::{Context, Result};
use bald_codeview_types as types;
use bald_error::implementation::integer_context as int_context;
use bald_pdb_model::{Draft, Module, ModuleStream, begin_symbol_record, finish_symbol_record, push32};
use rustc_hash::FxHashMap;
/// Most symbols use their own module's map. In LTCG output, a high bit
/// selects another module and a slot in its cross-scope import list. Keep
/// the shared type-server maps intact, even for mutually importing modules.
#[derive(Clone, Copy)]
pub struct ModuleTypes<'a> {
    local: &'a types::Map,
    merged: Option<&'a types::Merged>,
    scopes: &'a [bald_pdb_model::TypeImport],
}

impl<'a> From<&'a types::Map> for ModuleTypes<'a> {
    fn from(local: &'a types::Map) -> Self {
        Self { local, merged: None, scopes: &[] }
    }
}

impl<'a> ModuleTypes<'a> {
    pub fn new(merged: &'a types::Merged, index: usize, imports: &'a [Vec<bald_pdb_model::TypeImport>]) -> Self {
        let scopes = imports.get(index).map_or(&[][..], Vec::as_slice);
        Self { local: &merged.maps[index], merged: Some(merged), scopes }
    }

    #[inline]
    fn remap(&self, value: u32, space: types::Space) -> Result<u32> {
        if value & 0x8000_0000 == 0 {
            return self.local.remap(value, space);
        }
        let scope = self.scopes.get(((value >> 20) & 0x7ff) as usize).context("invalid CodeView import scope")?;
        let &export = scope.indices.get((value & 0xfffff) as usize).context("invalid CodeView import slot")?;
        anyhow::ensure!(
            (export & 0x8000_0000 != 0) == (space == types::Space::Id),
            "cross-scope CodeView type/item namespace mismatch"
        );
        let merged = self.merged.context("missing cross-scope maps")?;
        let map = merged.maps.get(scope.module).context("invalid CodeView import owner")?;
        // The writer already emits LNK4099 for an unavailable type server.
        // Preserve the importer's own debug information. A missing type
        // becomes T_NOTTRANS and a missing item has no IPI record.
        if map.records.is_empty() && merged.unusable.iter().any(|(i, _)| *i == scope.module) {
            return Ok(if space == types::Space::Type { 7 } else { 0 });
        }
        map.remap(export & 0x7fff_ffff, space)
    }
}

pub fn build_module_stream(
    par: &bald_par::Par,
    module: &Module<'_>,
    name_ids: &FxHashMap<&str, u32>,
    type_map: &types::Map,
    ids: &types::Records,
) -> Result<ModuleStream> {
    build_module_stream_keyed(par, module, name_ids, type_map, ids)
}

/// [`build_module_stream`] with names keyed by any string type.
pub fn build_module_stream_keyed<'a, K: std::borrow::Borrow<str> + Eq + std::hash::Hash>(
    par: &bald_par::Par,
    module: &Module<'_>,
    name_ids: &FxHashMap<K, impl Copy + Into<u32>>,
    type_map: impl Into<ModuleTypes<'a>>,
    ids: &types::Records,
) -> Result<ModuleStream> {
    let sources = bald_pdb_source_names::Names::default().table(0, []);
    let named = name_module_stream(module, draft_module_stream(par, module, type_map, ids)?, name_ids, &sources)?;
    Ok(named.stream)
}

/// `module`'s stream, but for its references to the /names table.
pub fn draft_module_stream<'a>(
    par: &bald_par::Par,
    module: &Module<'_>,
    type_map: impl Into<ModuleTypes<'a>>,
    ids: &types::Records,
) -> Result<Draft> {
    let type_map = type_map.into();
    let mut bytes = build_module_symbols(module)?;
    let capacity = module
        .codeview_symbols
        .iter()
        .try_fold(module.c13.len(), |size, chunk| size.checked_add(chunk.len()).context("PDB module size overflow"))?
        .checked_add(4)
        .context("PDB module size overflow")?;
    bytes.reserve(capacity);
    let mut globals = Vec::new();
    let symbol_names = symbols::append_drafts(par, &mut bytes, &mut globals, module, type_map, ids)?;
    let symbols_size = u32::try_from(bytes.len()).map_err(|e| int_context(e, "PDB module symbols are too large"))?;
    let c13_size = u32::try_from(module.c13.len()).map_err(|e| int_context(e, "PDB module lines are too large"))?;
    let extra = module.c13.len().checked_add(4).context("PDB module stream size overflows usize")?;
    bytes.reserve(extra);
    let c13_start = bytes.len();
    bytes.extend_from_slice(&module.c13);
    for &offset in &module.inlinee_indices {
        let value = types::u32_at(&module.c13, offset)?;
        Le::put_at::<u32>(&mut bytes, c13_start + offset, type_map.remap(value, types::Space::Id)?);
    }
    // Global-reference byte count; the writer lists `globals` here once
    // their offsets in the global symbol stream are known.
    bytes.extend_from_slice(&0u32.to_le_bytes());
    Ok(Draft {
        stream: ModuleStream { bytes, symbols_size, c13_size, globals, scan: None },
        head: 0,
        symbol_names,
        c13_start,
        debugless: module.is_debugless(),
    })
}

/// A module's stream with its references to the /names table.
pub struct Named {
    pub stream: ModuleStream,
    /// Every such reference, in one order.
    pub words: Vec<u32>,
    /// The offsets and values of those that `Draft::head` covers, which are
    /// still to be written to the file.
    pub in_file: Vec<(usize, u32)>,
}

/// `module`'s stream, its references to the /names table filled in.
pub fn name_module_stream<K: std::borrow::Borrow<str> + Eq + std::hash::Hash>(
    module: &Module<'_>,
    draft: Draft,
    name_ids: &FxHashMap<K, impl Copy + Into<u32>>,
    source_ids: &bald_pdb_source_names::ByName<u32>,
) -> Result<Named> {
    let Draft { mut stream, head, symbol_names, c13_start, .. } = draft;
    let mut words = Vec::with_capacity(symbol_names.len() + module.checksum_names.len() + module.checksum_ids.len());
    let mut in_file = Vec::new();
    // Neither the symbols nor the lines reach the global-reference count.
    let end = c13_start + stream.c13_size as usize;
    let mut fill = |start: usize, at: usize, id: u32| -> Result<()> {
        let at = start
            .checked_add(at)
            .filter(|at| at.checked_add(4).is_some_and(|after| after <= end))
            .with_context(|| format!("bad checksum-name patch in module `{}`", module.name))?;
        words.push(id);
        match at.checked_sub(head).and_then(|at| stream.bytes.get_mut(at..at + 4)) {
            Some(slot) => slot.copy_from_slice(&id.to_le_bytes()),
            None => in_file.push((at, id)),
        }
        Ok(())
    };
    for &(at, index) in &symbol_names {
        fill(0, at, symbols::string_id(module, index, name_ids)?)?;
    }
    for (at, name) in &module.checksum_names {
        let id = *name_ids
            .get(name.as_str())
            .with_context(|| format!("source file `{name}` is absent from the PDB name table"))?;
        fill(c13_start, *at, id.into())?;
    }
    for &(at, source) in &module.checksum_ids {
        fill(c13_start, at, source_ids.get(source))?;
    }
    Ok(Named { stream, words, in_file })
}

fn build_module_symbols(module: &Module<'_>) -> Result<Vec<u8>> {
    // Public symbols belong to the shared symbol-record stream and PSI,
    // emitted by index::build. Duplicating them in every module bloats the
    // PDB and forces the global-index pass to scan them a second time.
    let capacity = module.name.len().checked_add(16).context("PDB module symbol capacity overflows usize")?;
    let mut out = Vec::with_capacity(capacity);
    push32(&mut out, 4); // CV_SIGNATURE_C13

    // An object's own S_OBJNAME, which `symbols::append` copies, names it
    // as lld-link and GNU ld do; one without is named by its path.
    if !symbols::has_object_name(module) {
        let record = begin_symbol_record::<0x1101>(&mut out); // S_OBJNAME
        push32(&mut out, 0); // signature
        out.extend_from_slice(&bald_input_file_name::restore(module.name.as_bytes()));
        out.push(0);
        finish_symbol_record(&mut out, record)?;
    }

    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::{ModuleTypes, types};
    use bald_codeview_types::{FIRST, Index, Map, Space};
    use bald_pdb_model::TypeImport;

    #[test]
    fn resolve_overlapping_type_and_item_indices_through_the_exporter() {
        let exporter = Map {
            records: vec![Index { space: Space::Type, value: FIRST + 4 }, Index { space: Space::Id, value: FIRST + 6 }]
                .into(),
            id_start: Some(1),
        };
        let local = Map::embedded(vec![Index { space: Space::Id, value: FIRST + 1 }]);
        let mut merged = types::Merged {
            maps: vec![local, exporter, Map::default()],
            types: Default::default(),
            ids: Default::default(),
            unusable: Vec::new(),
            servers: Vec::new(),
        };
        let imports = [vec![
            TypeImport { module: 1, indices: vec![FIRST, 0x8000_0000 | FIRST] },
            TypeImport { module: 2, indices: vec![FIRST, 0x8000_0000 | FIRST] },
        ]];
        let map = ModuleTypes::new(&merged, 0, &imports);
        assert_eq!(map.remap(FIRST, Space::Id).unwrap(), FIRST + 1);
        assert_eq!(map.remap(0x8000_0000, Space::Type).unwrap(), FIRST + 4);
        assert_eq!(map.remap(0x8000_0001, Space::Id).unwrap(), FIRST + 6);
        for bad in [0x8000_0000, 0x8000_0002, 0x8010_0001, 0x8020_0000] {
            assert!(map.remap(bad, Space::Id).is_err());
        }
        merged.unusable.push((2, "missing compiler PDB".to_owned()));
        let map = ModuleTypes::new(&merged, 0, &imports);
        assert_eq!(map.remap(0x8010_0000, Space::Type).unwrap(), 7);
        assert_eq!(map.remap(0x8010_0001, Space::Id).unwrap(), 0);
        assert!(map.remap(0x8010_0002, Space::Id).is_err());
    }
}
