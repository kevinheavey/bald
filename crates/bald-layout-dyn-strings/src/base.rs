use anyhow::{Context, Result};
use bald_error::implementation::integer_context_message as int_context_message;
use rustc_hash::FxHashMap;

use bald_input_types::GlobalId;
use bald_layout_dyn_select::EffectiveDynamic;
use bald_layout_types::DynStringOffset;
use bald_resolve_types::{Definition, DynamicSource, Resolution};

/// Prove a dynamic-string subphase's final table length once. Callers then
/// construct compact offsets without repeating this branch for every append.
pub fn validate_dynstr_growth(current: usize, lengths: impl IntoIterator<Item = usize>, phase: &str) -> Result<()> {
    let final_size = grown(current, lengths).with_context(|| format!("{phase} string table overflows usize"))?;
    u32::try_from(final_size).map_err(|conversion_error| {
        int_context_message(conversion_error, format!("{phase} string table exceeds 4 GiB"))
    })?;
    Ok(())
}

/// The size of a table of `current` bytes after appending texts of these
/// lengths, each with its NUL.
fn grown(current: usize, lengths: impl IntoIterator<Item = usize>) -> Option<usize> {
    let mut total = current;
    for length in lengths {
        total = total.checked_add(length)?.checked_add(1)?;
    }
    Some(total)
}

/// Append each text in order. The offsets are those of [`append_string`].
pub(crate) fn append_each(table: &mut Vec<u8>, texts: &[String]) -> Vec<DynStringOffset> {
    let mut offsets = Vec::with_capacity(texts.len());
    for text in texts {
        offsets.push(append_string(table, text.as_bytes()));
    }
    offsets
}

pub(crate) fn append_string(table: &mut Vec<u8>, text: &[u8]) -> DynStringOffset {
    let offset = DynStringOffset::from_usize_unchecked(table.len());
    table.extend_from_slice(text);
    table.push(0);
    offset
}

pub fn dynamic_metadata(
    global_index: GlobalId,
    resolution: &Resolution,
    effective: &FxHashMap<GlobalId, EffectiveDynamic>,
) -> Option<EffectiveDynamic> {
    effective.get(&global_index).copied().or_else(|| {
        let global = &resolution.globals[global_index.index()];
        match global.def {
            Definition::Dynamic { source, sym_type, size, .. } => Some(EffectiveDynamic { source, sym_type, size }),
            Definition::WeakUndef | Definition::DeferredUndef => Some(EffectiveDynamic {
                source: DynamicSource::UNRESOLVED,
                sym_type: global.unresolved_type(),
                size: 0,
            }),
            Definition::Section(_)
            | Definition::Common { .. }
            | Definition::LinkerDefined
            | Definition::Absolute { .. }
            | Definition::DiscardedCommon { .. } => None,
        }
    })
}

pub fn undef_overrides(
    resolution: &Resolution,
    effective: &FxHashMap<GlobalId, EffectiveDynamic>,
) -> FxHashMap<GlobalId, (u16, u64)> {
    let mut overrides = FxHashMap::default();
    for (&global_index, metadata) in effective {
        let original = match resolution.globals[global_index.index()].def {
            Definition::Dynamic { sym_type, size, .. } => (sym_type, size),
            Definition::WeakUndef | Definition::DeferredUndef => {
                (resolution.globals[global_index.index()].unresolved_type(), 0)
            }
            Definition::Section(_)
            | Definition::Common { .. }
            | Definition::LinkerDefined
            | Definition::Absolute { .. }
            | Definition::DiscardedCommon { .. } => continue,
        };
        let selected = (metadata.sym_type, metadata.size);
        if selected != original {
            overrides.insert(global_index, (u16::from(selected.0), selected.1));
        }
    }
    overrides
}

/// Preserve earlier GNU DSO metadata for zero-sized or weak native exports.
#[inline]
pub fn gnu_export_overrides(
    par: &bald_par::Par,
    files: &[bald_input_types::FileRef<'_>],
    dsos: &[bald_dynamic::SharedObject<'_>],
    resolution: &Resolution<'_>,
    exports: &[GlobalId],
    overrides: &mut FxHashMap<GlobalId, (u16, u64)>,
) {
    use rayon::prelude::*;
    let find = |&id: &GlobalId| {
        let global = &resolution.globals[id.index()];
        let bald_resolve_types::Definition::Section(origin) = global.def else { return None };
        let file = &files[origin.file.index()];
        let symbol = &file.symbols[origin.sym.index()];
        let weak = symbol.binding() == bald_elf_types::STB_WEAK;
        if symbol.st_size != 0 && !weak {
            return None;
        }
        let prior = dsos
            .iter()
            .filter(|dso| dso.rank != 0 && dso.rank < file.origin.rank())
            .find_map(|dso| dso.defs.get(global.name()))?;
        let functions = [bald_elf_types::STT_FUNC, bald_elf_types::STT_GNU_IFUNC];
        let both = functions.contains(&symbol.sym_type()) && functions.contains(&prior.sym_type);
        let kind = if weak && !both { prior.sym_type } else { symbol.sym_type() };
        Some((id, (u16::from(kind), if symbol.st_size == 0 { prior.size } else { symbol.st_size })))
    };
    // Each export is listed once, so the order of insertion does not matter.
    let found: Vec<_> = par.iter(exports).with_min_len(1024).filter_map(find).collect();
    overrides.extend(found);
}

/// GNU ld keeps a COMMON's size, and its object type, when a definition
/// without them (`a: .long 42`, no `.type`/`.size`) replaces it: without
/// them an executable's copy relocation of the export copies nothing.
pub fn gnu_common_overrides(
    files: &[bald_input_types::FileRef<'_>],
    resolution: &Resolution<'_>,
    exports: &[GlobalId],
    overrides: &mut FxHashMap<GlobalId, (u16, u64)>,
) {
    let mut sizes: FxHashMap<GlobalId, u64> = FxHashMap::default();
    for (index, file) in files.iter().enumerate() {
        if file.symbol_features.commons() == Some(false) {
            continue;
        }
        let first = file.first_global.min(file.symbols.len());
        for (symbol, &id) in file.symbols[first..].iter().zip(resolution.file_globals[index].iter()) {
            if symbol.is_common() {
                let size = sizes.entry(id).or_default();
                *size = (*size).max(symbol.st_size);
            }
        }
    }
    if sizes.is_empty() {
        return;
    }
    for &id in exports {
        let (Some(&common), Definition::Section(origin)) = (sizes.get(&id), resolution.globals[id.index()].def) else {
            continue;
        };
        let symbol = &files[origin.file.index()].symbols[origin.sym.index()];
        let untyped = symbol.sym_type() == bald_elf_types::STT_NOTYPE;
        if symbol.st_size == 0 || untyped {
            let kind = if untyped { bald_elf_types::STT_OBJECT } else { symbol.sym_type() };
            let size = if symbol.st_size == 0 { common } else { symbol.st_size };
            overrides.entry(id).or_insert((u16::from(kind), size));
        }
    }
}

const _: [(); std::mem::size_of::<(u8, u64)>()] = [(); std::mem::size_of::<(u16, u64)>()];

/// Preserve target-specific provider attributes in the existing sparse metadata.
/// The widened attribute word fits the tuple's original padding.
pub fn ppc64_local_entries(
    dsos: &[bald_dynamic::SharedObject<'_>],
    resolution: &Resolution<'_>,
    effective: &FxHashMap<GlobalId, EffectiveDynamic>,
    globals: &[GlobalId],
    overrides: &mut FxHashMap<GlobalId, (u16, u64)>,
) {
    for &id in globals {
        let Some(metadata) = dynamic_metadata(id, resolution, effective) else { continue };
        let Some(provider) = metadata.source.dso().and_then(|dso| dsos.get(dso.index())) else { continue };
        let Some(symbol) = provider.definition(resolution.globals[id.index()].name()) else { continue };
        let other = symbol.other & 0xe0;
        if other != 0 {
            let entry = overrides.entry(id).or_insert((u16::from(metadata.sym_type), metadata.size));
            entry.0 |= u16::from(other) << 8;
        }
    }
}
