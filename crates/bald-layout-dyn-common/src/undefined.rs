//! LLD's type for an import that no retained DSO defines.
use crate::NameFilter;
use bald_dynamic::{DsoRefKind, SharedObject};
use bald_input_types::{FileRef, GlobalId};
use bald_resolve_types::{Definition, Global, Resolution};
use rustc_hash::FxHashMap;

/// The type of the import's definition in a library, even a dropped one.
pub fn provided_type(dsos: &[SharedObject], symbol: &Global) -> Option<u8> {
    // LLD keeps an offered definition's type even if --as-needed drops its DSO.
    if let Definition::Dynamic { sym_type, .. } = symbol.def {
        return Some(sym_type);
    }
    dsos.iter().find_map(|dso| dso.definition(symbol.name())).map(|definition| definition.import_type())
}

/// The type of each global's first declaration in input order, where a
/// library declares it: that library's, or that of an object before it.
/// The globals have no [`provided_type`].
pub fn declared_types(
    files: &[FileRef],
    dsos: &[SharedObject],
    resolution: &Resolution,
    globals: &[GlobalId],
    ranks: bald_layout_dyn_demand::ranks::InputRanks<'_>,
) -> Vec<(GlobalId, u8)> {
    if globals.is_empty() {
        return Vec::new();
    }
    let name = |id: GlobalId| resolution.globals[id.index()].name();
    let mut filter = NameFilter::new(globals.len());
    globals.iter().for_each(|&id| filter.insert(name(id)));
    // The first library with each name, and the type of its first reference.
    let mut libraries: FxHashMap<&[u8], (usize, u8)> = FxHashMap::default();
    for (index, dso) in dsos.iter().enumerate() {
        let position = ranks.dsos.0.get(index).copied().unwrap_or(index);
        for reference in &dso.refs {
            if reference.kind != DsoRefKind::Needed && filter.may_contain(reference.name) {
                let first = libraries.entry(reference.name).or_insert((position, reference.sym_type));
                if position < first.0 {
                    *first = (position, reference.sym_type);
                }
            }
        }
    }
    let mut declared: Vec<(GlobalId, (usize, u8))> =
        globals.iter().filter_map(|&id| Some((id, *libraries.get(name(id))?))).collect();
    let places: Option<FxHashMap<GlobalId, usize>> =
        (declared.len() > 8).then(|| declared.iter().enumerate().map(|(at, &(id, _))| (id, at)).collect());
    let last = declared.iter().map(|&(_, (position, _))| position).max().unwrap_or(0);
    for (file, object) in files.iter().enumerate() {
        let position = ranks.files.0.get(file).copied().unwrap_or(file);
        if position >= last {
            continue;
        }
        for (index, &id) in resolution.file_globals[file].iter().enumerate() {
            let place = match &places {
                Some(places) => places.get(&id).copied(),
                None => declared.iter().position(|&(wanted, _)| wanted == id),
            };
            if let Some(place) = place
                && position < declared[place].1.0
            {
                declared[place].1 = (position, object.symbols[object.first_global + index].sym_type());
            }
        }
    }
    declared.into_iter().map(|(id, (_, sym_type))| (id, sym_type)).collect()
}
