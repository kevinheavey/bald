use anyhow::Result;
use bald_args_elf::HashStyle;
use bald_fill_regions::{FillPair, Filled, Region};
use bald_input_types::{DynamicSymbolId, GlobalId};
use bald_layout_dyn_common::{dynamic_symbol_hashes, split_symver};
use bald_layout_types::{CopyRelocation, DynStringOffset, DynamicSymbolHash, DynsymMap, GlobalSet};
use bald_parallel_write::prefetch_read;
use bald_resolve_types::{Definition, Global, Resolution};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

pub(super) struct BuiltSymbols {
    pub dynsyms: Vec<GlobalId>,
    pub hashes: Option<Vec<DynamicSymbolHash>>,
    pub map: DynsymMap,
    pub dynstr: Vec<u8>,
    pub name_offsets: Vec<DynStringOffset>,
    pub canonical_dynsyms: u32,
    pub unhashed_exports: usize,
}
#[derive(Clone, Copy)]
pub(super) struct DynsymPolicy {
    pub lld: bool,
    pub shared: bool,
    pub scripted: bool,
    pub hash_style: HashStyle,
    /// Whether an input defines a `name@VERSION` symbol.
    pub versioned: bool,
}
pub(super) struct DynsymInputs<'a> {
    pub copies: &'a [CopyRelocation],
    pub exports: &'a [GlobalId],
    pub canonical_plts: &'a GlobalSet,
    pub import_order: &'a [GlobalId],
    pub participating_naked: &'a [GlobalId],
    pub explicit_versions: &'a FxHashMap<GlobalId, (Vec<u8>, bool)>,
}
pub(super) fn build(
    par: &bald_par::Par,
    dynstr: Vec<u8>,
    resolution: &Resolution,
    dsos: &[bald_dynamic::SharedObject],
    policy: DynsymPolicy,
    inputs: DynsymInputs<'_>,
) -> Result<BuiltSymbols> {
    let exports = inputs.exports;
    let copy_set: FxHashSet<GlobalId> = inputs.copies.iter().map(|copy| copy.global).collect();
    let export_set = GlobalSet::from_bounded_slice(exports, resolution.globals.len());
    let (undefined_imports, canonical_imports) = import_groups(inputs.import_order, inputs.canonical_plts, |global| {
        copy_set.contains(&global) || export_set.contains(&global)
    });
    bald_dso_selection_policy::symbol_count(&[
        undefined_imports.len(),
        canonical_imports.len(),
        inputs.copies.len(),
        exports.len(),
        inputs.participating_naked.len(),
    ])?;
    let unhashed = |id: GlobalId| bald_dso_selection_policy::unhashed_tls(resolution, id);
    let unhashed_exports =
        if policy.shared || policy.lld { 0 } else { exports.iter().filter(|&&id| unhashed(id)).count() };
    let canonical_dynsyms = canonical_imports.len() as u32;
    let mut order =
        symbol_order(&undefined_imports, &canonical_imports, inputs.copies, exports, unhashed_exports != 0, unhashed);
    let sysv_order = policy.lld && matches!(policy.hash_style, HashStyle::Sysv);
    let participating = if sysv_order {
        order.extend_from_slice(inputs.participating_naked);
        &[][..]
    } else {
        inputs.participating_naked
    };
    // SysV-hashed tables keep insertion order: relocations sort by symbol.
    let file_ranks;
    let ranks: &[usize] = if !resolution.lld_symbol_ranks.is_empty() || !sysv_order {
        &resolution.lld_symbol_ranks
    } else {
        file_ranks = bald_layout_import_flags::order::file_ranks(par, resolution);
        &file_ranks
    };
    if policy.lld && !ranks.is_empty() {
        let start = if sysv_order { 0 } else { undefined_imports.len() };
        bald_layout_import_flags::order::dynsyms(&mut order[start..], ranks, dsos, resolution);
    }
    let (sysv, hashed) = (policy.hash_style == HashStyle::Sysv, order.len() - (exports.len() - unhashed_exports));
    bald_layout_import_flags::order::base_versions_first_found(&mut order[hashed..], inputs.explicit_versions, sysv);
    let cached_hashes =
        bald_performance_policy::symbols::PRODUCTION.cache_dynsym_hashes(inputs.copies.len(), exports.len());
    let mut symbols = BuiltSymbols {
        dynsyms: Vec::new(),
        hashes: None,
        map: DynsymMap::default(),
        dynstr,
        name_offsets: Vec::new(),
        canonical_dynsyms,
        unhashed_exports,
    };
    if cached_hashes {
        build_large(par, &mut symbols, resolution, policy, inputs.explicit_versions, participating, order)?;
    } else {
        build_small(&mut symbols, resolution, participating, order)?;
        if policy.scripted && policy.shared && !policy.lld {
            bald_layout_dyn_gnu_order::suffixes::compact_symbol_names(&mut symbols.dynstr, &mut symbols.name_offsets);
        }
    }
    insert_participating(&mut symbols, &resolution.globals, participating, undefined_imports.len(), policy.hash_style);
    Ok(symbols)
}
/// The imported symbols that this file does not define, and those of them whose address is a PLT entry here.
fn import_groups(
    imports: &[GlobalId],
    canonical_plts: &GlobalSet,
    defined: impl Fn(GlobalId) -> bool,
) -> (Vec<GlobalId>, Vec<GlobalId>) {
    let mut undefined = Vec::new();
    let mut canonical = Vec::new();
    for &global in imports {
        if !defined(global) {
            if canonical_plts.contains(&global) {
                canonical.push(global);
            } else {
                undefined.push(global);
            }
        }
    }
    (undefined, canonical)
}
/// The hash tables cover the symbols from the canonical ones on. The unhashed exports stand before them.
fn symbol_order(
    undefined: &[GlobalId],
    canonical: &[GlobalId],
    copies: &[CopyRelocation],
    exports: &[GlobalId],
    any_unhashed: bool,
    unhashed: impl Fn(GlobalId) -> bool,
) -> Vec<GlobalId> {
    let mut order = Vec::with_capacity(undefined.len() + canonical.len() + copies.len() + exports.len());
    order.extend_from_slice(undefined);
    if any_unhashed {
        append_where(&mut order, exports, true, &unhashed);
    }
    order.extend_from_slice(canonical);
    append_copies(&mut order, copies);
    if any_unhashed {
        append_where(&mut order, exports, false, &unhashed);
    } else {
        order.extend_from_slice(exports);
    }
    order
}
/// Append the exports that `unhashed` has this answer for.
fn append_where(order: &mut Vec<GlobalId>, exports: &[GlobalId], answer: bool, unhashed: &impl Fn(GlobalId) -> bool) {
    for &global in exports {
        if unhashed(global) == answer {
            order.push(global);
        }
    }
}
fn append_copies(order: &mut Vec<GlobalId>, copies: &[CopyRelocation]) {
    for copy in copies {
        order.push(copy.global);
    }
}
fn build_large(
    par: &bald_par::Par,
    symbols: &mut BuiltSymbols,
    resolution: &Resolution,
    policy: DynsymPolicy,
    explicit_versions: &FxHashMap<GlobalId, (Vec<u8>, bool)>,
    participating: &[GlobalId],
    order: Vec<GlobalId>,
) -> Result<()> {
    symbols.map.make_dense(resolution.globals.len());
    // An unversioned definition can take over a versioned one's global, which
    // then has no explicit version, so an empty map alone proves nothing.
    let unversioned = explicit_versions.is_empty() && !policy.versioned;
    let names: Vec<&[u8]> =
        par.iter(&order).map(|&global| base_name(&resolution.globals[global.index()], unversioned)).collect();
    bald_layout_dyn_strings::base::validate_dynstr_growth(
        symbols.dynstr.len(),
        names
            .iter()
            .map(|name| name.len())
            .chain(participating.iter().map(|global| split_symver(resolution.globals[global.index()].name()).0.len())),
        "dynamic symbol",
    )?;
    name_in_parallel(par, symbols, &names, &order, policy.hash_style);
    symbols.dynsyms = order;
    Ok(())
}

/// The name without a version. In a link that is `unversioned`, a definition of an object has none.
#[inline]
fn base_name<'a>(global: &'a Global<'a>, unversioned: bool) -> &'a [u8] {
    let name = global.name();
    // Imports and names a script assigns can still carry a version.
    if unversioned && matches!(global.def, Definition::Section(_)) {
        debug_assert!(!name.contains(&b'@'));
        return name;
    }
    split_symver(name).0
}

/// As `name_symbols`, with the hashes.
fn name_in_parallel(
    par: &bald_par::Par,
    symbols: &mut BuiltSymbols,
    names: &[&[u8]],
    order: &[GlobalId],
    style: HashStyle,
) {
    const RUN: usize = 4096;
    let start = symbols.dynstr.len();
    let (offsets, next) = place_names(names, start);
    symbols.dynstr.reserve(next - start + (64 << 10));
    let mut hashes = Hashes::new();
    // Split at run boundaries only. Within a run the names are contiguous,
    // so each worker can append to its own region without rereading offsets.
    let runs: Vec<_> = names.chunks(RUN).collect();
    let lens = runs.iter().enumerate().map(|(run, names)| {
        let end = offsets.get((run + 1) * RUN).map_or(next, |offset| offset.index());
        (names.len(), end - offsets[run * RUN].index())
    });
    bald_fill_regions::append_parts(par, (&mut hashes, &mut symbols.dynstr), lens, &NameRuns { runs: &runs, style });
    symbols.hashes = Some(hashes);
    number_rows(&mut symbols.map, order);
    symbols.name_offsets = offsets;
}

/// Where each name goes, with a NUL behind it, and where the last one ends.
#[inline(always)]
fn place_names(names: &[&[u8]], start: usize) -> (Vec<DynStringOffset>, usize) {
    let mut offsets = vec![DynStringOffset::from_usize_unchecked(0); names.len()];
    let mut next = start;
    for (offset, name) in offsets.iter_mut().zip(names) {
        *offset = DynStringOffset::from_usize_unchecked(next);
        next += name.len() + 1;
    }
    (offsets, next)
}

/// The names of each task.
struct NameRuns<'a> {
    runs: &'a [&'a [&'a [u8]]],
    style: HashStyle,
}

impl FillPair<DynamicSymbolHash, u8> for NameRuns<'_> {
    #[inline(always)]
    fn fill<'a>(
        &self,
        run: usize,
        hashes: Region<'a, DynamicSymbolHash>,
        bytes: Region<'a, u8>,
    ) -> (Filled<'a, DynamicSymbolHash>, Filled<'a, u8>) {
        fill_run(self.runs[run], self.style, hashes, bytes)
    }
}

#[inline(always)]
fn fill_run<'a>(
    names: &[&[u8]],
    style: HashStyle,
    mut hashes: Region<'a, DynamicSymbolHash>,
    mut bytes: Region<'a, u8>,
) -> (Filled<'a, DynamicSymbolHash>, Filled<'a, u8>) {
    const AHEAD: usize = 8;
    for (index, &name) in names.iter().enumerate() {
        if let Some(ahead) = names.get(index + AHEAD) {
            prefetch_read(*ahead);
        }
        bytes.extend_from_slice(name);
        bytes.push(0);
        hashes.push(dynamic_symbol_hashes(name, style).into());
    }
    (hashes.finish(), bytes.finish())
}
fn build_small(
    symbols: &mut BuiltSymbols,
    resolution: &Resolution,
    participating: &[GlobalId],
    order: Vec<GlobalId>,
) -> Result<()> {
    bald_layout_dyn_strings::base::validate_dynstr_growth(
        symbols.dynstr.len(),
        order.iter().chain(participating).map(|global| split_symver(resolution.globals[global.index()].name()).0.len()),
        "dynamic symbol",
    )?;
    symbols.name_offsets.reserve(order.len());
    reserve_map(&mut symbols.map, order.len(), resolution.globals.len());
    name_symbols(symbols, &resolution.globals, &order);
    symbols.dynsyms = order;
    Ok(())
}
/// Give the symbols consecutive rows from 1 on, and add their names to the string table.
fn name_symbols(symbols: &mut BuiltSymbols, globals: &[Global], order: &[GlobalId]) {
    for (index, &global) in order.iter().enumerate() {
        symbols.map.insert(global, DynamicSymbolId::from_u32(index as u32 + 1));
        let name = split_symver(globals[global.index()].name()).0;
        symbols.name_offsets.push(append_name(&mut symbols.dynstr, name));
    }
}
/// Add a name to the string table and return its place.
fn append_name(dynstr: &mut Vec<u8>, name: &[u8]) -> DynStringOffset {
    let offset = DynStringOffset::from_usize_unchecked(dynstr.len());
    dynstr.extend_from_slice(name);
    dynstr.push(0);
    offset
}
/// Symbols that only take part in the lookup go before row `insertion + 1`.
fn insert_participating(
    symbols: &mut BuiltSymbols,
    globals: &[Global],
    participating: &[GlobalId],
    insertion: usize,
    hash_style: HashStyle,
) {
    if participating.is_empty() {
        return;
    }
    let mut name_offsets = Vec::with_capacity(participating.len());
    let mut hashes = Vec::with_capacity(if symbols.hashes.is_some() { participating.len() } else { 0 });
    for &global in participating {
        let name = split_symver(globals[global.index()].name()).0;
        name_offsets.push(append_name(&mut symbols.dynstr, name));
        if symbols.hashes.is_some() {
            hashes.push(dynamic_symbol_hashes(name, hash_style).into());
        }
    }
    insert_all(&mut symbols.dynsyms, insertion, participating);
    insert_all(&mut symbols.name_offsets, insertion, &name_offsets);
    symbols.map = DynsymMap::default();
    if let Some(cache) = &mut symbols.hashes {
        insert_all(cache, insertion, &hashes);
        symbols.map.make_dense(globals.len());
    } else {
        reserve_map(&mut symbols.map, symbols.dynsyms.len(), globals.len());
    }
    number_rows(&mut symbols.map, &symbols.dynsyms);
}

fn insert_all<T: Copy>(list: &mut Vec<T>, at: usize, items: &[T]) {
    list.splice(at..at, items.iter().copied());
}

/// Each symbol gets its row, from 1 on.
fn number_rows(map: &mut DynsymMap, dynsyms: &[GlobalId]) {
    for (index, &global) in dynsyms.iter().enumerate() {
        map.insert(global, DynamicSymbolId::from_u32(index as u32 + 1));
    }
}

/// Dense symbol IDs use four bytes per global instead of a hashed key/value.
/// Keep sparse global namespaces and tiny tables on their existing path.
fn reserve_map(map: &mut DynsymMap, entries: usize, globals: usize) {
    if entries >= 64 && globals <= entries.saturating_mul(2) {
        map.make_dense(globals);
    } else {
        map.reserve(entries);
    }
}

type Hashes = Vec<DynamicSymbolHash>;

#[cfg(test)]
mod tests {
    use super::reserve_map;
    use bald_input_types::{DynamicSymbolId, GlobalId};
    use bald_layout_types::DynsymMap;

    #[test]
    fn dense_and_sparse_symbol_maps_preserve_ids_holes_and_replacements() {
        for count in [63, 64, 65] {
            for globals in [count * 2, count * 2 + 1, count * 16] {
                let mut indexed = DynsymMap::default();
                reserve_map(&mut indexed, count, globals);
                let mut hashed = DynsymMap::default();
                for index in (0..count).rev().chain([0, count - 1]) {
                    let global = GlobalId::from_usize_unchecked(index * 2);
                    let dynamic = DynamicSymbolId::from_u32(index as u32 + 7);
                    indexed.insert(global, dynamic);
                    hashed.insert(global, dynamic);
                }
                for index in 0..globals {
                    let global = GlobalId::from_usize_unchecked(index);
                    assert_eq!(indexed.get(global), hashed.get(global));
                    if hashed.get(global).is_some() {
                        assert_eq!(indexed.index(global), hashed.index(global));
                    }
                }
                assert_eq!(matches!(indexed, DynsymMap::Dense(_)), count >= 64 && globals <= count * 2);
            }
        }
    }
}

#[cfg(all(test, not(kani)))]
mod lookup;
