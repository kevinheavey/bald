use anyhow::Result;
use bald_args_elf::HashStyle;
use bald_input_types::{DynamicSymbolId, GlobalId};
use bald_layout_dyn_common::{dynamic_symbol_hashes, split_symver};
use bald_layout_types::{CopyRelocation, DynStringOffset, DynamicSymbolHash, DynsymMap, GlobalSet};
use bald_parallel_write::prefetch_read;
use bald_resolve_types::Resolution;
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
    pub export_dynamic: bool,
    pub hash_style: HashStyle,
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
    let mut undefined_imports = Vec::new();
    let mut canonical_imports = Vec::new();
    for &global in inputs.import_order {
        if copy_set.contains(&global) || export_set.contains(&global) {
            continue;
        }
        if inputs.canonical_plts.contains(&global) {
            canonical_imports.push(global);
        } else {
            undefined_imports.push(global);
        }
    }
    bald_dso_selection_policy::symbol_count(&[
        undefined_imports.len(),
        canonical_imports.len(),
        inputs.copies.len(),
        exports.len(),
        inputs.participating_naked.len(),
    ])?;
    let undefined_tls = |id: &GlobalId| bald_dso_selection_policy::unhashed_tls(resolution, *id);
    let unhashed_exports =
        if policy.shared || policy.lld { 0 } else { exports.iter().filter(|id| undefined_tls(id)).count() };
    let hashed = |id: &GlobalId| unhashed_exports == 0 || !undefined_tls(id);
    let canonical_dynsyms = canonical_imports.len() as u32;
    let tls_exports = inputs.exports.iter().copied().filter(undefined_tls).take(unhashed_exports);
    let mut order: Vec<GlobalId> = undefined_imports
        .iter()
        .copied()
        .chain(tls_exports)
        .chain(canonical_imports)
        .chain(inputs.copies.iter().map(|copy| copy.global))
        .chain(exports.iter().copied().filter(hashed))
        .collect();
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
        let export_count = if policy.lld { 0 } else { exports.len() - unhashed_exports };
        build_large(
            par,
            &mut symbols,
            resolution,
            policy,
            inputs.explicit_versions,
            export_count,
            participating,
            order,
        )?;
    } else {
        build_small(&mut symbols, resolution, participating, order)?;
        if policy.scripted && policy.shared && !policy.lld {
            bald_layout_dyn_strings::suffixes::compact_symbol_names(&mut symbols.dynstr, &mut symbols.name_offsets);
        }
    }
    insert_participating(&mut symbols, resolution, participating, undefined_imports.len(), policy.hash_style);
    Ok(symbols)
}
#[expect(clippy::too_many_arguments, reason = "the large build's inputs and the Par it runs with")]
fn build_large(
    par: &bald_par::Par,
    symbols: &mut BuiltSymbols,
    resolution: &Resolution,
    policy: DynsymPolicy,
    explicit_versions: &FxHashMap<GlobalId, (Vec<u8>, bool)>,
    export_count: usize,
    participating: &[GlobalId],
    order: Vec<GlobalId>,
) -> Result<()> {
    symbols.map.make_dense(resolution.globals.len());
    let names: Vec<&[u8]> = if (policy.shared || policy.export_dynamic) && explicit_versions.is_empty() {
        let export_start = order.len() - export_count;
        let (prefix, exports) = order.split_at(export_start);
        par.iter(prefix)
            .map(|&global| split_symver(resolution.globals[global.index()].name()).0)
            .chain(par.iter(exports).map(|&global| {
                let name = resolution.globals[global.index()].name();
                debug_assert!(!name.contains(&b'@'));
                name
            }))
            .collect()
    } else {
        par.iter(&order).map(|&global| split_symver(resolution.globals[global.index()].name()).0).collect()
    };
    crate::base::validate_dynstr_growth(
        symbols.dynstr.len(),
        names
            .iter()
            .map(|name| name.len())
            .chain(participating.iter().map(|global| split_symver(resolution.globals[global.index()].name()).0.len())),
        "dynamic symbol",
    )?;
    const RUN: usize = 4096;
    let mut offsets = Vec::with_capacity(names.len());
    {
        let mut next = symbols.dynstr.len();
        offsets.extend(names.iter().map(|name| {
            let offset = DynStringOffset::from_usize_unchecked(next);
            next += name.len() + 1;
            offset
        }));
        let start = symbols.dynstr.len();
        symbols.dynstr.reserve(next - start + (64 << 10));
        let mut bytes = &mut symbols.dynstr.spare_capacity_mut()[..next - start];
        let mut hashes = Hashes::with_capacity(names.len());
        let slots = &mut hashes.spare_capacity_mut()[..names.len()];
        // Split at run boundaries only. Within a run the names are contiguous,
        // so each worker can advance its own slice without rereading offsets.
        let mut runs = Vec::with_capacity(names.len().div_ceil(RUN));
        for (run, (chunk, slots)) in names.chunks(RUN).zip(slots.chunks_mut(RUN)).enumerate() {
            let end = offsets.get((run + 1) * RUN).map_or(next, |offset| offset.index());
            let (out, rest) = bytes.split_at_mut(end - offsets[run * RUN].index());
            runs.push((chunk, slots, out));
            bytes = rest;
        }
        assert!(bytes.is_empty());
        const AHEAD: usize = 8;
        par.iter_mut(&mut runs).for_each(|(names, slots, out)| {
            let mut out = &mut **out;
            for (index, (&name, slot)) in names.iter().zip(slots.iter_mut()).enumerate() {
                if let Some(ahead) = names.get(index + AHEAD) {
                    prefetch_read(*ahead);
                }
                out = write_name(out, name);
                slot.write(dynamic_symbol_hashes(name, policy.hash_style).into());
            }
            assert!(out.is_empty());
        });
        // SAFETY: equal-length name and hash chunks were filled together, and
        // every run consumed its whole byte slice including the NUL terminators.
        unsafe {
            hashes.set_len(names.len());
            symbols.dynstr.set_len(next);
        }
        symbols.hashes = Some(hashes);
    };
    let first_index = symbols.dynsyms.len() as u32 + 1;
    for (index, &global) in order.iter().enumerate() {
        symbols.map.insert(global, DynamicSymbolId::from_u32(first_index + index as u32));
    }
    symbols.dynsyms = order;
    symbols.name_offsets = offsets;
    Ok(())
}
fn build_small(
    symbols: &mut BuiltSymbols,
    resolution: &Resolution,
    participating: &[GlobalId],
    order: Vec<GlobalId>,
) -> Result<()> {
    crate::base::validate_dynstr_growth(
        symbols.dynstr.len(),
        order.iter().chain(participating).map(|global| split_symver(resolution.globals[global.index()].name()).0.len()),
        "dynamic symbol",
    )?;
    symbols.name_offsets.reserve(order.len());
    reserve_map(&mut symbols.map, order.len(), resolution.globals.len());
    for (index, &global) in order.iter().enumerate() {
        symbols.map.insert(global, DynamicSymbolId::from_u32(index as u32 + 1));
        symbols.name_offsets.push(DynStringOffset::from_usize_unchecked(symbols.dynstr.len()));
        let base = split_symver(resolution.globals[global.index()].name()).0;
        symbols.dynstr.extend_from_slice(base);
        symbols.dynstr.push(0);
    }
    symbols.dynsyms = order;
    Ok(())
}
fn insert_participating(
    symbols: &mut BuiltSymbols,
    resolution: &Resolution,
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
        let name = split_symver(resolution.globals[global.index()].name()).0;
        name_offsets.push(DynStringOffset::from_usize_unchecked(symbols.dynstr.len()));
        if symbols.hashes.is_some() {
            hashes.push(dynamic_symbol_hashes(name, hash_style).into());
        }
        symbols.dynstr.extend_from_slice(name);
        symbols.dynstr.push(0);
    }
    symbols.dynsyms.splice(insertion..insertion, participating.iter().copied());
    symbols.name_offsets.splice(insertion..insertion, name_offsets);
    symbols.map = DynsymMap::default();
    if let Some(cache) = &mut symbols.hashes {
        cache.splice(insertion..insertion, hashes);
        symbols.map.make_dense(resolution.globals.len());
    } else {
        reserve_map(&mut symbols.map, symbols.dynsyms.len(), resolution.globals.len());
    }
    for (index, &global) in symbols.dynsyms.iter().enumerate() {
        symbols.map.insert(global, DynamicSymbolId::from_u32(index as u32 + 1));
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

#[inline]
fn write_name<'a>(out: &'a mut [std::mem::MaybeUninit<u8>], name: &[u8]) -> &'a mut [std::mem::MaybeUninit<u8>] {
    let (entry, tail) = out.split_at_mut(name.len() + 1);
    let (nul, bytes) = entry.split_last_mut().unwrap();
    bytes.write_copy_of_slice(name);
    nul.write(0);
    tail
}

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
