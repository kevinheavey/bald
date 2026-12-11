//! Resource-bounded hashing of shared-library demand catalogs.
pub mod object;
pub mod summary;
use bald_dynamic::SharedObject;
use bald_input_name::NameHashKeys;
use bald_par::ParIteratorExt;
use bald_resolve_types::name_confirm;
use rayon::prelude::*;
/// An input's matches against `names` (through `renames`), as references
/// from a plugin when `plugin`.
pub fn scan_input(
    keys: &NameHashKeys,
    view: bald_resolve_extract_types::ExtractionView<'_, '_>,
    plugin: bool,
    (names, renames): (&bald_resolve_demand_state::catalog::Names, &object::Renames),
) -> Vec<(usize, bald_resolve_extract_types::demand::Kind)> {
    use bald_resolve_extract_types::ExtractionView;
    let mut hits = Vec::new();
    match view {
        ExtractionView::Object(object) => {
            object::scan_object(keys, object, (names, renames), &mut hits);
            if plugin {
                bald_resolve_extract_types::demand::plugin_references(&mut hits);
            }
        }
        ExtractionView::Summary { syms, meta, .. } if plugin => {
            summary::scan::<true>(keys, syms.rows(), meta, names, renames, &mut hits);
        }
        ExtractionView::Summary { syms, meta, .. } => {
            summary::scan::<false>(keys, syms.rows(), meta, names, renames, &mut hits)
        }
        ExtractionView::Dso(_) => {}
    }
    hits
}
pub fn selected(total: usize, largest: usize) -> bool {
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        if largest < 32_768 || total > 1 << 20 || rayon::current_thread_index().is_none() {
            return false;
        }
        let workers = rayon::current_num_threads();
        if workers != 8 {
            return false;
        }
        let topology = bald_pool_topology::TopologySnapshot::current();
        let shape = (topology.logical_cpus(), topology.logical_per_core(), topology.performance_cores());
        if shape != (8, 1, None) {
            return false;
        }
        let inherited = bald_pool_topology::inherited_cpus()
            .map_or_else(|| bald_pool_topology::affinity_topology().map(|(n, _)| n), |cpus| Some(cpus.len()));
        if inherited != Some(8) {
            return false;
        }
        class::<8>(total, largest, shape, inherited, bald_pool_topology::cache::shared_last_level_bytes())
    }
    #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
    {
        let _ = (total, largest);
        false
    }
}
#[cfg(any(test, all(target_os = "linux", target_arch = "x86_64")))]
fn class<const WORKERS: usize>(
    total: usize,
    largest: usize,
    topology: (usize, usize, Option<usize>),
    inherited: Option<usize>,
    cache: Option<usize>,
) -> bool {
    largest >= 32_768
        && total <= 1 << 20
        && WORKERS == 8
        && topology == (8, 1, None)
        && inherited == Some(8)
        && cache.is_some_and(|bytes| (16 << 20..=32 << 20).contains(&bytes))
}
// Keep parallel machinery off the ordinary small-library path. Both collects
// are indexed: serial insertion sees precisely the original library/key order.
#[inline(never)]
pub fn hashes(keys: &NameHashKeys, libraries: &[&SharedObject<'_>]) -> Vec<Vec<(u64, usize)>> {
    bald_par::temp_root(|par| {
        par.iter(libraries)
            .map_par(|par, dso| {
                if let Some(confirms) = dso.defs.confirms(par, keys) {
                    return dso.defs.keys().zip(confirms).map(|(name, &confirm)| (confirm, name.len())).collect();
                }
                let names: Vec<_> = dso.defs.keys().copied().collect();
                par.iter(&names).with_min_len(256).map(|&name| (name_confirm(keys, name), name.len())).collect()
            })
            .collect()
    })
}
#[cfg(test)]
mod tests {
    use super::class;

    #[test]
    fn bounded_compact_route_preserves_other_resources() {
        assert!(class::<8>(200_000, 100_000, (8, 1, None), Some(8), Some(16 << 20)));
        fn rejects_workers<const WORKERS: usize>() {
            assert!(!class::<WORKERS>(200_000, 100_000, (8, 1, None), Some(8), Some(16 << 20)));
        }
        rejects_workers::<1>();
        rejects_workers::<2>();
        rejects_workers::<4>();
        rejects_workers::<6>();
        rejects_workers::<16>();
        rejects_workers::<32>();
        for (total, largest, topology, inherited, cache) in [
            (200_000, 32_767, (8, 1, None), Some(8), Some(16 << 20)),
            ((1 << 20) + 1, 100_000, (8, 1, None), Some(8), Some(16 << 20)),
            (200_000, 100_000, (8, 2, None), Some(8), Some(16 << 20)),
            (200_000, 100_000, (32, 2, None), Some(8), Some(96 << 20)),
            (200_000, 100_000, (8, 1, Some(4)), Some(8), Some(16 << 20)),
            (200_000, 100_000, (8, 1, None), Some(4), Some(16 << 20)),
            (200_000, 100_000, (8, 1, None), Some(8), None),
            (200_000, 100_000, (8, 1, None), Some(8), Some(8 << 20)),
            (200_000, 100_000, (8, 1, None), Some(8), Some(96 << 20)),
        ] {
            assert!(!class::<8>(total, largest, topology, inherited, cache));
        }
    }
}
