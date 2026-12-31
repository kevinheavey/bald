//! Resolve the platform allocator in the selected standard library. In
//! particular, do not treat user-defined items with the same names as it.
use super::{DefKind, Res, TyCtxt, hir, location};
use hir::def_id::{DefId, LOCAL_CRATE};
use rustc_span::sym;

fn binding(tcx: TyCtxt<'_>, origin: rustc_span::Symbol, name: &str, kind: DefKind) -> Option<DefId> {
    let root = tcx.get_diagnostic_item(origin)?.krate.as_def_id();
    let alloc = super::external_module(tcx, root, "alloc")?;
    tcx.module_children(alloc).iter().find_map(|item| {
        if item.vis.is_public()
            && item.ident.name.as_str() == name
            && let Res::Def(k, id) = item.res
            && k == kind
            && id.krate == root.krate
        {
            Some(id)
        } else {
            None
        }
    })
}

pub fn inspect(tcx: TyCtxt<'_>) {
    if tcx.has_global_allocator(LOCAL_CRATE) {
        println!("system_installed");
    }
    let allocator = binding(tcx, sym::From, "GlobalAlloc", DefKind::Trait);
    let system = binding(tcx, sym::HashMap, "System", DefKind::Struct);
    let mut found = false;
    for id in tcx.hir_free_items() {
        let item = tcx.hir_item(id);
        let def = id.owner_id.to_def_id();
        if matches!(tcx.def_kind(def), DefKind::Impl { of_trait: true })
            && Some(tcx.impl_trait_ref(def).skip_binder().def_id) == allocator
        {
            let methods = tcx
                .associated_items(def)
                .in_definition_order()
                .filter_map(|m| m.trait_item_def_id())
                .map(|m| tcx.item_name(m).to_string())
                .collect::<std::collections::BTreeSet<_>>();
            println!(
                "system_impl\t{}\t{}",
                location(tcx, item.span),
                methods.into_iter().collect::<Vec<_>>().join(",")
            );
            found = true;
        }
        let hir::ItemKind::Use(tree) = item.kind else { continue };
        // Other imports may re-export one of these bindings locally. Only
        // redirect the use that introduces it from the standard library.
        if !tree.prefix.segments.iter().any(|s| matches!(s.ident.name.as_str(), "core" | "std")) {
            continue;
        }
        for res in tree.resolutions() {
            let Some(Res::Def(_, d)) = res.type_ns else { continue };
            let name = if Some(d) == allocator {
                "GlobalAlloc"
            } else if Some(d) == system {
                "System"
            } else {
                continue;
            };
            println!("system_import\t{}\t{name}", location(tcx, item.span));
            found = true;
        }
    }
    if found {
        println!("system_complete");
    }
}
