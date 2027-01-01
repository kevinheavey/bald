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

// Only the executable owns the process allocator. rustc consumes
// #[global_allocator] during expansion. Inspect the four functions it
// actually emitted and their selected implementations, not the spelling
// of the static's type or its initializer.
pub struct Entry;

impl super::Callbacks for Entry {
    fn after_analysis<'tcx>(&mut self, _: &super::Compiler, tcx: TyCtxt<'tcx>) -> super::Compilation {
        inspect(tcx);
        if tcx.has_global_allocator(LOCAL_CRATE) {
            for item in tcx.hir_free_items() {
                let owner = item.owner_id.def_id;
                if tcx.def_kind(owner) == DefKind::Fn
                    && tcx.hir_attrs(hir::HirId::make_owner(owner)).iter().any(|a| {
                        matches!(
                            a,
                            rustc_attr_ir::Attribute::Parsed(rustc_attr_ir::AttributeKind::RustcStdInternalSymbol)
                        )
                    })
                    && let Some(record) = selection(tcx, owner)
                {
                    println!("{record}");
                }
            }
        }
        super::startup::inspect(tcx);
        super::process_inputs::inspect(tcx);
        println!("entry-complete");
        super::Compilation::Stop
    }
}

fn selection(tcx: TyCtxt<'_>, owner: hir::def_id::LocalDefId) -> Option<String> {
    use super::{ExprKind, ty};
    let shim = tcx.item_name(owner.to_def_id());
    let op = shim.as_str().strip_prefix("__rust_")?;
    let arity = match op {
        "alloc" | "alloc_zeroed" => 2,
        "dealloc" => 3,
        "realloc" => 4,
        _ => return None,
    };
    let body = tcx.hir_body_owned_by(owner);
    let ExprKind::Block(block, None) = body.value.kind else { return None };
    let ExprKind::Call(f, operands) = block.expr?.kind else { return None };
    let ExprKind::AddrOf(hir::BorrowKind::Ref, hir::Mutability::Not, object) = operands.first()?.kind else {
        return None;
    };
    let ExprKind::Path(ref q) = object.kind else { return None };
    let ck = tcx.typeck(owner);
    let Res::Def(DefKind::Static { mutability: hir::Mutability::Not, nested: false, .. }, id) =
        ck.qpath_res(q, object.hir_id)
    else {
        return None;
    };
    let ty::Adt(adt, params) = *ck.expr_ty(object).kind() else { return None };
    let ty::FnDef(method, args) = *ck.expr_ty(f).kind() else { return None };
    let args = args.skip_binder();
    let tr = binding(tcx, sym::From, "GlobalAlloc", DefKind::Trait)?;
    if !block.stmts.is_empty()
        || operands.len() != arity
        || !f.span.from_expansion()
        || !id.is_local()
        || !tcx.parent(id).is_crate_root()
        || tcx.def_span(id).from_expansion()
        || adt.did().is_local()
        || !params.is_empty()
        || !adt.is_struct()
        || tcx.trait_of_assoc(method) != Some(tr)
        || tcx.item_name(method).as_str() != op
        || args.len() != 1
        || args[0].as_type()? != ck.expr_ty(object)
    {
        return None;
    }
    let env = ty::TypingEnv::post_analysis(tcx, owner);
    let target = ty::Instance::try_resolve(tcx, env, method, args).ok()??.def_id();
    let implementation = tcx.impl_of_assoc(target)?;
    if target.krate != adt.did().krate || tcx.impl_trait_ref(implementation).skip_binder().def_id != tr {
        return None;
    }
    Some(format!(
        "allocation\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
        location(tcx, tcx.def_span(id)),
        tcx.item_name(id),
        tcx.crate_name(target.krate),
        tcx.def_path(adt.did()).to_string_no_crate_verbose(),
        tcx.def_path(implementation).to_string_no_crate_verbose(),
        op,
        tcx.def_path(target).to_string_no_crate_verbose()
    ))
}
