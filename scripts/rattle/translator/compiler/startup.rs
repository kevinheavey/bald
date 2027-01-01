//! An ELF startup entry is a retained pointer, not a Rust call at the
//! beginning of main. Check its evaluated value before emitting the slot.
use super::{DefKind, ExprKind, LocalDefId, Res, TyCtxt, Visitor, hir, imports, intravisit, location, ty};
use hir::def_id::DefId;
use rustc_abi::ExternAbi;
use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags as Flags;

fn simple(tcx: TyCtxt<'_>, f: DefId, abi: ExternAbi) -> bool {
    if !f.is_local()
        || tcx.def_kind(f) != DefKind::Fn
        || tcx.is_foreign_item(f)
        || tcx.visibility(f).is_public()
        || tcx.generics_of(f).count() != 0
        || tcx.def_span(f).from_expansion()
        || tcx.codegen_fn_attrs(f).contains_extern_indicator()
    {
        return false;
    }
    let sig = tcx.fn_sig(f).instantiate_identity().skip_norm_wip().skip_binder();
    sig.abi() == abi && !sig.c_variadic() && sig.safety().is_safe() && sig.inputs().is_empty() && sig.output().is_unit()
}

fn callback(tcx: TyCtxt<'_>, owner: LocalDefId) -> Option<String> {
    let id = owner.to_def_id();
    let attrs = tcx.codegen_fn_attrs(id);
    if attrs.link_section?.as_str() != ".init_array"
        || !(attrs.flags == Flags::USED_LINKER || attrs.flags == Flags::USED_COMPILER)
        || attrs.contains_extern_indicator()
        || attrs.linkage.is_some()
        || attrs.symbol_name.is_some()
        || tcx.visibility(id).is_public()
        || !matches!(tcx.def_kind(id), DefKind::Static { mutability: hir::Mutability::Not, nested: false, .. })
    {
        return None;
    }
    let expr = tcx.hir_body_owned_by(owner).value;
    let ExprKind::Path(ref path) = expr.kind else { return None };
    let ck = tcx.typeck(owner);
    let Res::Def(DefKind::Fn, f) = ck.qpath_res(path, expr.hir_id) else { return None };
    let ty = tcx.type_of(id).instantiate_identity().skip_norm_wip();
    if !simple(tcx, f, ExternAbi::C { unwind: false })
        || !matches!(ty.kind(), ty::FnPtr(..))
        || ty.fn_sig(tcx) != tcx.fn_sig(f).instantiate_identity().skip_norm_wip()
        || ck.expr_ty_adjusted(expr) != ty
        || expr.span.from_expansion()
    {
        return None;
    }
    imports::check_pointer(tcx, id, f)?;
    Some(format!(
        "startup-slot\t{}\t{}\t{}\t{}",
        location(tcx, tcx.def_ident_span(id)?),
        tcx.item_name(id),
        location(tcx, tcx.def_ident_span(f)?),
        tcx.def_path_str(f)
    ))
}

// Rattle reserves main even in a library. Renaming the direct entry is
// safe only when no path in this crate, including a macro, names it.
struct References<'tcx> {
    tcx: TyCtxt<'tcx>,
    entry: DefId,
    found: bool,
}

impl<'tcx> Visitor<'tcx> for References<'tcx> {
    type NestedFilter = rustc_middle::hir::nested_filter::All;
    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.tcx
    }
    fn visit_path(&mut self, path: &hir::Path<'tcx>, _: hir::HirId) {
        if matches!(path.res, Res::Def(_, id) if id == self.entry) {
            self.found = true;
        }
        intravisit::walk_path(self, path);
    }
}

pub(super) fn inspect(tcx: TyCtxt<'_>) {
    let mut active = false;
    let mut main = None;
    for item in tcx.hir_free_items() {
        let owner = item.owner_id.def_id;
        let id = owner.to_def_id();
        if !matches!(tcx.def_kind(id), DefKind::Static { .. } | DefKind::Fn) {
            continue;
        }
        if tcx.codegen_fn_attrs(id).link_section.is_some() {
            active = true;
            println!("{}", callback(tcx, owner).as_deref().unwrap_or("startup-unsupported"));
        }
        if tcx.def_kind(id) == DefKind::Fn
            && tcx.parent(id).is_crate_root()
            && tcx.item_name(id).as_str() == "main"
            && !tcx.def_span(id).from_expansion()
        {
            main = Some(id);
        }
    }
    if !active {
        return;
    }
    if let Some(id) = main
        && simple(tcx, id, ExternAbi::Rust)
        && let Some(span) = tcx.def_ident_span(id)
        && let Some((entry, _)) = tcx.entry_fn(())
        && (id == entry || tcx.sess.opts.test)
    {
        let mut refs = References { tcx, entry: id, found: false };
        tcx.hir_walk_toplevel_module(&mut refs);
        if !refs.found {
            println!("startup-entry\t{}", location(tcx, span));
            return;
        }
    }
    println!("startup-unsupported");
}
