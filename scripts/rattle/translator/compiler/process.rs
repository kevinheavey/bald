//! Identify a borrowed standard Child used only for its inherent id().
use super::{DefKind, ExprKind, Res, TyCtxt, TypeckResults, Visitor, box_slice, hir, intravisit, location, ty};
use hir::def_id::DefId;
use rustc_span::sym;

pub(super) fn process_type(tcx: TyCtxt<'_>, name: &str) -> Option<DefId> {
    let root = tcx.get_diagnostic_item(sym::HashMap)?.krate.as_def_id();
    let module = super::external_module(tcx, root, "process")?;
    tcx.module_children(module).iter().find_map(|item| match item.res {
        Res::Def(DefKind::Struct, id)
            if item.vis.is_public() && item.ident.name.as_str() == name && id.krate == root.krate =>
        {
            Some(id)
        }
        _ => None,
    })
}

struct Borrow<'tcx> {
    tcx: TyCtxt<'tcx>,
    ck: &'tcx TypeckResults<'tcx>,
    child: DefId,
    local: hir::HirId,
    calls: usize,
    rejected: bool,
}
impl<'tcx> Visitor<'tcx> for Borrow<'tcx> {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        // An ordinary call in this body does not account for a second
        // use in a nested body. Capturing the reference could expose
        // the opaque handle's layout or fields to the closure.
        if let ExprKind::Closure(closure) = e.kind
            && self.tcx.closure_captures(closure.def_id).iter().any(|capture| {
                matches!(capture.place.base, rustc_middle::hir::place::PlaceBase::Upvar(key)
                    if key.var_path.hir_id == self.local)
            })
        {
            self.rejected = true;
        }
        if box_slice::binding(self.ck, e) == Some(self.local) {
            if let hir::Node::Expr(parent) = self.tcx.parent_hir_node(e.hir_id)
                && let ExprKind::MethodCall(_, receiver, [], _) = parent.kind
                && !parent.span.from_expansion()
                && !e.span.from_expansion()
                && receiver.hir_id == e.hir_id
                && self.ck.expr_ty(parent) == self.tcx.types.u32
                && let Some(id) = self.ck.type_dependent_def_id(parent.hir_id)
                && self.tcx.item_name(id).as_str() == "id"
                && self.tcx.trait_of_assoc(id).is_none()
                && let Some(imp) = self.tcx.impl_of_assoc(id)
                && self.tcx.inherent_impls(self.child).contains(&imp)
            {
                self.calls += 1;
            } else {
                self.rejected = true;
            }
        }
        intravisit::walk_expr(self, e);
    }
}

pub(super) fn inspect(tcx: TyCtxt<'_>) {
    let Some(child) = process_type(tcx, "Child") else { return };
    for owner in tcx.hir_body_owners() {
        if !matches!(tcx.def_kind(owner), DefKind::Fn | DefKind::AssocFn) {
            continue;
        }
        let Some(decl) = tcx.hir_node_by_def_id(owner).fn_decl() else { continue };
        let body = tcx.hir_body_owned_by(owner);
        for (index, (input, param)) in decl.inputs.iter().zip(body.params).enumerate() {
            let hir::TyKind::Ref(_, mt) = input.kind else { continue };
            if !matches!(mt.ty.kind, hir::TyKind::Path(_)) {
                continue;
            }
            let ck = tcx.typeck(owner);
            let ty::Ref(_, pointee, hir::Mutability::Not) = *ck.pat_ty(param.pat).kind() else { continue };
            if !matches!(*pointee.kind(), ty::Adt(adt, _) if adt.did()==child) {
                continue;
            }
            let hir::PatKind::Binding(hir::BindingMode::NONE, local, _, None) = param.pat.kind else { continue };
            let mut borrow = Borrow { tcx, ck, child, local, calls: 0, rejected: false };
            borrow.visit_expr(body.value);
            let place = location(tcx, mt.ty.span);
            let signature = tcx.fn_sig(owner).instantiate_identity().skip_norm_wip().skip_binder();
            if borrow.calls > 0
                && !borrow.rejected
                && !input.span.from_expansion()
                && signature.abi() == rustc_abi::ExternAbi::Rust
                && !tcx.codegen_fn_attrs(owner).contains_extern_indicator()
            {
                println!(
                    "child_borrow\t{place}\t{}\t{}\t{}\t{index}",
                    location(tcx, mt.ty.span.shrink_to_hi()),
                    borrow.calls,
                    tcx.def_path(owner.to_def_id()).to_string_no_crate_verbose()
                );
            } else {
                println!("child_refuse\t{place}");
            }
        }
    }
}
