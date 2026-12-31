//! Inventory the callers of a private, single-argument AsRef adapter.
//! Only specialize if every reference is a direct call with a slice.
//! The same inventory runs after specialization and must stay identical.
use super::{DefKind, ExprKind, LocalDefId, Span, TyCtxt, TypeckResults, box_slice, hir, location, ty};
use hir::{Mutability::Not, def_id::DefId};
use rustc_span::sym;
use std::collections::HashMap;

#[derive(Default)]
pub struct Capture<'tcx> {
    candidates: HashMap<DefId, Adapter<'tcx>>,
    bindings: HashMap<hir::HirId, DefId>,
}

struct Adapter<'tcx> {
    def: Span,
    arg: ty::Ty<'tcx>,
    generic: bool,
    view: Option<Span>,
    calls: Vec<(Span, ty::Ty<'tcx>)>,
    bad: bool,
}

fn shared_byte_slice<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> bool {
    matches!(*t.kind(), ty::Ref(_, bytes, Not) if bytes == ty::Ty::new_slice(tcx, tcx.types.u8))
}

impl<'tcx> Capture<'tcx> {
    pub fn register(&mut self, tcx: TyCtxt<'tcx>, owner: LocalDefId) -> Option<()> {
        if tcx.def_kind(owner) != DefKind::AssocFn || tcx.visibility(owner).is_public() {
            return None;
        }
        let id = owner.to_def_id();
        let (parent, DefKind::Impl { of_trait: false }) = tcx.assoc_parent(id)? else { return None };
        let def = tcx.def_ident_span(owner)?;
        let [p] = tcx.hir_body_owned_by(owner).params else { return None };
        let hir::PatKind::Binding(hir::BindingMode::NONE, binding, _, None) = p.pat.kind else { return None };
        if def.from_expansion() || tcx.codegen_fn_attrs(owner).contains_extern_indicator() || tcx.is_const_fn(owner) {
            return None;
        }
        let ty::Ref(_, arg, Not) = *tcx.typeck(owner).pat_ty(p.pat).kind() else { return None };
        let generic = match *arg.kind() {
            ty::Param(t) if t.index as usize == tcx.generics_of(parent).count() => true,
            ty::Slice(item) if item == tcx.types.u8 => false,
            _ => return None,
        };
        if tcx.generics_of(owner).count() != tcx.generics_of(parent).count() + usize::from(generic) {
            return None;
        }
        self.candidates.insert(id, Adapter { def, arg, generic, view: None, calls: Vec::new(), bad: false });
        self.bindings.insert(binding, id);
        Some(())
    }

    pub fn inspect(
        &mut self,
        tcx: TyCtxt<'tcx>,
        ck: &TypeckResults<'tcx>,
        e: &'tcx hir::Expr<'tcx>,
        def: Option<DefId>,
    ) {
        if self.candidates.is_empty() {
            return;
        }
        if let Some(target) = box_slice::binding(ck, e).and_then(|local| self.bindings.get(&local)) {
            let adapter = self.candidates.get_mut(target).unwrap();
            if let hir::Node::Expr(parent) = tcx.parent_hir_node(e.hir_id)
                && let ExprKind::MethodCall(seg, receiver, [], _) = parent.kind
                && receiver.hir_id == e.hir_id
                && !parent.span.from_expansion()
                && !seg.ident.span.from_expansion()
                && let Some(item) = ck.type_dependent_def_id(parent.hir_id)
                && tcx.item_name(item) == sym::as_ref
                && tcx.trait_of_assoc(item).is_some_and(|tr| tcx.is_diagnostic_item(sym::AsRef, tr))
                && ck.node_args(parent.hir_id).type_at(0) == adapter.arg
                && ck.node_args(parent.hir_id).type_at(1) == ty::Ty::new_slice(tcx, tcx.types.u8)
                && shared_byte_slice(tcx, ck.expr_ty(parent))
                && adapter.view.is_none()
            {
                adapter.view = Some(seg.ident.span);
            } else {
                adapter.bad = true;
            }
        }
        if let Some(adapter) = def.and_then(|id| self.candidates.get_mut(&id)) {
            if let hir::Node::Expr(parent) = tcx.parent_hir_node(e.hir_id)
                && let ExprKind::Call(f, [value]) = parent.kind
                && f.hir_id == e.hir_id
                && !parent.span.from_expansion()
                && !e.span.from_expansion()
                && shared_byte_slice(tcx, ck.expr_ty(value))
                && shared_byte_slice(tcx, ck.expr_ty_adjusted(value))
                && (!adapter.generic
                    || ck.node_args(e.hir_id).types().next_back() == Some(ty::Ty::new_slice(tcx, tcx.types.u8)))
            {
                adapter.calls.push((e.span, ck.expr_ty(parent)));
            } else {
                adapter.bad = true;
            }
        }
    }

    pub fn finish(self, tcx: TyCtxt<'tcx>) {
        for (id, adapter) in self.candidates {
            let Some(view) = adapter.view else { continue };
            if adapter.bad || adapter.calls.is_empty() {
                continue;
            }
            let kind = if adapter.generic { "slice_adapter" } else { "slice_adapter_concrete" };
            let at = location(tcx, adapter.def);
            // --test changes the crate identity. Compare the local path
            // and declaration location across the two compilations.
            let name = tcx.def_path(id).to_string_no_crate_verbose();
            for (site, ty) in adapter.calls {
                println!("{kind}\t{at}\t{name:?}\t{}\t{}\t{ty:?}", location(tcx, view), location(tcx, site));
            }
        }
    }
}
