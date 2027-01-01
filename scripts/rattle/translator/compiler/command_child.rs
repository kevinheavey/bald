//! Discover owned children at the standard spawn call. Every use must
//! be a checked method or a shared borrow of this exact local. A Rust
//! Child's fields and representation aren't exposed by the opaque type.
use super::*;

impl<'tcx> Commands<'tcx> {
    pub(super) fn spawn(&mut self, ck: &TypeckResults<'tcx>, call: &'tcx hir::Expr<'tcx>) -> Option<&'static str> {
        let tcx = self.types.tcx;
        let (pat, how) = if let hir::Node::Expr(parent) = tcx.parent_hir_node(call.hir_id)
            && let ExprKind::MethodCall(_, receiver, [], _) = parent.kind
            && receiver.hir_id == call.hir_id
            && !parent.span.from_expansion()
            && ck.expr_adjustments(call).is_empty()
            && ck.expr_adjustments(parent).is_empty()
            && let Some(def) = ck.type_dependent_def_id(parent.hir_id)
            && self.inherent(def, adt(ck.expr_ty(call))?)
            && tcx.item_name(def).as_str() == "unwrap"
            && adt(ck.expr_ty(parent)) == Some(self.types.child)
            && let hir::Node::LetStmt(decl) = tcx.parent_hir_node(parent.hir_id)
            && !decl.span.from_expansion()
            && decl.init?.hir_id == parent.hir_id
            && decl.ty.is_none()
            && decl.els.is_none()
        {
            (decl.pat, "unwrap")
        } else {
            self.try_binding(ck, call, self.types.child)?
        };
        let hir::PatKind::Binding(hir::BindingMode::NONE | hir::BindingMode::MUT, local, _, None) = pat.kind else {
            return None;
        };
        if pat.span.from_expansion() || self.children.insert(local, (pat.span, 0)).is_some() {
            return None;
        }
        Some(how)
    }

    fn child_use(&mut self, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>, local: HirId) -> Option<()> {
        let tcx = self.types.tcx;
        if e.span.from_expansion()
            || tcx.hir_enclosing_body_owner(local) != tcx.hir_enclosing_body_owner(e.hir_id)
            || adt(ck.expr_ty(e).peel_refs()) != Some(self.types.child)
            || (adt(ck.expr_ty(e)) != Some(self.types.child) && !self.store.readers.contains(&local))
        {
            return None;
        }
        let hir::Node::Expr(parent) = tcx.parent_hir_node(e.hir_id) else { return None };
        if parent.span.from_expansion() {
            return None;
        }
        match parent.kind {
            ExprKind::Call(..) if !self.store.readers.contains(&local) => {
                self.store_child(ck, e, parent)?;
            }
            ExprKind::MethodCall(seg, receiver, [], _)
                if receiver.hir_id == e.hir_id && !seg.ident.span.from_expansion() =>
            {
                let def = ck.type_dependent_def_id(parent.hir_id)?;
                if !self.inherent(def, self.types.child) {
                    return None;
                }
                let name = tcx.item_name(def);
                let how = match name.as_str() {
                    "id" | "kill" => "Child",
                    "wait" if self.store.readers.contains(&local) && self.reaped.waits.remove(&parent.hir_id) => {
                        "return"
                    }
                    "wait" => self.result_test(ck, parent).or_else(|| self.try_status(ck, parent))?,
                    _ => return None,
                };
                println!("command_method\t{}\t{name}\t{how}", location(tcx, seg.ident.span));
            }
            ExprKind::AddrOf(hir::BorrowKind::Ref, hir::Mutability::Not, inner)
                if inner.hir_id == e.hir_id
                    && !self.store.readers.contains(&local)
                    && ck.expr_adjustments(e).is_empty()
                    && (ck.expr_adjustments(parent).is_empty() || super::super::shared_reborrow(tcx, ck, parent)) =>
            {
                let hir::Node::Expr(call) = tcx.parent_hir_node(parent.hir_id) else { return None };
                let (target, index) = self.borrow_target(ck, call, parent)?;
                let sig = tcx.fn_sig(target).instantiate_identity().skip_norm_wip().skip_binder();
                if !matches!(*sig.inputs().get(index)?.kind(),ty::Ref(_, v, hir::Mutability::Not) if adt(v)==Some(self.types.child))
                {
                    return None;
                }
                self.borrow_fact(parent, false, target, index, "child_id");
            }
            _ => return None,
        }
        Some(())
    }

    pub(super) fn inspect_children(&mut self) {
        if self.children.is_empty() {
            return;
        }
        struct Uses<'a, 'tcx> {
            c: &'a mut Commands<'tcx>,
            ck: &'tcx TypeckResults<'tcx>,
        }
        impl<'tcx> Visitor<'tcx> for Uses<'_, 'tcx> {
            fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
                if let Some(local) = box_slice::binding(self.ck, e)
                    && let Some((_, count)) = self.c.children.get_mut(&local)
                {
                    *count += 1;
                    if self.c.child_use(self.ck, e, local).is_none() {
                        self.c.refuse("child process escapes or has an unsupported use", e.span);
                    }
                }
                intravisit::walk_expr(self, e);
            }
        }
        let tcx = self.types.tcx;
        for owner in tcx.hir_body_owners() {
            Uses { c: self, ck: tcx.typeck(owner) }.visit_body(tcx.hir_body_owned_by(owner));
        }
        for (span, count) in self.children.values() {
            if *count == 0 {
                self.refuse("unused child process", *span);
            }
        }
    }
}
