//! A process owns its output allocation in Rust. Keep it there across
//! String::from_utf8. A caller may borrow the decoded text, but it cannot
//! take the opaque String, inspect its layout, or hand it to another library.
use super::*;

impl<'tcx> Commands<'tcx> {
    pub(super) fn decode(
        &mut self,
        ck: &TypeckResults<'tcx>,
        field: &'tcx hir::Expr<'tcx>,
        call: &'tcx hir::Expr<'tcx>,
    ) -> Option<()> {
        let tcx = self.types.tcx;
        let ExprKind::Call(f, [arg]) = call.kind else { return None };
        let ExprKind::Path(ref path @ hir::QPath::TypeRelative(..)) = f.kind else { return None };
        let Res::Def(DefKind::AssocFn, fun) = ck.qpath_res(path, f.hir_id) else { return None };
        let &(string, _) = self.strings.iter().find(|(_, name)| *name == "String")?;
        if arg.hir_id != field.hir_id
            || !ck.expr_adjustments(arg).is_empty()
            || !self.inherent(fun, string)
            || tcx.item_name(fun).as_str() != "from_utf8"
            || [call, f, field].iter().any(|e| e.span.from_expansion())
        {
            return None;
        }
        let hir::Node::Expr(value) = tcx.parent_hir_node(call.hir_id) else { return None };
        let ExprKind::MethodCall(_, recv, [], _) = value.kind else { return None };
        let unwrap = ck.type_dependent_def_id(value.hir_id)?;
        let hir::Node::LetStmt(decl) = tcx.parent_hir_node(value.hir_id) else { return None };
        let hir::PatKind::Binding(hir::BindingMode::NONE, local, _, None) = decl.pat.kind else { return None };
        if recv.hir_id != call.hir_id
            || value.span.from_expansion()
            || decl.span.from_expansion()
            || tcx.item_name(unwrap).as_str() != "unwrap"
            || !self.inherent(unwrap, adt(ck.expr_ty(call))?)
            || adt(ck.expr_ty(value)) != Some(string)
            || !ck.expr_adjustments(value).is_empty()
            || decl.init?.hir_id != value.hir_id
            || decl.ty.is_some()
            || self.texts.insert(local, (decl.pat.span, 0, string)).is_some()
        {
            return None;
        }
        println!("command_decode\t{}\t{}", location(tcx, f.span), location(tcx, f.span.shrink_to_hi()));
        Some(())
    }

    pub(super) fn read_text(&mut self, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>, local: HirId) -> Option<()> {
        let tcx = self.types.tcx;
        let id = self.texts.get(&local)?.2;
        if e.span.from_expansion()
            || tcx.hir_enclosing_body_owner(local) != tcx.hir_enclosing_body_owner(e.hir_id)
            || adt(ck.expr_ty(e)) != Some(id)
        {
            return None;
        }
        let hir::Node::Expr(parent) = tcx.parent_hir_node(e.hir_id) else { return None };
        let kind = match parent.kind {
            ExprKind::MethodCall(_, receiver, [], _)
                if receiver.hir_id == e.hir_id && !parent.span.from_expansion() =>
            {
                let method = ck.type_dependent_def_id(parent.hir_id)?;
                let owner = tcx.impl_of_assoc(method)?;
                if tcx.trait_of_assoc(method).is_some()
                    || tcx.item_name(method).as_str() != "lines"
                    || !tcx.type_of(owner).instantiate_identity().skip_norm_wip().is_str()
                    || !matches!(ck.expr_ty_adjusted(e).kind(),ty::Ref(_,t,hir::Mutability::Not) if t.is_str())
                {
                    return None;
                }
                "lines"
            }
            ExprKind::AddrOf(_, hir::Mutability::Not, _)
                if ck.expr_adjustments(e).is_empty() && parent.span.from_expansion() =>
            {
                self.register_display(e, parent, id)?;
                "display"
            }
            _ => return None,
        };
        self.texts.get_mut(&local)?.1 += 1;
        println!("command_text\t{}\t{}\t{kind}", location(tcx, e.span), location(tcx, e.span.shrink_to_hi()));
        Some(())
    }
}
