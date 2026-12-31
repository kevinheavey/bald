//! Moving the trait to the borrow can turn a closure's capture of *arg
//! into a capture of arg. Account only for immutable references to the
//! original parameter used by a synchronous, local callback.
use super::*;
use rustc_middle::hir::place::{PlaceBase, ProjectionKind};

pub(super) fn collect(tcx: TyCtxt<'_>, idx: &mut Index) {
    let mut checked = HashSet::new();
    for owner in tcx.hir_body_owners() {
        let root = tcx.typeck_root_def_id_local(owner).to_def_id();
        let Some(selected) = idx.inputs.get(&root) else { continue };
        let hir::Node::Expr(e) = tcx.hir_node_by_def_id(owner) else { continue };
        let ExprKind::Closure(c) = e.kind else { continue };
        if c.kind != hir::ClosureKind::Closure {
            continue;
        }
        let closure = owner.to_def_id();
        for (slot, cap) in tcx.closure_captures(owner).iter().enumerate() {
            let PlaceBase::Upvar(key) = cap.place.base else { continue };
            let Some(arg) = tcx
                .hir_body_owned_by(root.expect_local())
                .params
                .iter()
                .position(|p| p.pat.hir_id == key.var_path.hir_id)
            else {
                continue;
            };
            let p = match (idx.after, *cap.place.base_ty.kind(), cap.place.projections.as_slice()) {
                (false, ty::Ref(_, t, hir::Mutability::Not), [d])
                    if matches!(d.kind, ProjectionKind::Deref) && t == d.ty =>
                {
                    t
                }
                (true, ty::Param(_), []) => cap.place.base_ty,
                _ => continue,
            };
            let ty::Param(p) = p.kind() else { continue };
            if !selected.contains(&p.index)
                || !matches!(cap.info.capture_kind, ty::UpvarCapture::ByRef(ty::BorrowKind::Immutable))
            {
                continue;
            }
            let Some((target, position)) = argument(tcx, tcx.typeck(owner), e) else {
                reject(tcx, closure, "captured input outside a direct callback");
                continue;
            };
            if !idx.methods.contains(&target)
                || !matches!(c.capture_clause, hir::CaptureBy::Ref)
                || !c.explicit_captures.is_empty()
                || consumer(tcx, idx, &mut checked, target, position).is_none()
            {
                reject(tcx, closure, "callback may observe a borrowed capture");
                continue;
            }
            println!("capture\t{}\t{slot}\t{arg}\t{}\t{}\t{position}", path(tcx, closure), p.index, path(tcx, target));
            idx.captures.entry(closure).or_default().insert(slot);
        }
    }
}

fn argument<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &hir::Expr<'tcx>) -> Option<(DefId, usize)> {
    if !ck.expr_adjustments(e).is_empty() {
        return None;
    }
    let hir::Node::Expr(parent) = tcx.parent_hir_node(e.hir_id) else { return None };
    let (target, args, offset) = match parent.kind {
        ExprKind::MethodCall(_, _, args, _) => (ck.type_dependent_def_id(parent.hir_id)?, args, 1),
        ExprKind::Call(f, args) => {
            let ExprKind::Path(ref q) = f.kind else { return None };
            let Res::Def(DefKind::Fn | DefKind::AssocFn, id) = ck.qpath_res(q, f.hir_id) else { return None };
            (id, args, 0)
        }
        _ => return None,
    };
    Some((target, args.iter().position(|x| x.hir_id == e.hir_id)? + offset))
}

fn consumer(
    tcx: TyCtxt<'_>,
    idx: &Index,
    seen: &mut HashSet<(DefId, usize)>,
    target: DefId,
    slot: usize,
) -> Option<()> {
    if !seen.insert((target, slot)) {
        return Some(());
    }
    let local = target.as_local()?;
    let sig = tcx.fn_sig(target).instantiate_identity().skip_norm_wip().skip_binder();
    let ty::Param(f) = sig.inputs().get(slot)?.kind() else { return None };
    let param = tcx.generics_of(target).own_params.iter().find(|p| p.index == f.index)?;
    let once = tcx.lang_items().fn_once_trait()?;
    if !tcx.param_env(target).caller_bounds().filter_map(|p| p.as_trait_clause()).any(|clause| {
        let tr = clause.skip_binder();
        tr.polarity == ty::ClausePolarity::Positive
            && tr.trait_ref.def_id == once
            && matches!(tr.trait_ref.self_ty().kind(),ty::Param(p) if p==f)
    }) {
        return None;
    }
    if idx.methods.contains(&target) && idx.traits.contains(&tcx.parent(target)) {
        let mut any = false;
        for &method in &idx.methods {
            if tcx.associated_item(method).trait_item_def_id() == Some(target) {
                any = true;
                consumer(tcx, idx, seen, method, slot)?;
            }
        }
        return any.then_some(());
    }
    if tcx.def_kind(target) != DefKind::Fn && !idx.methods.contains(&target) {
        return None;
    }
    let body = tcx.hir_maybe_body_owned_by(local)?;
    let pat = body.params.get(slot)?.pat;
    let hir::PatKind::Binding(_, binding, _, None) = pat.kind else { return None };
    let mut uses = Uses { tcx, ck: tcx.typeck(local), param: param.def_id, binding, ok: true, forward: vec![] };
    uses.visit_body(body);
    if !uses.ok {
        return None;
    }
    for (next, position) in uses.forward {
        consumer(tcx, idx, seen, next, position)?;
    }
    Some(())
}

// Every reference to the value must invoke it or hand it, by value,
// to another checked local consumer. Don't allow reflection on F,
// opaque forwarding, or nested bodies that can hide another use.
struct Uses<'tcx> {
    tcx: TyCtxt<'tcx>,
    ck: &'tcx TypeckResults<'tcx>,
    param: DefId,
    binding: hir::HirId,
    ok: bool,
    forward: Vec<(DefId, usize)>,
}
impl<'tcx> Visitor<'tcx> for Uses<'tcx> {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        match e.kind {
            ExprKind::Closure(..) | ExprKind::ConstBlock(..) => self.ok = false,
            ExprKind::Path(ref q) if self.ck.qpath_res(q, e.hir_id) == Res::Local(self.binding) => {
                if let hir::Node::Expr(call) = self.tcx.parent_hir_node(e.hir_id)
                    && let ExprKind::Call(f, _) = call.kind
                    && f.hir_id == e.hir_id
                    && let Some(id) = self.ck.type_dependent_def_id(call.hir_id)
                    && self.tcx.trait_of_assoc(id) == self.tcx.lang_items().fn_once_trait()
                {
                    // A direct callback. Nothing else can inspect its layout.
                } else if let Some(dest) = argument(self.tcx, self.ck, e) {
                    self.forward.push(dest);
                } else {
                    self.ok = false;
                }
            }
            _ => {}
        }
        intravisit::walk_expr(self, e)
    }
    fn visit_path(&mut self, p: &hir::Path<'tcx>, _id: hir::HirId) {
        if matches!(p.res,Res::Def(_,d) if d==self.param) {
            self.ok = false;
        }
        intravisit::walk_path(self, p)
    }
}
