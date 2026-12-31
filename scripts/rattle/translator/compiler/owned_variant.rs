//! Recognize consumption through an owned Box with the original
//! parameter still used in the failure arm. Look through one built-in
//! projection only. Recheck both projections after moving the binding.
use super::{DefKind, ExprKind, Res, TyCtxt, TypeckResults, Visitor, box_slice, hir, intravisit, location, ty};
use hir::{BindingMode, PatKind, def_id::DefId};
use ty::adjustment::{Adjust, DerefAdjustKind};

struct Read {
    param: hir::HirId,
    count: usize,
}
impl<'tcx> Visitor<'tcx> for Read {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        if let ExprKind::Path(hir::QPath::Resolved(_, p)) = e.kind
            && matches!(p.res,Res::Local(id) if id==self.param)
            && !e.span.from_expansion()
        {
            self.count += 1;
        }
        intravisit::walk_expr(self, e)
    }
}

fn variant<'tcx>(ck: &TypeckResults<'tcx>, p: &'tcx hir::Pat<'tcx>) -> Option<(DefId, &'tcx hir::Pat<'tcx>)> {
    let PatKind::TupleStruct(ref path, [payload], _) = p.kind else { return None };
    let Res::Def(DefKind::Ctor(..), ctor) = ck.qpath_res(path, p.hir_id) else { return None };
    if p.span.from_expansion() || payload.span.from_expansion() {
        return None;
    }
    Some((ctor, payload))
}

fn identify<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &TypeckResults<'tcx>,
    expr: &'tcx hir::Expr<'tcx>,
) -> Option<(&'static str, String)> {
    let ExprKind::If(cond, yes, Some(no)) = expr.kind else { return None };
    let ExprKind::Let(test) = cond.kind else { return None };
    let ExprKind::Block(block, None) = yes.kind else { return None };
    let (head, field) = variant(ck, test.pat)?;
    let (phase, place, pat) = match block.stmts {
        [] => ("move", test.init, field),
        [stmt] if let hir::StmtKind::Let(decl) = stmt.kind => {
            let ExprKind::AddrOf(hir::BorrowKind::Ref, hir::Mutability::Not, borrowed) = test.init.kind else {
                return None;
            };
            let (ctor, payload) = variant(ck, decl.pat)?;
            let value = decl.init?;
            if head != ctor
                || !matches!(field.kind, PatKind::Wild)
                || decl.els.is_none()
                || decl.ty.is_some()
                || stmt.span.from_expansion()
                || projection(ck, borrowed)? != projection(ck, value)?
            {
                return None;
            }
            ("guard", value, payload)
        }
        _ => return None,
    };
    let (root, container, storage, def, outer, inner) = projection(ck, place)?;
    let PatKind::Binding(BindingMode::NONE, id, name, None) = pat.kind else { return None };
    let value = block.expr?;
    let owner = tcx.hir_enclosing_body_owner(expr.hir_id);
    if !matches!(tcx.def_kind(owner), DefKind::Fn | DefKind::AssocFn)
        || tcx.generics_of(owner).count() != 0
        || box_slice::binding(ck, value) != Some(id)
        || !matches!(block.rules, hir::BlockCheckMode::DefaultBlock)
        || [expr, yes, no, cond, test.init, value]
            .iter()
            .any(|e| e.span.from_expansion() || !ck.expr_adjustments(e).is_empty())
    {
        return None;
    }
    let body = tcx.hir_body_owned_by(owner);
    let [arg] = body.params else { return None };
    let PatKind::Binding(BindingMode::NONE, param, _, None) = arg.pat.kind else { return None };
    let ExprKind::Block(parent, None) = body.value.kind else { return None };
    if param != root
        || !parent.stmts.is_empty()
        || parent.expr?.hir_id != expr.hir_id
        || !matches!(parent.rules, hir::BlockCheckMode::DefaultBlock)
        || arg.pat.span.from_expansion()
        || body.value.span.from_expansion()
    {
        return None;
    }
    let env = ty::TypingEnv::post_analysis(tcx, owner);
    if tcx.type_is_copy_modulo_regions(env, ck.pat_ty(pat)) {
        return None;
    }
    let mut reads = Read { param, count: 0 };
    reads.visit_expr(no);
    if reads.count == 0 {
        return None;
    }
    let variant = tcx.opt_parent(head)?;
    let ty::Adt(adt, _) = *ck.expr_ty(place).kind() else { return None };
    if tcx.opt_parent(variant) != Some(def) || adt.variant_with_id(variant).fields.len() != 1 {
        return None;
    }
    let path = |did| tcx.def_path(did).to_string_no_crate_verbose();
    let target = format!(
        "{}\t{}.{outer}.{}.{inner}\t{}\t{}\t{}",
        path(owner.to_def_id()),
        path(container),
        path(storage),
        path(variant),
        name.name,
        reads.count
    );
    Some((phase, target))
}

// The source can duplicate only a parameter and field names. In particular,
// dereferencing an overloaded smart pointer twice can change the answer.
fn projection<'tcx>(
    ck: &TypeckResults<'tcx>,
    place: &'tcx hir::Expr<'tcx>,
) -> Option<(hir::HirId, DefId, DefId, DefId, usize, usize)> {
    let ExprKind::Field(boxed, _) = place.kind else { return None };
    let ExprKind::Field(param, _) = boxed.kind else { return None };
    let ty::Adt(top, top_args) = *ck.expr_ty(param).kind() else { return None };
    let ty::Adt(bottom, bottom_args) = *ck.expr_ty_adjusted(boxed).kind() else { return None };
    let ty::Adt(adt, args) = *ck.expr_ty(place).kind() else { return None };
    let [adj] = ck.expr_adjustments(boxed) else { return None };
    if [param, boxed, place].iter().any(|e| e.span.from_expansion())
        || !ck.expr_adjustments(param).is_empty()
        || !ck.expr_adjustments(place).is_empty()
        || !ck.expr_ty(boxed).is_box()
        || !matches!(adj.kind, Adjust::Deref(DerefAdjustKind::Builtin))
        || ![top_args, bottom_args, args].iter().all(|args| args.is_empty())
        || ![top, bottom].iter().all(|d| d.is_struct() && d.did().is_local() && d.repr().pack.is_none())
        || !adt.is_enum()
        || !adt.did().is_local()
    {
        return None;
    }
    Some((
        box_slice::binding(ck, param)?,
        top.did(),
        bottom.did(),
        adt.did(),
        ck.field_index(boxed.hir_id).as_usize(),
        ck.field_index(place.hir_id).as_usize(),
    ))
}

pub(super) fn inspect<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, expr: &'tcx hir::Expr<'tcx>) {
    if let Some((phase, site)) = identify(tcx, ck, expr) {
        println!(
            "owned_variant\t{phase}\t{}\t{}\t{site}",
            location(tcx, expr.span),
            location(tcx, expr.span.shrink_to_hi())
        );
    }
}
