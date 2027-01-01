//! Identify recursive integer constants by the resolved trait item. A
//! recursive step must select the same item on a proper type argument.
//! Report every implementation and every read, including dependants
//! which merely forward a value. Selection and source checks happen
//! together in the translator.
use super::*;
use hir::def_id::DefId;
use std::collections::{BTreeSet, HashSet};

pub(super) fn member(tcx: TyCtxt<'_>, item: DefId) -> Option<DefId> {
    if !matches!(tcx.def_kind(item), DefKind::AssocConst { .. }) {
        return None;
    }
    if tcx.trait_of_assoc(item).is_some() { Some(item) } else { tcx.associated_item(item).trait_item_def_id() }
}

fn resolved(tcx: TyCtxt<'_>, owner: LocalDefId) -> Option<DefId> {
    let item = owner.to_def_id();
    let field = member(tcx, item)?;
    (field != item && field.is_local()).then_some(field)
}

fn arithmetic<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
    field: DefId,
    this: ty::Ty<'tcx>,
    inputs: ty::GenericArgsRef<'tcx>,
) -> Option<bool> {
    if e.span.from_expansion()
        || !ck.expr_ty(e).is_integral()
        || !ck.expr_adjustments(e).is_empty()
        || ck.type_dependent_def_id(e.hir_id).is_some() && !matches!(e.kind, ExprKind::Path(..))
    {
        return None;
    }
    let walk = |x| arithmetic(tcx, ck, x, field, this, inputs);
    match e.kind {
        ExprKind::Binary(_, a, b) => Some(walk(a)? | walk(b)?),
        ExprKind::Unary(_, a) | ExprKind::Cast(a, _) => walk(a),
        ExprKind::Lit(n) if matches!(n.node, rustc_ast::LitKind::Int(..)) => Some(false),
        ExprKind::Path(ref q) => {
            let Res::Def(_, id) = ck.qpath_res(q, e.hir_id) else { return None };
            let other = member(tcx, id)?;
            let selected = ck.node_args(e.hir_id);
            if !other.is_local() || selected.len() != 1 {
                return None;
            }
            let arg = selected.type_at(0);
            if matches!(arg.kind(), ty::Param(_)) && inputs.iter().any(|input| input.as_type() == Some(arg)) {
                return Some(other == field);
            }
            // Self can forward a value to a different associated constant.
            if arg == this && other != field {
                return Some(false);
            }
            None
        }
        _ => None,
    }
}

// Leaf and recursive definitions must operate on unadjusted, primitive
// integer values. A call, an overload or a hidden expansion is not a leaf.
fn form(tcx: TyCtxt<'_>, owner: LocalDefId, key: DefId) -> Option<&'static str> {
    let id = owner.to_def_id();
    let imp = tcx.parent(id);
    if tcx.def_span(id).from_expansion()
        || tcx.def_span(imp).from_expansion()
        || tcx.impl_polarity(imp) != ty::ImplPolarity::Positive
    {
        return None;
    }
    let tr = tcx.impl_trait_ref(imp).skip_binder();
    let ty::Adt(adt, args) = *tr.self_ty().kind() else { return None };
    if !adt.did().is_local()
        || !adt.is_struct()
        || args.iter().any(|arg| !arg.as_type().is_some_and(|ty| matches!(ty.kind(), ty::Param(_))))
    {
        return None;
    }
    let body = tcx.hir_body_owned_by(owner).value;
    let nested = arithmetic(tcx, tcx.typeck(owner), body, key, tr.self_ty(), args)?;
    Some(if nested && !matches!(body.kind, ExprKind::Path(..)) { "recursive" } else { "plain" })
}

struct Reads<'tcx, 'a> {
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    ck: &'tcx TypeckResults<'tcx>,
    rows: &'a mut BTreeSet<String>,
}
impl<'tcx> Visitor<'tcx> for Reads<'tcx, '_> {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        let tcx = self.tcx;
        if let ExprKind::Path(ref q) = e.kind
            && let Res::Def(_, id) = self.ck.qpath_res(q, e.hir_id)
            && let Some(key) = member(tcx, id)
            && key.is_local()
        {
            let caller = resolved(tcx, self.owner);
            let body = tcx.hir_body_owned_by(self.owner).value;
            let use_kind = if caller.is_some()
                && self.ck.node_args(e.hir_id).first().and_then(|a| a.as_type()).is_some_and(|arg| {
                    arg == tcx.impl_trait_ref(tcx.parent(self.owner.to_def_id())).skip_binder().self_ty()
                }) {
                "self"
            } else if caller.is_some() {
                "formula"
            } else if matches!(tcx.def_kind(self.owner), DefKind::Fn | DefKind::AssocFn)
                && matches!(body.kind,ExprKind::Block(b,None) if b.stmts.is_empty() && b.expr.map(|x|x.hir_id)==Some(e.hir_id))
            {
                "tail"
            } else {
                "expression"
            };
            self.rows.insert(format!(
                "value_read\t{}\t{}\t{}\t{}\t{}\t{}",
                boolean::name(tcx, key),
                caller.map_or_else(|| "-".to_owned(), |k| boolean::name(tcx, k)),
                use_kind,
                location(tcx, e.span),
                location(tcx, e.span.shrink_to_hi()),
                self.ck.expr_ty(e)
            ));
        }
        intravisit::walk_expr(self, e);
    }
}

pub fn inspect(tcx: TyCtxt<'_>) {
    let mut definitions = Vec::new();
    let mut active = HashSet::new();
    for owner in tcx.hir_body_owners() {
        let Some(key) = resolved(tcx, owner) else { continue };
        let role = form(tcx, owner, key).unwrap_or("unsupported");
        if role == "recursive" {
            active.insert(key);
        }
        definitions.push((key, owner, role));
    }
    if active.is_empty() {
        return;
    }
    let mut rows = BTreeSet::new();
    for owner in tcx.hir_body_owners() {
        let mut reads = Reads { tcx, owner, ck: tcx.typeck(owner), rows: &mut rows };
        reads.visit_expr(tcx.hir_body_owned_by(owner).value);
    }
    let site = |id| tcx.def_ident_span(id).map_or_else(|| "unknown".into(), |s| location(tcx, s));
    for (key, owner, role) in definitions {
        let id = owner.to_def_id();
        let tr = tcx.trait_of_assoc(key).unwrap();
        let name = boolean::name(tcx, key);
        let status = if tcx.def_span(key).from_expansion() || tcx.defaultness(key).has_value() {
            "unsupported"
        } else {
            "required"
        };
        rows.insert(format!(
            "value_decl\t{name}\t{}\t{}\t{}\t{}\t{status}",
            boolean::name(tcx, tr),
            tcx.item_name(key),
            site(key),
            tcx.type_of(key).instantiate_identity().skip_norm_wip()
        ));
        rows.insert(format!(
            "value_def\t{name}\t{}\t{role}\t{}",
            site(id),
            tcx.type_of(id).instantiate_identity().skip_norm_wip()
        ));
    }
    for row in rows {
        println!("{row}");
    }
}
