//! Observe usize generic arguments through resolved function items and
//! methods. Both the Cargo capture and the two local Rust modes use this.
use hir::{
    ExprKind,
    def::DefKind,
    def_id::{DefId, LocalDefId},
    intravisit::{self, Visitor},
};
use rustc_middle::ty::{self, ConstKind, TyCtxt, TypeckResults, consts::ConstExt};
use rustc_span::Span;
use std::collections::BTreeSet;

fn key(tcx: TyCtxt<'_>, id: DefId, index: u32) -> String {
    format!("{}{}@{index}", tcx.crate_name(id.krate), tcx.def_path(id).to_string_no_crate_verbose())
}

fn ordinary(tcx: TyCtxt<'_>, id: DefId) -> bool {
    matches!(
        (tcx.def_kind(id), tcx.def_kind(tcx.parent(id))),
        (DefKind::Fn, DefKind::Mod) | (DefKind::AssocFn, DefKind::Impl { of_trait: false })
    )
}

fn parameter(tcx: TyCtxt<'_>, id: DefId, index: u32) -> Option<String> {
    let param = tcx.generics_of(id).own_params.iter().find(|p| p.index == index)?;
    if !matches!(param.kind, ty::GenericParamDefKind::Const { .. })
        || !tcx.type_of(param.def_id).instantiate_identity().skip_norm_wip().is_usize()
    {
        return None;
    }
    Some(param.name.to_string())
}

fn guard<'t>(tcx: TyCtxt<'t>, owner: LocalDefId, ck: &TypeckResults<'t>, e: &'t hir::Expr<'t>) -> Option<u32> {
    let ExprKind::ConstBlock(block) = e.kind else { return None };
    let id = owner.to_def_id();
    if !ordinary(tcx, id) || e.span.from_expansion() {
        return None;
    }
    let value = tcx.hir_body_owned_by(block.def_id).value;
    let ExprKind::Block(b, _) = value.kind else { return None };
    let call = b.expr?;
    let ExprKind::MethodCall(_, make, [_], _) = call.kind else { return None };
    let ExprKind::Call(f, [arg]) = make.kind else { return None };
    let expect = ck.type_dependent_def_id(call.hir_id)?;
    let ty::FnDef(new, _) = *ck.expr_ty(f).kind() else { return None };
    let ty::Adt(nonzero, args) = *ck.expr_ty(call).kind() else { return None };
    let core = tcx.lang_items().sized_trait()?.krate;
    if !b.stmts.is_empty()
        || [new, expect, nonzero.did()].iter().any(|def| def.krate != core)
        || tcx.item_name(expect).as_str() != "expect"
        || tcx.item_name(new).as_str() != "new"
        || tcx.def_path(nonzero.did()).to_string_no_crate_verbose() != "::num::nonzero::NonZero"
        || !args.type_at(0).is_usize()
        || !ck.expr_ty(arg).is_usize()
    {
        return None;
    }
    let ExprKind::Path(q) = &arg.kind else { return None };
    let def = ck.qpath_res(q, arg.hir_id).opt_def_id()?;
    let param = tcx.generics_of(id).own_params.iter().find(|p| p.def_id == def)?;
    parameter(tcx, id, param.index)?;
    Some(param.index)
}

// A checked predecessor in a local trait implementation is a property of
// the implementing type, not a generic argument of the method. Tie each
// bound to the same ADT slot, including the local supertraits it needs.
fn predecessor<'t>(
    tcx: TyCtxt<'t>,
    owner: LocalDefId,
    ck: &TypeckResults<'t>,
    e: &'t hir::Expr<'t>,
    location: fn(TyCtxt<'t>, Span) -> String,
) -> Option<Vec<String>> {
    let ExprKind::ConstBlock(block) = e.kind else { return None };
    if e.span.from_expansion() || tcx.def_kind(owner) != DefKind::AssocFn {
        return None;
    }
    let imp = tcx.impl_of_assoc(owner.to_def_id())?;
    if tcx.def_kind(imp) != (DefKind::Impl { of_trait: true }) {
        return None;
    }
    let th = tcx.impl_trait_ref(imp).skip_binder();
    let ty::Adt(def, args) = *th.self_ty().kind() else { return None };
    if !th.def_id.is_local() || !def.did().is_local() || !def.is_struct() {
        return None;
    }
    let body = tcx.hir_body_owned_by(block.def_id).value;
    let ExprKind::Block(b, None) = body.kind else { return None };
    let ExprKind::Binary(op, lhs, rhs) = b.expr?.kind else { return None };
    if !b.stmts.is_empty()
        || op.node != hir::BinOpKind::Sub
        || !ck.expr_ty(lhs).is_usize()
        || !ck.expr_ty(rhs).is_usize()
    {
        return None;
    }
    let ExprKind::Path(q) = &lhs.kind else { return None };
    let id = ck.qpath_res(q, lhs.hir_id).opt_def_id()?;
    let p = tcx.generics_of(imp).own_params.iter().find(|p| p.def_id == id)?;
    let name = parameter(tcx, imp, p.index)?;
    let slot = args
        .iter()
        .position(|a| a.as_const().is_some_and(|c| matches!(c.kind(),ConstKind::Param(s) if s.index==p.index)))?;
    parameter(tcx, def.did(), slot as u32)?;
    let ExprKind::Block(outer, None) = tcx.hir_body_owned_by(owner).value.kind else { return None };
    let [first] = outer.stmts else { return None };
    let hir::StmtKind::Semi(check) = first.kind else { return None };
    let tail = outer.expr?;
    let ExprKind::MethodCall(_, receiver, [input], _) = tail.kind else { return None };
    let subtract = ck.type_dependent_def_id(tail.hir_id)?;
    let core = tcx.lang_items().sized_trait()?.krate;
    if input.hir_id != e.hir_id
        || !ck.expr_ty(receiver).is_usize()
        || subtract.krate != core
        || tcx.trait_of_assoc(subtract).is_some()
        || tcx.item_name(subtract).as_str() != "saturating_sub"
    {
        return None;
    }
    let macro_id = check.span.ctxt().outer_expn_data().macro_def_id?;
    if macro_id.krate != core || tcx.item_name(macro_id).as_str() != "assert" {
        return None;
    }
    let key = key(tcx, def.did(), slot as u32);
    let at = |s| location(tcx, s);
    let head = format!("P\t{key}\t{name}\t{}\t{}", at(tcx.def_ident_span(owner)?), at(e.span));
    let mut rows = vec![];
    let mut owns = false;
    for tr in ty::elaborate::supertrait_def_ids(tcx, th.def_id).filter(|tr| tr.is_local()) {
        let mut matched = false;
        for d in tcx.all_impls(tr) {
            let other = tcx.impl_trait_ref(d).skip_binder();
            let ty::Adt(other_def, other_args) = *other.self_ty().kind() else { continue };
            if def != other_def {
                continue;
            }
            let span = tcx.def_span(d);
            let ConstKind::Param(arg) = other_args.get(slot)?.as_const()?.kind() else { return None };
            if !d.is_local() || matched || span.from_expansion() || span.is_dummy() {
                return None;
            }
            let param = parameter(tcx, d, arg.index)?;
            rows.push(format!("{head}\t{param}\t{}", at(span)));
            owns |= d == imp;
            matched = true;
        }
        if !matched {
            return None;
        }
    }
    owns.then_some(rows)
}

struct Uses<'a, 't> {
    tcx: TyCtxt<'t>,
    ck: &'t TypeckResults<'t>,
    owner: LocalDefId,
    location: fn(TyCtxt<'t>, Span) -> String,
    rows: &'a mut BTreeSet<String>,
}

impl<'t> Uses<'_, 't> {
    fn observe(&mut self, e: &'t hir::Expr<'t>) -> Option<()> {
        let tcx = self.tcx;
        let owner = self.owner.to_def_id();
        let at = |s: Span| (self.location)(tcx, s);
        if let Some(rows) = predecessor(tcx, self.owner, self.ck, e, self.location) {
            self.rows.extend(rows);
        }
        // Count actual typed values, after generic inference and aliases.
        // Do not infer a width from spelling, argument position or a
        // different array that happens to have the same length.
        if let ty::Adt(def, args) = *self.ck.expr_ty(e).peel_refs().kind() {
            for (slot, arg) in args.iter().enumerate() {
                if let Some(c) = arg.as_const()
                    && parameter(tcx, def.did(), slot as u32).is_some()
                    && let Some(n) = c.try_to_target_usize(tcx)
                {
                    self.rows.insert(format!("I\t{}\t{n}", key(tcx, def.did(), slot as u32)));
                }
            }
        }
        if let Some(index) = guard(tcx, self.owner, self.ck, e) {
            self.rows.insert(format!(
                "G\t{}\t{}\t{}\t{}",
                key(tcx, owner, index),
                parameter(tcx, owner, index)?,
                at(tcx.def_ident_span(owner)?),
                at(e.span)
            ));
        }
        if !matches!(e.kind, ExprKind::Path(_) | ExprKind::MethodCall(..)) {
            return None;
        }
        let args = self.ck.node_args(e.hir_id);
        if !args.iter().any(|a| a.as_const().is_some()) {
            return None;
        }
        let target = match &e.kind {
            ExprKind::Path(q) => self.ck.qpath_res(q, e.hir_id).opt_def_id()?,
            _ => self.ck.type_dependent_def_id(e.hir_id)?,
        };
        if !matches!(tcx.def_kind(target), DefKind::Fn | DefKind::AssocFn) || !ordinary(tcx, target) {
            return None;
        }
        for param in &tcx.generics_of(target).own_params {
            if !matches!(param.kind, ty::GenericParamDefKind::Const { .. }) {
                continue;
            }
            let Some(value) = args.get(param.index as usize).and_then(|a| a.as_const()) else { continue };
            if parameter(tcx, target, param.index).is_none() {
                continue;
            }
            let callee = key(tcx, target, param.index);
            let record = if let ConstKind::Param(p) = value.kind()
                && ordinary(tcx, owner)
                && let Some(name) = parameter(tcx, owner, p.index)
                && let Some(s) = tcx.def_ident_span(owner)
                && !s.from_expansion()
            {
                format!("F\t{callee}\t{}\t{name}\t{}", key(tcx, owner, p.index), at(s))
            } else if let Some(n) = value.try_to_value().and_then(|v| v.try_to_scalar()?.try_to_scalar_int().ok()) {
                format!("C\t{callee}\t{}", n.to_uint(n.size()))
            } else {
                format!("U\t{callee}")
            };
            self.rows.insert(record);
        }
        Some(())
    }
}
impl<'t> Visitor<'t> for Uses<'_, 't> {
    fn visit_expr(&mut self, e: &'t hir::Expr<'t>) {
        self.observe(e);
        intravisit::walk_expr(self, e);
    }
}

pub(super) fn rows<'t>(tcx: TyCtxt<'t>, location: fn(TyCtxt<'t>, Span) -> String) -> BTreeSet<String> {
    let mut rows = BTreeSet::new();
    for owner in tcx.hir_body_owners() {
        let ck = tcx.typeck(owner);
        Uses { tcx, ck, owner, location, rows: &mut rows }.visit_expr(tcx.hir_body_owned_by(owner).value);
    }
    rows
}
