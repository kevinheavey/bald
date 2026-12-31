//! Check blanket reference implementations against their concrete
//! delegates. The method definition, receiver and argument bindings
//! must agree even before comparing the instantiated MIR.
use super::*;
use hir::def_id::DefId;
use std::collections::HashMap;
use ty::adjustment::{Adjust, AutoBorrow, DerefAdjustKind};

#[derive(Default)]
struct Impls {
    text: bool,
    slice: bool,
    references: Vec<DefId>,
}

// Require exactly the same trait on the element, plus the compiler's
// implicit size bound. In particular &[T] must not gain a new operation
// for an element that fails some additional predicate on [T].
fn element<'tcx>(tcx: TyCtxt<'tcx>, def: DefId, t: ty::Ty<'tcx>, tr: DefId) -> bool {
    let args = ty::GenericArgs::identity_for_item(tcx, def);
    let mut found = false;
    for (clause, _) in tcx.explicit_clauses_of(def).instantiate_own(tcx, args) {
        let Some(p) = clause.skip_norm_wip().as_trait_clause().and_then(|c| c.no_bound_vars()) else { return false };
        if p.self_ty() != t || p.trait_ref.args.len() != 1 || p.polarity != ty::ClausePolarity::Positive {
            return false;
        }
        let id = p.trait_ref.def_id;
        if id == tr && !found {
            found = true;
        } else if Some(id) != tcx.lang_items().sized_trait()
            && Some(id) != tcx.lang_items().get(rustc_attr_ir::LangItem::MetaSized)
        {
            return false;
        }
    }
    found
}

fn collect(tcx: TyCtxt<'_>) -> HashMap<DefId, Impls> {
    let mut result = HashMap::<_, Impls>::new();
    for item in tcx.hir_free_items() {
        let def = item.owner_id.to_def_id();
        if tcx.def_kind(def) != (DefKind::Impl { of_trait: true }) {
            continue;
        }
        let tr = tcx.impl_trait_ref(def).skip_binder();
        if !tr.def_id.is_local()
            || tr.args.len() != 1
            || tcx.def_kind(tcx.parent(def)) != DefKind::Mod
            || tcx.impl_polarity(def) != ty::ImplPolarity::Positive
        {
            continue;
        }
        match *tr.self_ty().kind() {
            ty::Str if tcx.generics_of(def).count() == 0 => result.entry(tr.def_id).or_default().text = true,
            ty::Slice(t)
                if matches!(t.kind(), ty::Param(_))
                    && tcx.generics_of(def).count() == 1
                    && element(tcx, def, t, tr.def_id)
                    && t.is_sized(tcx, ty::TypingEnv::post_analysis(tcx, def)) =>
            {
                result.entry(tr.def_id).or_default().slice = true
            }
            ty::Ref(_, t, hir::Mutability::Not) if matches!(t.kind(), ty::Str | ty::Param(_) | ty::Slice(_)) => {
                result.entry(tr.def_id).or_default().references.push(def)
            }
            _ => {}
        }
    }
    result.retain(|_, v| (v.text || v.slice) && !v.references.is_empty());
    result
}

fn method(tcx: TyCtxt<'_>, def: DefId, trait_item: DefId) -> Option<()> {
    if tcx.def_kind(def) != DefKind::AssocFn
        || ty::InstanceKind::Item(def).requires_caller_location(tcx)
        || ty::InstanceKind::Item(trait_item).requires_caller_location(tcx)
    {
        return None;
    }
    let id = def.as_local()?;
    let body = tcx.hir_maybe_body_owned_by(id)?;
    let [this, params @ ..] = body.params else { return None };
    let ExprKind::Block(block, None) = body.value.kind else { return None };
    let tail = block.expr?;
    let ExprKind::MethodCall(_, recv, args, _) = tail.kind else { return None };
    let ExprKind::Unary(hir::UnOp::Deref, one) = recv.kind else { return None };
    let ExprKind::Unary(hir::UnOp::Deref, base) = one.kind else { return None };
    let ck = tcx.typeck(id);
    let local = |v: &hir::Expr<'_>, p: &hir::Param<'_>| {
        let hir::PatKind::Binding(_, bound, _, None) = p.pat.kind else { return false };
        matches!(v.kind,ExprKind::Path(ref q) if matches!(ck.qpath_res(q,v.hir_id),Res::Local(actual) if actual==bound))
    };
    let unchanged = |a: &hir::Expr<'_>| match ck.expr_adjustments(a) {
        [] => true,
        [d, b] => {
            matches!(d.kind, Adjust::Deref(DerefAdjustKind::Builtin))
                && matches!(b.kind, Adjust::Borrow(AutoBorrow::Ref(_)))
                && tcx.erase_and_anonymize_regions(ck.expr_ty(a)) == tcx.erase_and_anonymize_regions(b.target)
        }
        _ => false,
    };
    if !block.stmts.is_empty()
        || !local(base, this)
        || !ck.expr_adjustments(base).is_empty()
        || !ck.expr_adjustments(one).is_empty()
        || !unchanged(tail)
        || ck.type_dependent_def_id(tail.hir_id) != Some(trait_item)
        || [one, recv].iter().any(|e| ck.type_dependent_def_id(e.hir_id).is_some())
        || !matches!(ck.expr_adjustments(recv),[borrow] if matches!(borrow.kind, Adjust::Borrow(AutoBorrow::Ref(ty::adjustment::AutoBorrowMutability::Not))))
        || ck.node_args(tail.hir_id).type_at(0) != ck.expr_ty(recv)
        || params.len() != args.len()
    {
        return None;
    }
    for (a, p) in args.iter().zip(params) {
        if !local(a, p) || !unchanged(a) {
            return None;
        }
    }
    Some(())
}

fn methods(tcx: TyCtxt<'_>, def: DefId, tr: DefId) -> Option<Vec<DefId>> {
    let mut ids = Vec::new();
    for m in tcx.associated_items(def).in_definition_order() {
        let target = m.trait_item_def_id()?;
        if tcx.parent(target) != tr {
            return None;
        }
        method(tcx, m.def_id, target)?;
        ids.push(m.def_id);
    }
    (tcx.associated_items(tr).in_definition_order().count() == ids.len()).then_some(ids)
}

fn form<'tcx>(tcx: TyCtxt<'tcx>, imp: DefId, tr: DefId) -> Option<&'static str> {
    let r = tcx.impl_trait_ref(imp).skip_binder();
    let ty::Ref(_, t, hir::Mutability::Not) = *r.self_ty().kind() else { return None };
    let n = tcx.generics_of(imp).count();
    let sized = |p: ty::Ty<'tcx>| p.is_sized(tcx, ty::TypingEnv::post_analysis(tcx, imp));
    let param = |p: ty::Ty<'tcx>| n == 2 && matches!(p.kind(),ty::Param(v) if v.index==1) && element(tcx, imp, p, tr);
    match *t.kind() {
        ty::Param(_) if param(t) => Some(if sized(t) { "sized" } else { "generic" }),
        ty::Str if n == 1 => Some("str"),
        ty::Slice(e) if param(e) && sized(e) => Some("slice"),
        _ => None,
    }
}

fn header(tcx: TyCtxt<'_>, imp: DefId, tr: DefId, f: &Impls, ids: &[DefId]) {
    let span = tcx.def_span(imp);
    let raw = span.with_ctxt(rustc_span::SyntaxContext::root());
    let names = ids.iter().map(|&m| tcx.item_name(m).to_string()).collect::<Vec<_>>().join(",");
    println!(
        "ref_delegate\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
        tcx.def_path(tr).to_string_no_crate_verbose(),
        tcx.item_name(tr),
        location(tcx, span.source_callsite()),
        f.text,
        f.slice,
        names,
        location(tcx, raw),
        location(tcx, raw.shrink_to_hi())
    );
}

pub fn discover(tcx: TyCtxt<'_>) {
    for (tr, f) in collect(tcx) {
        for &imp in &f.references {
            if form(tcx, imp, tr) == Some("generic")
                && tcx.hir_attrs(tcx.local_def_id_to_hir_id(imp.expect_local())).is_empty()
                && let Some(ids) = methods(tcx, imp, tr)
            {
                header(tcx, imp, tr, &f, &ids);
            }
        }
    }
}

// The original &T impl has a reference lifetime and one type argument.
// For str the method's own parameters move one slot to the left. For
// [T] their indices are unchanged. No code or type names are edited.
fn code(tcx: TyCtxt<'_>, m: DefId, replace: Option<&str>) -> Option<Vec<String>> {
    let mut args = ty::GenericArgs::identity_for_item(tcx, m).to_vec();
    if let Some(kind) = replace {
        if kind == "slice" {
            args[1] = ty::Ty::new_slice(tcx, args[1].as_type()?).into();
        } else {
            args[1] = tcx.types.str_.into();
            for arg in args.iter_mut().skip(2) {
                let ty::Param(p) = *arg.as_type()?.kind() else { return None };
                *arg = ty::Ty::new_param(tcx, p.index - 1, p.name).into();
            }
        }
    }
    if !tcx.is_mir_available(m) || !tcx.promoted_mir(m).is_empty() {
        return None;
    }
    let body = tcx.optimized_mir(m);
    if body.coroutine.is_some() || body.spread_arg.is_some() || body.source_scopes.iter().any(|s| s.inlined.is_some()) {
        return None;
    }
    let form = ty::EarlyBinder::bind(tcx, body.clone()).instantiate(tcx, &args[..]).skip_norm_wip();
    Some(defaults::code(&form))
}

// Compare in the same compiler session. Debug representations of
// projections include session-local DefIds even with qualified paths.
fn check(tcx: TyCtxt<'_>, imp: DefId, target: DefId, tr: DefId, kind: &str) -> Option<()> {
    let old = methods(tcx, imp, tr)?;
    let new = methods(tcx, target, tr)?;
    for (&a, &b) in old.iter().zip(&new) {
        if tcx.associated_item(a).trait_item_def_id() != tcx.associated_item(b).trait_item_def_id()
            || code(tcx, a, Some(kind))? != code(tcx, b, None)?
        {
            return None;
        }
    }
    let names = old.iter().map(|&m| tcx.item_name(m).to_string()).collect::<Vec<_>>().join(",");
    println!(
        "ref_match\t{}\t{kind}\t{}\t{}\t{:?}\t{names}",
        tcx.def_path(tr).to_string_no_crate_verbose(),
        location(tcx, tcx.def_span(imp).source_callsite()),
        location(tcx, tcx.def_span(target)),
        tcx.def_path_hash(target)
    );
    Some(())
}

fn verify(tcx: TyCtxt<'_>) {
    for (tr, f) in collect(tcx) {
        for &imp in &f.references {
            if form(tcx, imp, tr) != Some("sized") {
                continue;
            }
            for &other in &f.references {
                if tcx.parent(imp) == tcx.parent(other)
                    && let Some(kind) = form(tcx, other, tr)
                    && (kind == "str" && f.text || kind == "slice" && f.slice)
                {
                    check(tcx, imp, other, tr, kind);
                }
            }
        }
    }
}

pub struct Inspect;
impl Callbacks for Inspect {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        ty::print::with_no_trimmed_paths!(ty::print::with_no_visible_paths!(verify(tcx)));
        println!("ref-delegates-complete");
        QualifiedMir::write(tcx, false, false)
    }
}
