//! Join an actual core scalar construction to a transition in its caller.
//! A spelling of char, From, a table or a local function alone is insufficient.
use super::{
    DefKind, ExprKind, LocalDefId, Res, TyCtxt, TypeckResults, Visitor, bindings, hir, intravisit, location, ty,
};
use rustc_span::{def_id::DefId, sym};
use ty::consts::ConstExt;

#[derive(Default)]
struct Sites {
    steps: Vec<(LocalDefId, String)>,
    widen: Vec<String>,
    constants: Vec<(String, String)>,
    views: Vec<String>,
    maxima: Vec<(&'static str, String)>,
}

struct Scan<'tcx> {
    tcx: TyCtxt<'tcx>,
    ck: &'tcx TypeckResults<'tcx>,
    owner: LocalDefId,
    sites: Sites,
}

impl<'tcx> Scan<'tcx> {
    fn in_body(tcx: TyCtxt<'tcx>, owner: LocalDefId) -> Sites {
        let mut v = Self { tcx, owner, ck: tcx.typeck(owner), sites: Sites::default() };
        v.visit_body(tcx.hir_body_owned_by(owner));
        v.sites
    }

    // Rust's free maximum and Ord::max both select the larger usize,
    // taking the second operand on a tie. The Rust dialect's primitive
    // method carries the numeric contract that its loose free form lacks.
    // Observe the selected operation on both sides of that change.
    fn width(&mut self, e: &'tcx hir::Expr<'tcx>) -> Option<()> {
        if e.span.from_expansion() {
            return None;
        }
        let Self { tcx, ck, sites, .. } = self;
        let word = |a: &hir::Expr<'_>| ck.expr_ty(a) == tcx.types.usize && ck.expr_adjustments(a).is_empty();
        let core = tcx.get_diagnostic_item(sym::From)?.krate;
        // def_path_str can prefer a std re-export when std is linked.
        let in_cmp = |item: DefId| {
            let module = tcx.parent(item);
            item.krate == core
                && !module.is_crate_root()
                && tcx.parent(module).is_crate_root()
                && tcx.def_kind(module) == DefKind::Mod
                && tcx.item_name(module).as_str() == "cmp"
        };
        let (mode, at) = match e.kind {
            ExprKind::MethodCall(segment, _, [], _) if segment.ident.name.as_str() == "as_ref" => {
                let method = ck.type_dependent_def_id(e.hir_id)?;
                if tcx.is_diagnostic_item(sym::AsRef, tcx.trait_of_assoc(method)?)
                    && matches!(*ck.expr_ty(e).kind(), ty::Ref(_, t, hir::Mutability::Not)
                        if t == ty::Ty::new_slice(*tcx, tcx.types.u8))
                {
                    sites.views.push(location(*tcx, segment.ident.span));
                }
                return None;
            }
            ExprKind::Call(f, [a, b]) if word(a) && word(b) && word(e) => {
                let ty::FnDef(d, _) = *ck.expr_ty(f).kind() else { return None };
                if tcx.def_kind(d) != DefKind::Fn || !in_cmp(d) || tcx.item_name(d).as_str() != "max" {
                    return None;
                }
                ("free", f.span)
            }
            ExprKind::MethodCall(segment, a, [b], _) if word(a) && word(b) && word(e) => {
                let d = ck.type_dependent_def_id(e.hir_id)?;
                let tr = tcx.trait_of_assoc(d)?;
                if !in_cmp(tr) || tcx.item_name(d).as_str() != "max" || tcx.item_name(tr).as_str() != "Ord" {
                    return None;
                }
                ("member", segment.ident.span)
            }
            _ => return None,
        };
        if !at.from_expansion() {
            sites.maxima.push((mode, location(*tcx, at)));
        }
        Some(())
    }

    fn site(&mut self, e: &'tcx hir::Expr<'tcx>) -> Option<()> {
        let Self { tcx, ck, owner, sites } = self;
        if e.span.from_expansion() {
            return None;
        }
        if let ExprKind::Path(q) = &e.kind
            && let Res::Def(DefKind::Const, d) = ck.qpath_res(q, e.hir_id)
            && d.is_local()
            && tcx.parent(d) == tcx.parent(owner.to_def_id())
        {
            sites.constants.push((location(*tcx, e.span), location(*tcx, tcx.def_ident_span(d)?)));
        }
        let ExprKind::Call(f, args) = e.kind else { return None };
        let ty::FnDef(d, _) = *ck.expr_ty(f).kind() else { return None };
        if !matches!(f.kind, ExprKind::Path(_)) || f.span.from_expansion() {
            return None;
        }
        if let [byte] = args
            && tcx.def_kind(d) == DefKind::AssocFn
            && tcx.trait_of_assoc(d)? == tcx.get_diagnostic_item(sym::From)?
            && tcx.item_name(d).as_str() == "from"
            && ck.expr_ty(byte) == tcx.types.u8
            && ck.expr_ty(e) == tcx.types.u32
            && ck.expr_adjustments(byte).is_empty()
            && ck.expr_adjustments(e).is_empty()
        {
            sites.widen.push(location(*tcx, f.span));
        }
        if args.len() != 3
            || !d.is_local()
            || tcx.def_kind(d) != DefKind::Fn
            || tcx.parent(d) != tcx.parent(owner.to_def_id())
            || tcx.generics_of(d).count() != 0
            || tcx.is_foreign_item(d)
        {
            return None;
        }
        let sig = tcx.fn_sig(d).instantiate_identity().skip_norm_wip().skip_binder();
        let [s, x, b] = sig.inputs() else { return None };
        if matches!(s.kind(), ty::Ref(_, a, hir::Mutability::Mut) if *a == tcx.types.usize)
            && matches!(x.kind(), ty::Ref(_, a, hir::Mutability::Mut) if *a == tcx.types.u32)
            && *b == tcx.types.u8
            && sig.output().is_unit()
            && sig.safety().is_safe()
            && sig.abi() == rustc_abi::ExternAbi::Rust
        {
            sites.steps.push((d.as_local()?, location(*tcx, f.span)));
        }
        Some(())
    }
}

impl<'tcx> Visitor<'tcx> for Scan<'tcx> {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        self.width(e);
        self.site(e);
        intravisit::walk_expr(self, e);
    }
}

pub(super) fn inspect<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<()> {
    if matches!(e.kind, ExprKind::Index(..) | ExprKind::MethodCall(..)) {
        return lookup(tcx, owner, ck, e);
    }
    cursor(tcx, owner, ck, e);
    let ExprKind::Call(f, [arg]) = e.kind else { return None };
    if ck.expr_ty(e) != tcx.types.char
        || ck.expr_ty(arg) != tcx.types.u32
        || e.span.from_expansion()
        || f.span.from_expansion()
        || tcx.def_kind(owner) != DefKind::Fn
    {
        return None;
    }
    let ty::FnDef(d, _) = *ck.expr_ty(f).kind() else { return None };
    // A char import can resolve to the core module's free function,
    // or to the primitive's inherent method.
    if d.krate != tcx.get_diagnostic_item(sym::From)?.krate
        || match tcx.def_kind(d) {
            DefKind::Fn => {
                let parent = tcx.parent(d);
                tcx.item_name(d).as_str() != "from_u32_unchecked"
                    || parent.is_crate_root()
                    || !tcx.parent(parent).is_crate_root()
                    || tcx.def_kind(parent) != DefKind::Mod
                    || tcx.item_name(parent).as_str() != "char"
            }
            DefKind::AssocFn => {
                tcx.item_name(d).as_str() != "from_u32_unchecked"
                    || tcx.type_of(tcx.inherent_impl_of_assoc(d)?).instantiate_identity().skip_norm_wip()
                        != tcx.types.char
            }
            _ => true,
        }
    {
        return None;
    }
    let path = bindings::modules(tcx, owner.to_def_id())?;
    let caller = Scan::in_body(tcx, owner);
    let [(step, call)] = caller.steps.as_slice() else { return None };
    let body = Scan::in_body(tcx, *step);
    let [widen] = body.widen.as_slice() else { return None };
    if let ([view], [(mode, upper)]) = (caller.views.as_slice(), caller.maxima.as_slice()) {
        let constructor = if tcx.def_kind(d) == DefKind::Fn { "free" } else { "member" };
        println!("byte_width\t{}\t{view}\t{upper}\t{mode}\t{constructor}", location(tcx, tcx.def_ident_span(owner)?));
    }
    let mut line = format!(
        "byte_machine\t{path}\t{}\t{}\t{call}\t{}\t{widen}",
        location(tcx, tcx.def_ident_span(owner)?),
        location(tcx, tcx.def_ident_span(*step)?),
        location(tcx, f.span)
    );
    for (site, def) in caller.constants.iter().chain(&body.constants) {
        line.push_str(&format!("\t{site}\t{def}"));
    }
    println!("{line}");
    Some(())
}

// A nested transition may be valid only for states reached by its callers.
// Record the *definitions* of the class and edge tables. Recheck both
// resolutions and the checked and unchecked operation after inlining.
fn lookup<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<()> {
    if e.span.from_expansion() || tcx.def_kind(owner) != DefKind::Fn {
        return None;
    }
    let outer = tcx.parent(owner.to_def_id());
    if tcx.def_kind(outer) != DefKind::Fn {
        return None;
    }
    let (kind, base, index) = match e.kind {
        ExprKind::Index(base, index, _)
            if ck.expr_ty(e) == tcx.types.u8
                && matches!(*ck.expr_ty(base).kind(),ty::Array(item,n) if item==tcx.types.u8 && n.try_to_target_usize(tcx)==Some(256))
                && ck.type_dependent_def_id(e.hir_id).is_none() =>
        {
            ("class", base, index)
        }
        ExprKind::MethodCall(seg, base, [index], _) if seg.ident.name.as_str() == "get_unchecked" => {
            let d = ck.type_dependent_def_id(e.hir_id)?;
            if d.krate != tcx.get_diagnostic_item(sym::From)?.krate
                || !matches!(
                    tcx.type_of(tcx.inherent_impl_of_assoc(d)?).instantiate_identity().skip_norm_wip().kind(),
                    ty::Slice(_)
                )
                || !matches!(*ck.expr_ty(base).kind(), ty::Ref(_,ty,hir::Mutability::Not) if ty==ty::Ty::new_slice(tcx,tcx.types.u8))
                || !matches!(*ck.expr_ty(e).kind(), ty::Ref(_,ty,hir::Mutability::Not) if ty==tcx.types.u8)
            {
                return None;
            }
            ("edge", base, index)
        }
        _ => return None,
    };
    let ExprKind::Path(q) = &base.kind else { return None };
    let Res::Def(DefKind::Const, table) = ck.qpath_res(q, base.hir_id) else { return None };
    if !table.is_local()
        || tcx.parent(table) != tcx.parent(outer)
        || ck.expr_ty(index) != tcx.types.usize
        || !ck.expr_adjustments(index).is_empty()
        || base.span.from_expansion()
    {
        return None;
    }
    println!(
        "byte_lookup\t{kind}\t{}\t{}\t{}\t{}",
        location(tcx, tcx.def_ident_span(outer)?),
        location(tcx, tcx.def_ident_span(owner)?),
        location(tcx, base.span),
        location(tcx, tcx.def_ident_span(table)?)
    );
    Some(())
}

// The two iterator methods may look like a byte reader but belong to a
// different trait, view an unrelated field, or call a nested namesake.
// Report all three actual callees, including the optimized prefix scan.
fn cursor<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<()> {
    let ExprKind::Call(f, [arg]) = e.kind else { return None };
    let ExprKind::Field(_, field) = arg.kind else { return None };
    if e.span.from_expansion()
        || f.span.from_expansion()
        || arg.span.from_expansion()
        || tcx.def_kind(owner) != DefKind::AssocFn
        || !matches!(*ck.expr_ty(arg).kind(), ty::Ref(_, t, hir::Mutability::Not) if t==ty::Ty::new_slice(tcx,tcx.types.u8))
    {
        return None;
    }
    let (imp, DefKind::Impl { of_trait: true }) = tcx.assoc_parent(owner.to_def_id())? else { return None };
    let tr = tcx.impl_trait_ref(imp).skip_binder();
    if tr.def_id != tcx.lang_items().iterator_trait()? {
        return None;
    }
    let ty::Adt(adt, _) = *tr.self_ty().kind() else { return None };
    let ty::FnDef(d, _) = *ck.expr_ty(f).kind() else { return None };
    if !adt.is_struct()
        || !adt.did().is_local()
        || !d.is_local()
        || tcx.def_kind(d) != DefKind::Fn
        || adt.non_enum_variant().fields.len() != 1
        || adt.has_dtor(tcx)
    {
        return None;
    }
    let method = tcx.item_name(owner.to_def_id());
    let kind = match *ck.expr_ty(e).kind() {
        ty::Tuple(fields) if fields.len() == 2 && fields[1] == tcx.types.usize => {
            if method.as_str() == "next" && fields[0] == tcx.types.char {
                "item"
            } else if method.as_str() == "count"
                && let ty::Adt(choice, args) = *fields[0].kind()
                && tcx.is_diagnostic_item(sym::Option, choice.did())
                && args.type_at(0) == tcx.types.char
            {
                "single"
            } else {
                return None;
            }
        }
        _ if method.as_str() == "count" && ck.expr_ty(e) == tcx.types.usize => "prefix",
        _ => return None,
    };
    println!(
        "byte_cursor\t{kind}\t{}\t{}\t{}\t{}\t{}\t{field}",
        location(tcx, tcx.def_ident_span(owner)?),
        location(tcx, f.span),
        location(tcx, tcx.def_ident_span(d)?),
        tcx.def_path_str(d),
        tcx.def_path_str(adt.did())
    );
    Some(())
}
