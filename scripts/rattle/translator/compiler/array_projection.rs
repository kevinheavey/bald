//! Expose a local GAT equality to the target as an ordinary projection.
//! All edits refer to the particular projection and its type arguments.
//! Equal-looking fields and equal normalized types are not sufficient.
use super::*;
use hir::def_id::DefId;
use std::collections::HashSet;

#[derive(Copy, Clone)]
struct Equality<'tcx> {
    member: DefId,
    args: ty::GenericArgsRef<'tcx>,
    array: ty::Ty<'tcx>,
    site: Span,
}

impl<'tcx> Equality<'tcx> {
    fn projected(self, ty: ty::Ty<'tcx>) -> bool {
        matches!(*ty.kind(),ty::Alias(_,ty::AliasTy{kind:ty::Projection{def_id},args,..})
            if def_id==self.member && args==self.args)
    }
    fn binding(self, tcx: TyCtxt<'tcx>) -> Option<String> {
        let ty::Param(index) = *self.args[0].as_type()?.kind() else { return None };
        // A second argument may also be a const or a lifetime. Check
        // its kind before reading any of the type-specific data.
        let element = self.args[1].as_type()?;
        let ty::Param(item) = *element.kind() else { return None };
        let ty::Array(elem, n) = *self.array.kind() else { return None };
        let ConstKind::Param(len) = n.kind() else { return None };
        let tr = tcx.trait_of_assoc(self.member)?;
        let [param] = tcx.generics_of(self.member).own_params.as_slice() else { return None };
        (index != item
            && elem == element
            && tcx.generics_of(tr).count() == 1
            && matches!(param.kind, ty::GenericParamDefKind::Type { .. }))
        .then(|| format!("{}\t{}\t{}", index.name, item.name, len.name))
    }
}

fn equality<'tcx>(tcx: TyCtxt<'tcx>, id: DefId) -> Option<Equality<'tcx>> {
    let mut bounds = tcx
        .explicit_clauses_of(id)
        .instantiate_own(tcx, ty::GenericArgs::identity_for_item(tcx, id))
        .filter_map(|(clause, span)| {
            let eq = clause.skip_norm_wip().as_projection_clause()?.no_bound_vars()?;
            let array = eq.term.as_type()?;
            (eq.def_id().is_local() && eq.projection_term.args.len() == 2 && matches!(array.kind(), ty::Array(..)))
                .then_some(Equality { member: eq.def_id(), args: eq.projection_term.args, array, site: span })
        });
    let found = bounds.next()?;
    bounds.next().is_none().then_some(found)
}

// Replacing Index<Range<usize>> on a stored array is justified only
// when every implementation actually stores [Element; length].
fn domain(tcx: TyCtxt<'_>, member: DefId) -> Option<usize> {
    let tr = tcx.trait_of_assoc(member)?;
    let mut count = 0;
    for imp in tcx.all_impls(tr) {
        let item = tcx.associated_items(imp).in_definition_order().find(|a| a.trait_item_def_id() == Some(member))?;
        let [p] = tcx.generics_of(item.def_id).own_params.as_slice() else { return None };
        let ty = tcx.type_of(item.def_id).instantiate_identity().skip_norm_wip();
        let ty::Array(elem, n) = *ty.kind() else { return None };
        if !matches!(elem.kind(),ty::Param(t) if t.index==p.index) || n.try_to_target_usize(tcx).is_none() {
            return None;
        }
        count += 1;
    }
    (count != 0).then_some(count)
}

fn family(tcx: TyCtxt<'_>, member: DefId) -> Option<()> {
    let tr = tcx.trait_of_assoc(member)?;
    let [param] = tcx.generics_of(member).own_params.as_slice() else { return None };
    let owner = tcx.def_path(tr).to_string_no_crate_verbose();
    let name = tcx.item_name(member);
    let mut ranges = Vec::new();
    for &(clause, span) in tcx.explicit_item_bounds(member).skip_binder() {
        let Some(t) = clause.as_trait_clause().and_then(|c| c.no_bound_vars()) else { continue };
        let bound = t.trait_ref;
        let role = if Some(bound.def_id) == tcx.lang_items().index_trait() {
            "index"
        } else if Some(bound.def_id) == tcx.lang_items().index_mut_trait() {
            "index_mut"
        } else {
            continue;
        };
        if matches!(bound.args.type_at(1).kind(),ty::Adt(d,a)
            if Some(d.did())==tcx.lang_items().range_struct() && a.len()==1 && a.type_at(0)==tcx.types.usize)
        {
            ranges.push((role, span));
        }
    }
    let count = if ranges.is_empty() { 0 } else { domain(tcx, member)? };
    println!("array_family\t{owner}\t{name}\t{}\t{count}", param.name);
    for (role, span) in ranges {
        println!("array_range\t{owner}\t{role}\t{}\t{}", location(tcx, span), location(tcx, span.shrink_to_hi()));
    }
    Some(())
}

struct Uses<'tcx> {
    tcx: TyCtxt<'tcx>,
    ck: &'tcx TypeckResults<'tcx>,
    eq: Equality<'tcx>,
    tail: hir::HirId,
}
impl<'tcx> Uses<'tcx> {
    fn emit(&self, role: &str, span: Span) {
        println!(
            "array_use\t{}\t{role}\t{}\t{}",
            location(self.tcx, self.eq.site),
            location(self.tcx, span),
            location(self.tcx, span.shrink_to_hi())
        );
    }

    fn field(&self, e: &'tcx hir::Expr<'tcx>, base: &'tcx hir::Expr<'tcx>) -> Option<()> {
        use ty::adjustment::{Adjust, AutoBorrow, AutoBorrowMutability};
        let ck = self.ck;
        let tcx = self.tcx;
        let ty::Adt(d, args) = *ck.expr_ty_adjusted(base).kind() else { return None };
        if !d.is_struct() || !d.did().is_local() || ck.expr_ty(e) != self.eq.array {
            return None;
        }
        let f = &d.non_enum_variant().fields[ck.field_index(e.hir_id)];
        if !self.eq.projected(tcx.type_of(f.did).instantiate(tcx, args).skip_norm_wip()) {
            return None;
        }
        match tcx.parent_hir_node(e.hir_id) {
            hir::Node::Expr(parent)
                if let ExprKind::AddrOf(hir::BorrowKind::Ref, mutability, _) = parent.kind
                    && ck.expr_adjustments(e).is_empty() =>
            {
                self.emit(if mutability.is_mut() { "lend_mut" } else { "lend" }, parent.span)
            }
            hir::Node::Expr(parent)
                if let ExprKind::MethodCall(_, recv, [_], _) = parent.kind
                    && recv.hir_id == e.hir_id
                    && let Some(target) = ck.type_dependent_def_id(parent.hir_id)
                    && tcx.trait_of_assoc(target) == tcx.lang_items().eq_trait()
                    && tcx.item_name(target).as_str() == "eq"
                    && let [a] = ck.expr_adjustments(e)
                    && matches!(a.kind, Adjust::Borrow(AutoBorrow::Ref(AutoBorrowMutability::Not))) =>
            {
                self.emit("borrow", e.span)
            }
            _ if self.tail == e.hir_id && ck.expr_adjustments(e).is_empty() => self.emit("load", e.span),
            _ => self.emit("unsupported", e.span),
        }
        Some(())
    }

    fn constructor(
        &self,
        e: &'tcx hir::Expr<'tcx>,
        f: &'tcx hir::Expr<'tcx>,
        arg: &'tcx hir::Expr<'tcx>,
    ) -> Option<()> {
        let tcx = self.tcx;
        let ck = self.ck;
        let ty::FnDef(id, _) = *ck.expr_ty(f).kind() else { return None };
        let ty::Adt(d, args) = *ck.expr_ty(e).kind() else { return None };
        if !(d.did().is_local()
            && d.is_struct()
            && d.non_enum_variant().ctor_def_id() == Some(id)
            && ck.expr_ty(arg) == self.eq.array
            && ck.expr_adjustments(arg).is_empty()
            && d.non_enum_variant().fields.len() == 1)
        {
            return None;
        }
        let field = d.non_enum_variant().fields.iter().next()?;
        if self.eq.projected(tcx.type_of(field.did).instantiate(tcx, args).skip_norm_wip()) {
            self.emit("store", arg.span)
        }
        Some(())
    }
}

impl<'tcx> Visitor<'tcx> for Uses<'tcx> {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        match e.kind {
            ExprKind::Field(base, _) => {
                self.field(e, base);
            }
            ExprKind::Call(f, [arg]) => {
                self.constructor(e, f, arg);
            }
            _ => {}
        }
        intravisit::walk_expr(self, e);
    }
}

// Where the trait spells an output in terms of Self::X, preserve
// that spelling even if rustc also accepts the equal type parameter.
fn output<'tcx>(tcx: TyCtxt<'tcx>, id: DefId, method: DefId, decl: DefId, eq: Equality<'tcx>) -> Option<()> {
    let tr = tcx.impl_trait_ref(id).skip_binder();
    if tr.self_ty() != eq.array || !tcx.generics_of(decl).own_params.is_empty() {
        return None;
    }
    let declared = tcx.fn_sig(decl).instantiate(tcx, tr.args).skip_norm_wip().skip_binder().output();
    let actual = tcx.fn_sig(method).instantiate_identity().skip_norm_wip().skip_binder().output();
    let (ty::Ref(_, d, dm), ty::Ref(_, a, am)) = (*declared.kind(), *actual.kind()) else { return None };
    let (ty::Adt(dt, da), ty::Adt(at, aa)) = (*d.kind(), *a.kind()) else { return None };
    if dm != am
        || dt != at
        || !dt.did().is_local()
        || da.len() != 2
        || aa.len() != 2
        || da[0] != eq.args[1]
        || aa[0] != da[0]
        || aa[1] != eq.args[0]
    {
        return None;
    }
    let ty::Alias(_, ty::AliasTy { kind: ty::Projection { def_id }, args, .. }) = *da[1].as_type()?.kind() else {
        return None;
    };
    if !def_id.is_local() || args.len() != 1 || args[0].as_type() != Some(eq.array) {
        return None;
    }
    for (clause, _) in tcx.explicit_clauses_of(id).instantiate_own(tcx, ty::GenericArgs::identity_for_item(tcx, id)) {
        if let Some(bound) = clause.skip_norm_wip().as_projection_clause().and_then(|c| c.no_bound_vars())
            && bound.def_id() == def_id
            && bound.projection_term.args == args
            && bound.term.as_type() == aa[1].as_type()
        {
            println!(
                "array_return\t{}\t{}\t{}",
                location(tcx, eq.site),
                location(tcx, tcx.def_span(method)),
                tcx.item_name(def_id)
            );
            return Some(());
        }
    }
    None
}

pub fn inspect(tcx: TyCtxt<'_>) {
    let mut seen = HashSet::new();
    for free in tcx.hir_free_items() {
        let id = free.owner_id.to_def_id();
        if !matches!(tcx.def_kind(id), DefKind::Impl { .. }) {
            continue;
        }
        let Some(eq) = equality(tcx, id) else { continue };
        let Some(tr) = tcx.trait_of_assoc(eq.member) else { continue };
        let Some(binding) = eq.binding(tcx) else { continue };
        let path = tcx.def_path(tr).to_string_no_crate_verbose();
        if seen.insert(eq.member) && family(tcx, eq.member).is_none() {
            println!("array_invalid\t{path}")
        }
        println!(
            "array_bound\t{path}\t{}\t{}\t{binding}",
            location(tcx, eq.site),
            location(tcx, eq.site.shrink_to_hi())
        );
        for item in tcx.associated_items(id).in_definition_order() {
            if item.is_fn()
                && let Some(owner) = item.def_id.as_local()
            {
                if let Some(decl) = item.trait_item_def_id() {
                    output(tcx, id, item.def_id, decl, eq);
                }
                let body = tcx.hir_body_owned_by(owner).value;
                let tail = if let ExprKind::Block(b, _) = body.kind
                    && let Some(e) = b.expr
                {
                    e.hir_id
                } else {
                    body.hir_id
                };
                Uses { tcx, ck: tcx.typeck(owner), eq, tail }.visit_expr(body)
            }
        }
    }
    constants(tcx, &seen);
}

// Only the const methods of an owner storing one of these projections
// need this compatibility step. Avoid similarly named user methods.
struct Constants<'tcx> {
    tcx: TyCtxt<'tcx>,
    ck: &'tcx TypeckResults<'tcx>,
}

impl<'tcx> Constants<'tcx> {
    fn kind(&self, e: &'tcx hir::Expr<'tcx>) -> Option<&'static str> {
        let ck = self.ck;
        let tcx = self.tcx;
        let core = tcx.lang_items().option_type()?.krate;
        match e.kind {
            ExprKind::Call(f, [arg]) if !f.span.from_expansion() && !arg.span.from_expansion() => {
                let ty::FnDef(id, _) = *ck.expr_ty(f).kind() else { return None };
                if id.krate != core || tcx.def_kind(id) != DefKind::Fn {
                    return None;
                }
                match tcx.def_path(id).to_string_no_crate_verbose().as_str() {
                    "::array::from_ref" => Some("from_ref"),
                    "::array::from_mut" => Some("from_mut"),
                    _ => None,
                }
            }
            ExprKind::MethodCall(method, receiver, [message], _)
                if !method.ident.span.from_expansion()
                    && !message.span.from_expansion()
                    && !receiver.span.from_expansion()
                    && ck.expr_ty(e) == tcx.types.usize
                    && ck.expr_adjustments(receiver).is_empty() =>
            {
                let target = ck.type_dependent_def_id(e.hir_id)?;
                let ty::Adt(def, args) = *ck.expr_ty(receiver).kind() else { return None };
                (Some(def.did()) == tcx.lang_items().option_type()
                    && args.type_at(0) == tcx.types.usize
                    && target.krate == core
                    && tcx.trait_of_assoc(target).is_none()
                    && tcx.item_name(target).as_str() == "expect"
                    && matches!(message.kind, ExprKind::Lit(_)))
                .then_some("expect")
            }
            _ => None,
        }
    }
}
impl<'tcx> Visitor<'tcx> for Constants<'tcx> {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        if !e.span.from_expansion()
            && let Some(role) = self.kind(e)
        {
            println!(
                "array_const\t{role}\t{}\t{}",
                location(self.tcx, e.span),
                location(self.tcx, e.span.shrink_to_hi())
            );
        }
        intravisit::walk_expr(self, e);
    }
}
fn constants(tcx: TyCtxt<'_>, seen: &HashSet<DefId>) {
    if seen.is_empty() {
        return;
    }
    for free in tcx.hir_free_items() {
        let id = free.owner_id.to_def_id();
        if !matches!(tcx.def_kind(id), DefKind::Impl { of_trait: false }) {
            continue;
        }
        let ty::Adt(d, args) = *tcx.type_of(id).instantiate_identity().skip_norm_wip().kind() else { continue };
        if !d.did().is_local()
            || !d.is_struct()
            || !d.non_enum_variant().fields.iter().any(|field| {
                matches!(*tcx.type_of(field.did).instantiate(tcx,args).skip_norm_wip().kind(),
             ty::Alias(_,ty::AliasTy{kind:ty::Projection{def_id},..}) if seen.contains(&def_id))
            })
        {
            continue;
        }
        for item in tcx.associated_items(id).in_definition_order() {
            if item.is_fn()
                && tcx.is_const_fn(item.def_id)
                && let Some(owner) = item.def_id.as_local()
            {
                Constants { tcx, ck: tcx.typeck(owner) }.visit_expr(tcx.hir_body_owned_by(owner).value)
            }
        }
    }
}
