//! Rattle needs some implied bounds written explicitly. Select by
//! definition identity. The Rust method's caller contract is the trait
//! declaration, including when the implementation has a weaker bound.
use super::*;
use hir::def_id::DefId;

// Ask rustc for requirements implied by well-formedness of the receiver
// record. Instantiating at the impl is essential: both its type parameters
// and its lifetimes can have different names or positions.
pub fn implied_projection(tcx: TyCtxt<'_>, id: DefId) -> Option<()> {
    let tr = tcx.impl_trait_ref(id).skip_binder();
    if !tr.def_id.is_local() || tcx.def_span(id).from_expansion() {
        return None;
    }
    let ty::Adt(adt, args) = *tr.self_ty().kind() else { return None };
    if !adt.did().is_local() || !adt.is_struct() {
        return None;
    }
    for &(clause, span) in tcx.inferred_outlives_of(adt.did()) {
        let clause = ty::EarlyBinder::bind(tcx, clause).instantiate(tcx, args).skip_norm_wip();
        let Some(ty::ClauseKind::TypeOutlives(ty::OutlivesClause(ty, region))) = clause.kind().no_bound_vars() else {
            continue;
        };
        let ty::Alias(_, ty::AliasTy { kind: ty::Projection { def_id }, args, .. }) = *ty.kind() else { continue };
        let ty::Param(param) = args.type_at(0).kind() else { continue };
        let ty::ReEarlyParam(life) = region.kind() else { continue };
        if span.from_expansion()
            || !def_id.is_local()
            || !tcx.generics_of(def_id).own_params.is_empty()
            || matches!(life.name.as_str(), "'_" | "")
        {
            continue;
        }
        let explicit = tcx
            .explicit_clauses_of(id)
            .instantiate_own(tcx, ty::GenericArgs::identity_for_item(tcx, id))
            .any(|(c, _)| c.skip_norm_wip() == clause);
        let kind = if explicit { "explicit_outlives" } else { "implied_outlives" };
        println!(
            "{kind}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            location(tcx, tcx.def_span(id)),
            location(tcx, span),
            tcx.def_path(id).to_string_no_crate_verbose(),
            tcx.def_path_str(adt.did()),
            tcx.def_path_str(tr.def_id),
            tcx.def_path_str(def_id),
            param.name,
            tcx.item_name(def_id),
            life.name
        );
    }
    Some(())
}

// A default method can require its own trait with a tuple equality on
// an inherited associated type. On a direct call the dialect can pick
// the implicit, unconstrained Self bound and lose that equality.
fn pair_bound<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: DefId,
    args: ty::GenericArgsRef<'tcx>,
) -> Option<(DefId, (DefId, ty::Ty<'tcx>), Span)> {
    let mut bound = None;
    let mut equality = None;
    for (clause, span) in tcx.explicit_clauses_of(def).instantiate_own(tcx, args) {
        let clause = clause.skip_norm_wip();
        if let Some(t) = clause.as_trait_clause().and_then(|t| t.no_bound_vars()) {
            let id = t.trait_ref.def_id;
            if id.is_local() && t.trait_ref.args.len() == 1 && matches!(t.self_ty().kind(),ty::Param(p) if p.index==0) {
                if bound.is_some() || span.from_expansion() {
                    return None;
                }
                bound = Some((id, span));
            }
        } else if let Some(p) = clause.as_projection_clause().and_then(|t| t.no_bound_vars())
            && p.projection_term.args.len() == 1
            && matches!(p.self_ty().kind(),ty::Param(param) if param.index==0)
            && let ty::Tuple(fields) = p.term.as_type()?.kind()
            && fields.len() == 2
            && fields.iter().all(|t| matches!(t.kind(),ty::Param(param) if param.index!=0))
        {
            if equality.is_some() || span.from_expansion() {
                return None;
            }
            equality = Some((p.def_id(), p.term.as_type()?));
        }
    }
    let (id, span) = bound?;
    Some((id, equality?, span))
}

pub fn forwarded_pair<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<()> {
    let ExprKind::Call(func, [arg, ..]) = e.kind else { return None };
    if e.span.from_expansion()
        || !ck.expr_adjustments(arg).is_empty()
        || !matches!(ck.expr_ty(arg).kind(),ty::Param(p) if p.index==0)
        || tcx.def_kind(owner) != DefKind::AssocFn
    {
        return None;
    }
    let owner = owner.to_def_id();
    let parent = tcx.parent(owner);
    if tcx.def_kind(parent) != DefKind::Trait || tcx.generics_of(parent).count() != 1 {
        return None;
    }
    let ty::FnDef(target, args) = *ck.expr_ty(func).kind() else { return None };
    if !target.is_local() || tcx.def_kind(target) != DefKind::Fn {
        return None;
    }
    let self_ty = ck.expr_ty(arg);
    if !self_ty.is_sized(tcx, ty::TypingEnv::post_analysis(tcx, parent)) {
        return None;
    }
    let (bound, lhs, left) = pair_bound(tcx, owner, ty::GenericArgs::identity_for_item(tcx, owner))?;
    let (other, rhs, right) = pair_bound(tcx, target, args.no_bound_vars()?)?;
    let assoc = lhs.0;
    if lhs != rhs || bound != other || !assoc.is_local() || tcx.parent(assoc) == parent {
        return None;
    }
    let name = |id| tcx.def_path(id).to_string_no_crate_verbose();
    let decl = tcx.def_ident_span(parent)?;
    if decl.from_expansion() {
        return None;
    }
    println!(
        "forwarded_pair\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
        name(parent),
        name(bound),
        name(owner),
        name(target),
        name(assoc),
        location(tcx, decl),
        location(tcx, left),
        location(tcx, left.shrink_to_hi()),
        location(tcx, right),
        location(tcx, right.shrink_to_hi())
    );
    Some(())
}

// Once a chain moves into a generic fold adapter, Rattle may not infer
// both types of an AsRef function item. Keep the very same item, making
// its receiver and selected bound explicit. Never invent a closure here.
pub fn map_projection<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<()> {
    let ExprKind::MethodCall(_, _, [item], _) = e.kind else { return None };
    let ExprKind::Path(hir::QPath::Resolved(receiver, path)) = item.kind else { return None };
    if e.span.from_expansion() || item.span.from_expansion() || !ck.expr_adjustments(item).is_empty() {
        return None;
    }
    let ty::FnDef(id, args) = *ck.expr_ty(item).kind() else { return None };
    let args = args.no_bound_vars()?;
    if args.len() != 2 || tcx.item_name(id).as_str() != "as_ref" {
        return None;
    }
    let tr = tcx.trait_of_assoc(id)?;
    if tr.krate != tcx.get_diagnostic_item(rustc_span::sym::From)?.krate
        || tcx.def_path(tr).to_string_no_crate_verbose() != "::convert::AsRef"
    {
        return None;
    }
    let map = ck.type_dependent_def_id(e.hir_id)?;
    if tcx.item_name(map).as_str() != "map" || tcx.trait_of_assoc(map)? != tcx.lang_items().iterator_trait()? {
        return None;
    }
    let ty::Param(p) = args.type_at(0).kind() else { return None };
    let owner = tcx.typeck_root_def_id_local(owner).to_def_id();
    if !matches!(tcx.def_kind(owner), DefKind::Fn | DefKind::AssocFn) {
        return None;
    }
    let decl = tcx.generics_of(owner).param_at(p.index as usize, tcx);
    if !matches!(decl.kind, ty::GenericParamDefKind::Type { synthetic: false, .. }) {
        return None;
    }
    let identity = ty::GenericArgs::identity_for_item(tcx, owner);
    let mut matching = tcx.explicit_clauses_of(owner).instantiate_own(tcx, identity).filter_map(|(clause, span)| {
        let predicate = clause.skip_norm_wip().as_trait_clause()?.no_bound_vars()?;
        (predicate.trait_ref.def_id == tr && predicate.trait_ref.args == args).then_some(span)
    });
    let bound = matching.next()?;
    if matching.next().is_some() || bound.from_expansion() {
        return None;
    }
    let start = location(tcx, item.span);
    // A test harness has a different crate hash. This parameter belongs
    // to the enclosing local function in both compilations.
    let key = tcx.def_path(decl.def_id).to_string_no_crate_verbose();
    if receiver.is_some() {
        println!("mapped_projection\t{start}\t{key:?}");
    } else if path.segments.iter().all(|s| s.args.is_none()) {
        println!(
            "map_projection\t{start}\t{}\t{key:?}\t{}\t{}\t{}",
            location(tcx, item.span.shrink_to_hi()),
            p.name,
            location(tcx, bound),
            location(tcx, bound.shrink_to_hi())
        );
    }
    Some(())
}

pub struct Iterators<'tcx>(pub TyCtxt<'tcx>);
impl<'tcx> Visitor<'tcx> for Iterators<'tcx> {
    fn visit_where_predicate(&mut self, predicate: &'tcx hir::WherePredicate<'tcx>) {
        let tcx = self.0;
        if let hir::WherePredicateKind::BoundPredicate(p) = predicate.kind
            && p.bound_generic_params.is_empty()
        {
            for bound in p.bounds {
                let hir::GenericBound::Trait(poly) = bound else { continue };
                let path = poly.trait_ref.path;
                if path.span.from_expansion() || !poly.bound_generic_params.is_empty() {
                    continue;
                }
                let Some(id) = poly.trait_ref.trait_def_id() else { continue };
                let Some(end) = path.segments.last() else { continue };
                let args = end.args();
                let kind = forward::standard(tcx, id);
                if matches!(kind, Some("Iterator" | "DoubleEndedIterator"))
                    && args.args.is_empty()
                    && let [item] = args.constraints
                    && item.ident.name.as_str() == "Item"
                    && matches!(item.kind, hir::AssocItemConstraintKind::Bound { .. })
                {
                    let tag = if kind == Some("Iterator") { "own_item_bound" } else { "iterator_item_bound" };
                    println!("{tag}\t{}\t{}", location(tcx, path.span), location(tcx, path.span.shrink_to_hi()));
                }
            }
        }
        intravisit::walk_where_predicate(self, predicate);
    }
}

fn single<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: DefId,
    args: ty::GenericArgsRef<'tcx>,
    index: u32,
) -> Option<(ty::TraitRef<'tcx>, Span)> {
    let mut found = None;
    for (raw, span) in tcx.explicit_clauses_of(def).instantiate_own(tcx, args) {
        let predicate = raw.skip_norm_wip();
        let Some(bound) = predicate.as_trait_clause() else { continue };
        if !bound.bound_vars().is_empty() {
            continue;
        }
        let tr = bound.skip_binder().trait_ref;
        if !tr.def_id.is_local()
            || tr.args.len() != 2
            || tr.args[1].as_type().is_none()
            || !matches!(tr.self_ty().kind(),ty::Param(p) if p.index==index)
        {
            continue;
        }
        if found.is_some() || span.from_expansion() {
            return None;
        }
        found = Some((tr, span));
    }
    found
}

pub fn method<'tcx>(tcx: TyCtxt<'tcx>, imp: DefId, tr: ty::TraitRef<'tcx>, decl: DefId, def: DefId) -> Option<()> {
    if !matches!(tcx.def_kind(def), DefKind::AssocFn) || tr.args.len() != 1 {
        return None;
    }
    let [param] = tcx.generics_of(def).own_params.as_slice() else { return None };
    let [formal] = tcx.generics_of(decl).own_params.as_slice() else { return None };
    if param.name != formal.name
        || !matches!(param.kind, ty::GenericParamDefKind::Type { synthetic: false, .. })
        || !matches!(formal.kind, ty::GenericParamDefKind::Type { synthetic: false, .. })
    {
        return None;
    }
    let args = ty::GenericArgs::identity_for_item(tcx, def);
    let from = args.rebase_onto(tcx, imp, tr.args);
    let (target, span) = single(tcx, def, args, param.index)?;
    let (source, original) = single(tcx, decl, from, param.index)?;
    let key = || format!("{:?}", tcx.def_path_hash(def));
    let env = ty::TypingEnv::post_analysis(tcx, def);
    let normalize = |tr| tcx.try_normalize_erasing_regions(env, ty::Unnormalized::new_wip(tr)).ok();
    if target.def_id == source.def_id {
        if normalize(source)? == normalize(target)? {
            println!("same_method_bound\t{}", key());
        }
        return None;
    }
    let mut implied = rustc_trait_selection::traits::supertraits(tcx, ty::Binder::dummy(source))
        .filter(|s| s.bound_vars().is_empty() && s.skip_binder().def_id == target.def_id);
    let parent = implied.next()?.skip_binder();
    if implied.next().is_some() || normalize(parent)? != normalize(target)? {
        return None;
    }
    let location_pair = |s: Span| format!("{}\t{}", location(tcx, s), location(tcx, s.shrink_to_hi()));
    println!("method_bound\t{}\t{}\t{}", key(), location_pair(span), location_pair(original));
    Some(())
}

// Rattle cannot infer a trait argument that is only selected by the
// receiver's where clause. Restrict qualification to a by-value delegate.
// Repeating these checks after the edit also checks the actual substitutions
// made by rustc for the explicit function call.
pub fn projected_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<()> {
    use ty::TypeVisitableExt;
    let (phase, lhs, rhs, method, args) = match e.kind {
        ExprKind::MethodCall(segment, lhs, [rhs], _) if segment.args.is_none() => {
            ("inferred", lhs, rhs, ck.type_dependent_def_id(e.hir_id)?, ck.node_args(e.hir_id))
        }
        ExprKind::Call(f, [lhs, rhs]) if !f.span.from_expansion() => {
            let ty::FnDef(method, args) = *ck.expr_ty(f).kind() else { return None };
            ("qualified", lhs, rhs, method, args.no_bound_vars()?)
        }
        _ => return None,
    };
    if args.len() != 3
        || !method.is_local()
        || tcx.def_kind(method) != DefKind::AssocFn
        || tcx.def_kind(owner) != DefKind::AssocFn
        || e.span.from_expansion()
        || !tcx.generics_of(method).own_params.is_empty()
        || !tcx.generics_of(owner).own_params.is_empty()
    {
        return None;
    }
    let trait_id = tcx.trait_of_assoc(method)?;
    let caller = owner.to_def_id();
    let (imp, DefKind::Impl { .. }) = tcx.assoc_parent(caller)? else { return None };
    if tcx.def_span(imp).from_expansion() || tcx.def_span(caller).from_expansion() {
        return None;
    }
    let body = tcx.hir_body_owned_by(owner);
    let [a, b] = body.params else { return None };
    let hir::PatKind::Binding(hir::BindingMode::NONE, this, name, None) = a.pat.kind else { return None };
    let hir::PatKind::Binding(hir::BindingMode::NONE, other, _, None) = b.pat.kind else { return None };
    let ExprKind::Block(block, None) = body.value.kind else { return None };
    if !block.stmts.is_empty()
        || block.expr?.hir_id != e.hir_id
        || name.name.as_str() != "self"
        || box_slice::binding(ck, lhs)? != this
        || box_slice::binding(ck, rhs)? != other
        || [lhs, rhs].iter().any(|x| x.span.from_expansion() || !ck.expr_adjustments(x).is_empty())
    {
        return None;
    }
    let receiver = tcx.type_of(imp).instantiate_identity().skip_norm_wip();
    let input = args[1].as_type()?;
    let key = args[2].as_type()?;
    let ty::Alias(_, ty::AliasTy { kind: ty::Projection { def_id }, .. }) = *key.kind() else { return None };
    if !key.has_param()
        || !def_id.is_local()
        || !matches!(input.kind(), ty::Param(_))
        || args[0].as_type()? != receiver
        || ck.expr_ty(lhs) != receiver
        || ck.expr_ty(rhs) != input
    {
        return None;
    }
    // The projected parameter cannot occur in either input of the
    // declaration. In particular, never move an implicit borrow into UFCS.
    let sig = tcx.fn_sig(method).instantiate_identity().skip_norm_wip().no_bound_vars()?;
    let [first, second] = sig.inputs() else { return None };
    if !matches!(first.kind(),ty::Param(p) if p.index==0) || !matches!(second.kind(),ty::Param(p) if p.index==1) {
        return None;
    }
    let mut matched = None;
    for (clause, span) in
        tcx.explicit_clauses_of(imp).instantiate_own(tcx, ty::GenericArgs::identity_for_item(tcx, imp))
    {
        let Some(bound) = clause.skip_norm_wip().as_trait_clause().and_then(|t| t.no_bound_vars()) else { continue };
        if bound.trait_ref.def_id == trait_id && bound.trait_ref.args == args {
            if span.from_expansion() || matched.replace(span).is_some() {
                return None;
            }
        }
    }
    let span = matched?;
    // DefPathHash includes the crate disambiguator, which can differ
    // in a test build. Compare the declaration sites between modes
    // and the hashes before and after within each mode.
    let ids = [caller, method, trait_id, def_id];
    let mut sites = Vec::new();
    for id in ids {
        let pos = tcx.def_ident_span(id)?;
        if pos.from_expansion() {
            return None;
        }
        sites.push(location(tcx, pos));
    }
    println!(
        "projected_call\t{phase}\t{}\t{}\t{}\t{}\t{}\t{:?}",
        location(tcx, e.span),
        location(tcx, e.span.shrink_to_hi()),
        location(tcx, span),
        location(tcx, span.shrink_to_hi()),
        sites.join("\t"),
        ids.map(|id| tcx.def_path_hash(id))
    );
    Some(())
}
