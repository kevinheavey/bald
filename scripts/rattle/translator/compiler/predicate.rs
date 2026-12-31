//! The dialect cannot express some required methods with both an
//! argument-position impl Trait and a return-position impl Trait. Look
//! for the private case in which every consumer already names the same
//! predicate parameter for this trait bound.
use super::*;
use hir::def_id::DefId;
use std::collections::HashMap;

const LIFTED: &str = "__RtPredicate";
fn parameter(t: ty::Ty<'_>) -> Option<ty::ParamTy> {
    match t.kind() {
        ty::Param(p) => Some(*p),
        _ => None,
    }
}

fn predicate(tcx: TyCtxt<'_>, decl: DefId, element: u32, pred: u32) -> Option<usize> {
    let mut arity = None;
    let mut boolean = false;
    let identity = ty::GenericArgs::identity_for_item(tcx, decl);
    for (clause, _) in tcx.explicit_clauses_of(decl).instantiate_own(tcx, identity) {
        let clause = clause.skip_norm_wip();
        if let Some(c) = clause.as_trait_clause() {
            let tr = c.skip_binder().trait_ref;
            if tr.def_id != tcx.lang_items().fn_trait()? || parameter(tr.self_ty())?.index != pred {
                continue;
            }
            let ty::Tuple(args) = tr.args.type_at(1).kind() else { return None };
            if args.is_empty()
                || !args.iter().all(|t| {
                    matches!(t.kind(),ty::Ref(_,i,hir::Mutability::Not)
                if parameter(*i).is_some_and(|p|p.index==element))
                })
            {
                return None;
            }
            if arity.replace(args.len()).is_some() {
                return None;
            }
        } else if let Some(c) = clause.as_projection_clause() {
            let projection = c.skip_binder();
            if projection.def_id() == tcx.lang_items().fn_once_output()?
                && parameter(projection.self_ty())?.index == pred
                && projection.term.as_type()?.is_bool()
            {
                boolean = true;
            }
        }
    }
    boolean.then_some(arity?)
}

fn producer(tcx: TyCtxt<'_>, tr: DefId, method: DefId, lifted: bool) -> Option<usize> {
    let hir::Node::TraitItem(item) = tcx.hir_node_by_def_id(method.as_local()?) else { return None };
    if !matches!(item.kind, hir::TraitItemKind::Fn(_, hir::TraitFn::Required(_))) || item.span.from_expansion() {
        return None;
    }
    let generic = &tcx.generics_of(method).own_params;
    if lifted && !generic.is_empty()
        || !lifted
            && !matches!(generic.as_slice(),[p]
        if matches!(p.kind,ty::GenericParamDefKind::Type{synthetic:true,..}))
    {
        return None;
    }
    let sig = tcx.fn_sig(method).instantiate_identity().skip_norm_wip().skip_binder();
    let [receiver, argument] = sig.inputs() else { return None };
    if parameter(*receiver)?.index != 0
        || !matches!(argument.kind(),ty::Ref(_,t,hir::Mutability::Not)
        if parameter(*t).is_some_and(|p|p.index==2))
    {
        return None;
    }
    let ty::Alias(_, ty::AliasTy { kind: ty::Projection { def_id }, .. }) = *sig.output().kind() else { return None };
    if !tcx.is_impl_trait_in_trait(def_id) {
        return None;
    }
    let it = tcx.lang_items().iterator_trait()?;
    let mut iterator = false;
    let mut value = false;
    for &(p, _) in tcx.explicit_item_bounds(def_id).skip_binder() {
        if let Some(c) = p.as_trait_clause() {
            iterator |= c.skip_binder().trait_ref.def_id == it;
        } else if let Some(c) = p.as_projection_clause() {
            let projection = c.skip_binder();
            value |= tcx.trait_of_assoc(projection.def_id()) == Some(it)
                && projection.term.as_type().and_then(parameter).is_some_and(|p| p.index == 0);
        }
    }
    if !iterator || !value {
        return None;
    }
    predicate(tcx, if lifted { tr } else { method }, 1, 2)
}

struct Candidate {
    tr: DefId,
    method: DefId,
    lifted: bool,
    arity: usize,
    impls: Vec<(DefId, DefId)>,
}
impl Candidate {
    fn identify(tcx: TyCtxt<'_>, tr: DefId) -> Option<Self> {
        if tcx.visibility(tr).is_public() || tcx.def_span(tr).from_expansion() {
            return None;
        }
        let g = tcx.generics_of(tr);
        let lifted = match g.count() {
            2 => false,
            3 if g.param_at(2, tcx).name.as_str() == LIFTED => true,
            _ => return None,
        };
        if !matches!(g.param_at(1, tcx).kind, ty::GenericParamDefKind::Type { has_default: false, .. }) {
            return None;
        }
        let mut methods = tcx
            .associated_items(tr)
            .in_definition_order()
            .filter_map(|a| (tcx.def_kind(a.def_id) == DefKind::AssocFn).then_some(a.def_id))
            .filter_map(|m| Some((m, producer(tcx, tr, m, lifted)?)));
        let (method, arity) = methods.next()?;
        if methods.next().is_some() {
            return None;
        }
        let mut impls = vec![];
        for id in tcx.all_impls(tr) {
            if !id.is_local() || tcx.parent(id) != tcx.parent(tr) || tcx.def_span(id).from_expansion() {
                return None;
            }
            let i = tcx.impl_trait_ref(id).skip_binder();
            let ty::Ref(_, slice, _) = i.self_ty().kind() else { return None };
            let ty::Slice(elt) = slice.kind() else { return None };
            // Elided slice lifetimes can introduce early-bound parameters
            // even though they are absent from the impl's written generics.
            let element = parameter(*elt)?.index;
            let index = element + 1;
            if *elt != i.args.type_at(1)
                || tcx.generics_of(id).count() != index as usize + usize::from(lifted)
                || lifted && parameter(i.args.type_at(2))?.index != index
            {
                return None;
            }
            let m =
                tcx.associated_items(id).in_definition_order().find(|a| a.trait_item_def_id() == Some(method))?.def_id;
            if tcx.def_span(m).from_expansion() || predicate(tcx, if lifted { id } else { m }, element, index)? != arity
            {
                return None;
            }
            impls.push((id, m));
        }
        (!impls.is_empty()).then_some(Self { tr, method, lifted, arity, impls })
    }
    fn report(&self, tcx: TyCtxt<'_>) {
        let name = tcx.def_path(self.tr).to_string_no_crate_verbose();
        let state = if self.lifted { "lifted" } else { "required" };
        let at = |d| location(tcx, tcx.def_ident_span(d).unwrap());
        println!(
            "predicate_method\t{name}\t{state}\t{}\t{}\t{}\t{}\t{}",
            at(self.tr),
            at(self.method),
            tcx.item_name(self.method),
            self.arity,
            self.impls.len()
        );
        for &(id, m) in &self.impls {
            println!(
                "predicate_impl\t{name}\t{}\t{}\t{}",
                tcx.def_path(id).to_string_no_crate_verbose(),
                location(tcx, tcx.def_span(id)),
                at(m)
            );
        }
    }
}

struct Calls<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    ck: &'tcx TypeckResults<'tcx>,
    owner: LocalDefId,
    targets: &'a HashMap<DefId, Candidate>,
}
impl<'tcx> Calls<'_, 'tcx> {
    fn report(&self, e: &'tcx hir::Expr<'tcx>, candidate: &Candidate) -> Option<()> {
        let tcx = self.tcx;
        let args = self.ck.node_args(e.hir_id);
        if args.len() != 3 || e.span.from_expansion() {
            return None;
        }
        let receiver = parameter(args.type_at(0))?;
        let element = parameter(args.type_at(1))?;
        let callback = parameter(args.type_at(2))?;
        let owner = self.owner.to_def_id();
        if tcx.def_kind(owner) != DefKind::AssocFn {
            return None;
        }
        let container = tcx.parent(owner);
        if !matches!(tcx.def_kind(container), DefKind::Impl { of_trait: true })
            || tcx.parent(container) != tcx.parent(candidate.tr)
            || tcx.generics_of(container).count() <= callback.index as usize
            || predicate(tcx, container, element.index, callback.index)? != candidate.arity
        {
            return None;
        }
        let mut selected = None;
        for (clause, span) in
            tcx.explicit_clauses_of(container).instantiate_own(tcx, ty::GenericArgs::identity_for_item(tcx, container))
        {
            if let Some(p) = clause.skip_norm_wip().as_trait_clause() {
                let tr = p.skip_binder().trait_ref;
                if tr.def_id == candidate.tr && tr.args[..] == args[..tr.args.len()] {
                    if selected.is_some() || span.from_expansion() {
                        return None;
                    }
                    selected = Some(span);
                }
            }
        }
        let bound = selected?;
        println!(
            "predicate_use\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            tcx.def_path(candidate.tr).to_string_no_crate_verbose(),
            location(tcx, bound),
            location(tcx, bound.shrink_to_hi()),
            tcx.def_path(owner).to_string_no_crate_verbose(),
            receiver.name,
            element.name,
            callback.name,
            location(tcx, e.span)
        );
        Some(())
    }
}
impl<'tcx> Visitor<'tcx> for Calls<'_, 'tcx> {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        let method = match e.kind {
            ExprKind::MethodCall(..) => self.ck.type_dependent_def_id(e.hir_id),
            ExprKind::Path(ref q) => match self.ck.qpath_res(q, e.hir_id) {
                Res::Def(DefKind::AssocFn, d) => Some(d),
                _ => None,
            },
            _ => None,
        };
        if let Some(c) = method.and_then(|d| self.targets.get(&d))
            && (!matches!(e.kind, ExprKind::MethodCall(..)) || self.report(e, c).is_none())
        {
            println!("predicate_unsupported\t{}", self.tcx.def_path(c.tr).to_string_no_crate_verbose());
        }
        intravisit::walk_expr(self, e);
    }
}

pub fn inspect(tcx: TyCtxt<'_>) {
    let mut targets = HashMap::new();
    for item in tcx.hir_free_items() {
        let id = item.owner_id.to_def_id();
        if tcx.def_kind(id) == DefKind::Trait
            && let Some(c) = Candidate::identify(tcx, id)
        {
            c.report(tcx);
            targets.insert(c.method, c);
        }
    }
    if targets.is_empty() {
        return;
    }
    for owner in tcx.hir_body_owners() {
        let mut visitor = Calls { tcx, ck: tcx.typeck(owner), owner, targets: &targets };
        visitor.visit_body(tcx.hir_body_owned_by(owner));
    }
}
