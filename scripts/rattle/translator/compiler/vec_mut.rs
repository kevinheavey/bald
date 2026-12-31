//! Record direct, crate-private AsMut<Vec<_>> bounds. The extra trait
//! lives only in the staged module. It cannot add impls to core or Vec.
use super::{
    Callbacks, Compilation, Compiler, DefKind, ExprKind, Res, TyCtxt, TypeckResults, Visitor, forward, hir, intravisit,
    location, ty,
};
use hir::def_id::DefId;
use rustc_span::sym;
use std::collections::HashSet;

fn helper(tcx: TyCtxt<'_>, def: DefId) -> bool {
    def.is_local() && tcx.def_path(def).to_string_no_crate_verbose() == "::__rt_vec_mut::AsMut"
}

fn private(tcx: TyCtxt<'_>, owner: DefId) -> bool {
    let visible = tcx.effective_visibilities(());
    let closed = |id: DefId| id.as_local().is_some_and(|j| !visible.is_reachable(j) && !visible.is_exported(j));
    let private_impl = |id: DefId| {
        matches!(tcx.def_kind(id), DefKind::Impl { of_trait: false })
            && matches!(*tcx.type_of(id).instantiate_identity().skip_norm_wip().kind(),
                ty::Adt(adt, _) if closed(adt.did()))
    };
    match tcx.def_kind(owner) {
        DefKind::Struct | DefKind::Fn => closed(owner),
        DefKind::Impl { .. } => private_impl(owner),
        DefKind::AssocFn => closed(owner) && private_impl(tcx.parent(owner)),
        _ => false,
    }
}

fn vector(tcx: TyCtxt<'_>, path: &hir::Path<'_>) -> bool {
    let Some(last) = path.segments.last() else { return false };
    let [hir::GenericArg::Type(target)] = last.args().args else { return false };
    let hir::TyKind::Path(hir::QPath::Resolved(None, target)) = target.kind else { return false };
    matches!(target.res, Res::Def(DefKind::Struct, id) if tcx.is_diagnostic_item(sym::Vec, id))
        && target.segments.last().is_some_and(|s| s.args().args.len() == 1)
}

fn bounds(tcx: TyCtxt<'_>, pred: &hir::WherePredicate<'_>, discover: bool, params: &mut HashSet<DefId>) {
    let owner = pred.hir_id.owner.to_def_id();
    let hir::WherePredicateKind::BoundPredicate(b) = pred.kind else { return };
    let hir::TyKind::Path(hir::QPath::Resolved(None, subject)) = b.bounded_ty.kind else { return };
    let Res::Def(DefKind::TyParam, param) = subject.res else { return };
    if tcx.parent(param) != owner {
        return;
    }
    for bound in b.bounds {
        let hir::GenericBound::Trait(t) = bound else { continue };
        let Some(id) = t.trait_ref.trait_def_id() else { continue };
        let path = t.trait_ref.path;
        let after = helper(tcx, id);
        if (!after && forward::standard(tcx, id) != Some("AsMut")) || !vector(tcx, path) || !private(tcx, owner) {
            continue;
        }
        if tcx.is_automatically_derived(owner) {
            continue;
        }
        if discover && after {
            continue;
        }
        params.insert(param);
        if discover {
            continue;
        }
        if t.span.from_expansion() || path.span.from_expansion() || (!after && path.segments.len() != 1) {
            println!("unsupported\tindirect vector bound\t{}", location(tcx, path.span));
            continue;
        }
        let Some(index) = tcx.generics_of(owner).param_def_id_to_index(tcx, param) else {
            println!("unsupported\tunknown vector parameter\t{}", location(tcx, path.span));
            continue;
        };
        // The test executable and the library have distinct crate IDs.
        // Compare the local path between them. Keep full hashes for call
        // targets within a single configuration.
        println!(
            "bound\t{after}\t{}\t{}\t{index}",
            location(tcx, path.span),
            tcx.def_path(owner).to_string_no_crate_verbose()
        );
    }
}

pub struct Inspect;

pub fn discover(tcx: TyCtxt<'_>) {
    let mut params = HashSet::new();
    tcx.hir_visit_all_item_likes_in_crate(&mut Bounds(tcx, true, &mut params));
    // A generic bound alone may be used only by a custom implementation,
    // with no need for Vec's missing identity impl.
    if !params.is_empty() {
        inspect_calls(tcx, &params, true);
    }
}
struct Bounds<'tcx, 'a>(TyCtxt<'tcx>, bool, &'a mut HashSet<DefId>);
impl<'tcx> Visitor<'tcx> for Bounds<'tcx, '_> {
    fn visit_where_predicate(&mut self, pred: &'tcx hir::WherePredicate<'tcx>) {
        bounds(self.0, pred, self.1, self.2);
        intravisit::walk_where_predicate(self, pred);
    }
}

struct Calls<'tcx, 'a> {
    tcx: TyCtxt<'tcx>,
    ck: &'tcx TypeckResults<'tcx>,
    owner: DefId,
    params: &'a HashSet<DefId>,
    discover: bool,
}

impl<'tcx> Calls<'tcx, '_> {
    fn concrete(&self, id: DefId, args: ty::GenericArgsRef<'tcx>) {
        if !id.is_local() || !matches!(self.tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn | DefKind::Ctor(..)) {
            return;
        }
        let tcx = self.tcx;
        let to = tcx.generics_of(id);
        for (index, arg) in args.iter().enumerate().take(to.count()) {
            let Some(actual) = arg.as_type() else { continue };
            let param = to.param_at(index, tcx).def_id;
            if !self.params.contains(&param) {
                continue;
            }
            let mut view = actual;
            while let ty::Ref(_, inner, hir::Mutability::Mut) = *view.kind() {
                view = inner;
            }
            if super::join::vector(tcx, view).is_some() {
                if self.discover {
                    println!("vec_mut_candidate");
                } else {
                    // The name rustc synthesizes for an argument-position
                    // impl Trait includes its path. Its owner and parameter
                    // index identify the same slot after qualification.
                    println!(
                        "instantiation\t{:?}\t{:?}:{index}\t{:?}",
                        tcx.def_path_hash(self.owner),
                        tcx.def_path_hash(tcx.parent(param)),
                        tcx.type_id_hash(actual)
                    );
                }
            }
        }
    }

    fn observe(&self, e: &'tcx hir::Expr<'tcx>) {
        let Self { tcx, ck, owner, .. } = *self;
        let target = match e.kind {
            ExprKind::Path(_) => match *ck.expr_ty(e).kind() {
                ty::FnDef(id, _) => Some(id),
                _ => None,
            },
            _ => ck.type_dependent_def_id(e.hir_id),
        };
        let Some(id) = target else { return };
        let args = ck.node_args(e.hir_id);
        self.concrete(id, args);
        if self.discover {
            return;
        }
        let key = tcx.def_path_hash(owner);
        if let Some(tr) = tcx.trait_of_assoc(id)
            && (helper(tcx, tr) || forward::standard(tcx, tr) == Some("AsMut"))
        {
            let from = tcx.generics_of(tcx.typeck_root_def_id_local(owner.expect_local()));
            if args.len() == 2
                && let ty::Param(receiver) = *args.type_at(0).kind()
                && (receiver.index as usize) < from.count()
                && self.params.contains(&from.param_at(receiver.index as usize, tcx).def_id)
                && super::join::vector(tcx, args.type_at(1)).is_some()
                && matches!(e.kind, ExprKind::MethodCall(_, _, [], _))
                && tcx.item_name(id).as_str() == "as_mut"
                && matches!(*ck.expr_ty(e).kind(), ty::Ref(_, result, hir::Mutability::Mut) if result==args.type_at(1))
            {
                println!(
                    "vector_call\t{}\t{key:?}\t{}\t{:?}",
                    helper(tcx, tr),
                    receiver.index,
                    tcx.type_id_hash(args.type_at(1))
                );
                return;
            }
            if helper(tcx, tr) {
                println!("unsupported\tindirect vector conversion\t{}", location(tcx, e.span));
            }
        }
        println!("call\t{key:?}\t{:?}\t{:?}", tcx.def_path_hash(id), tcx.type_id_hash(ck.expr_ty(e)));
    }
}

impl<'tcx> Visitor<'tcx> for Calls<'tcx, '_> {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        self.observe(e);
        intravisit::walk_expr(self, e);
    }
}

fn inspect_calls(tcx: TyCtxt<'_>, params: &HashSet<DefId>, discover: bool) {
    for owner in tcx.hir_body_owners() {
        let id = owner.to_def_id();
        if tcx.def_path(id).to_string_no_crate_verbose().starts_with("::__rt_vec_mut::") {
            if !discover {
                println!("helper");
            }
            continue;
        }
        let mut calls = Calls { tcx, ck: tcx.typeck(owner), owner: id, params, discover };
        calls.visit_body(tcx.hir_body_owned_by(owner));
    }
}

impl Callbacks for Inspect {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let mut params = HashSet::new();
        tcx.hir_visit_all_item_likes_in_crate(&mut Bounds(tcx, false, &mut params));
        for it in tcx.hir_free_items() {
            let d = it.owner_id.to_def_id();
            if matches!(tcx.def_kind(d), DefKind::Impl { of_trait: true })
                && helper(tcx, tcx.impl_trait_ref(d).skip_binder().def_id)
            {
                println!("implementation\t{}", tcx.def_path(d).to_string_no_crate_verbose());
            }
        }
        inspect_calls(tcx, &params, false);
        println!("complete");
        Compilation::Stop
    }
}
