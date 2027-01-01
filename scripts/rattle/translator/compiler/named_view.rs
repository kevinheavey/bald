//! Check a public, transparent named slice behind a shared reference.
//! Compare that reference to the replacement value, including its ABI,
//! the pointer conversion, field reads and definitions selected at calls.
use super::{
    Callbacks, Compilation, Compiler, DefKind, ExprKind, TyCtxt, TypeckResults, hir, intravisit, location, ty,
};
use hir::{Mutability::Not, def_id::DefId};
use rustc_span::sym;

pub(super) struct Inspect(pub String);

struct View<'tcx> {
    tcx: TyCtxt<'tcx>,
    id: DefId,
    element: ty::Ty<'tcx>,
    slice: ty::Ty<'tcx>,
    field: DefId,
    after: bool,
}

fn shape<'tcx>(tcx: TyCtxt<'tcx>, id: DefId) -> Option<View<'tcx>> {
    let adt = tcx.adt_def(id);
    if !adt.repr().transparent()
        || !tcx.parent(id).is_crate_root()
        || !tcx.visibility(id).is_public()
        || !tcx.effective_visibilities(()).is_exported(id.expect_local())
        || tcx.def_span(id).from_expansion()
    {
        return None;
    }
    let [field] = adt.non_enum_variant().fields.raw.as_slice() else { return None };
    if tcx.visibility(field.did).is_public() || field.name.as_str().starts_with(|c: char| c.is_ascii_digit()) {
        return None;
    }
    let ty = tcx.type_of(field.did).instantiate_identity().skip_norm_wip();
    let (slice, after) = match *ty.kind() {
        ty::Ref(_, s, Not) => (s, true),
        ty::Slice(..) => (ty, false),
        _ => return None,
    };
    let ty::Slice(element) = *slice.kind() else { return None };
    if !element.is_integral() || tcx.generics_of(id).count() != usize::from(after) {
        return None;
    }
    Some(View { tcx, id, element, slice, field: field.did, after })
}

pub(super) fn candidate(tcx: TyCtxt<'_>, id: DefId) {
    if let Some(v @ View { after: false, .. }) = shape(tcx, id)
        && tcx.hir_free_items().any(|i| {
            let def = i.owner_id.to_def_id();
            matches!(tcx.def_kind(def), DefKind::Impl { of_trait: true })
                && Some(tcx.impl_trait_ref(def).skip_binder().def_id) == tcx.lang_items().deref_trait()
                && tcx.associated_items(def).in_definition_order().any(|item| {
                    tcx.def_kind(item.def_id) == DefKind::AssocTy
                        && v.nominal(tcx.type_of(item.def_id).instantiate_identity().skip_norm_wip())
                })
        })
    {
        println!("named_view_candidate\t{}", tcx.item_name(id));
    }
}

impl<'tcx> View<'tcx> {
    fn nominal(&self, t: ty::Ty<'tcx>) -> bool {
        matches!(*t.kind(),ty::Adt(adt,_) if adt.did()==self.id)
    }

    fn contains(&self, t: ty::Ty<'tcx>) -> bool {
        t.walk().filter_map(|a| a.as_type()).any(|arg| self.nominal(arg))
    }

    fn inventory(&self) -> Option<()> {
        let tcx = self.tcx;
        let ty = tcx.type_of(self.id).instantiate_identity().skip_norm_wip();
        let shared = |t| ty::Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, t);
        let carried = if self.after { ty } else { shared(ty) };
        let env = ty::TypingEnv::fully_monomorphized();
        let a = tcx.layout_of(env.as_query_input(carried)).ok()?;
        let b = tcx.layout_of(env.as_query_input(shared(self.slice))).ok()?;
        if a.size != b.size || a.align != b.align || a.backend_repr != b.backend_repr {
            return None;
        }
        println!(
            "shape\t{}\t{}\t{}\t{}\t{}\t{}\t{:?}",
            self.after,
            location(tcx, tcx.def_ident_span(self.id)?),
            tcx.item_name(self.field),
            self.element,
            a.size.bytes(),
            a.align.abi.bytes(),
            tcx.def_path_hash(self.id)
        );
        let core = tcx.get_diagnostic_item(sym::From)?.krate;
        for item in tcx.hir_free_items() {
            let id = item.owner_id.to_def_id();
            if !matches!(tcx.def_kind(id), DefKind::Impl { of_trait: true }) {
                continue;
            }
            let tr = tcx.impl_trait_ref(id).skip_binder();
            let target = tr.self_ty();
            let span = tcx.hir_item(item).span;
            if tcx.is_automatically_derived(id) && self.nominal(target) {
                if tr.def_id.krate != core {
                    return None;
                }
                println!("derive\tcore{}", tcx.def_path(tr.def_id).to_string_no_crate_verbose());
                continue;
            }
            if self.after || tr.def_id.krate != core {
                continue;
            }
            if self.nominal(target) && Some(tr.def_id) == tcx.lang_items().eq_trait() {
                let other = tr.args.types().nth(1)?;
                let ty::Adt(rhs, _) = *other.kind() else {
                    return None;
                };
                let mut methods = tcx.associated_items(id).in_definition_order();
                let method = methods.next()?.def_id;
                if !rhs.did().is_local()
                    || self.nominal(other)
                    || methods.next().is_some()
                    || tcx.item_name(method).as_str() != "eq"
                {
                    return None;
                }
                println!(
                    "compare_owner\t{}\t{:?}\t{}",
                    location(tcx, span),
                    tcx.def_path_hash(rhs.did()),
                    location(tcx, tcx.def_ident_span(method)?)
                );
                continue;
            }
            let assoc = || {
                tcx.associated_items(id)
                    .in_definition_order()
                    .find(|i| tcx.def_kind(i.def_id) == DefKind::AssocTy)
                    .map(|i| tcx.type_of(i.def_id).instantiate_identity().skip_norm_wip())
            };
            let role = if Some(tr.def_id) == tcx.lang_items().deref_trait() && assoc().is_some_and(|t| self.nominal(t))
            {
                "Deref"
            } else if tr.args.types().nth(1).is_some_and(|t| self.nominal(t)) {
                if tcx.is_diagnostic_item(sym::AsRef, tr.def_id) {
                    "AsRef"
                } else if tcx.def_path(tr.def_id).to_string_no_crate_verbose() == "::borrow::Borrow" {
                    "Borrow"
                } else {
                    continue;
                }
            } else {
                continue;
            };
            let ty::Adt(owner, _) = *target.kind() else { return None };
            if !owner.did().is_local() || !tcx.parent(owner.did()).is_crate_root() {
                return None;
            }
            println!(
                "projection\t{}\t{role}\t{}\t{:?}",
                location(tcx, span),
                tcx.item_name(owner.did()),
                tcx.def_path_hash(owner.did())
            );
        }
        super::inspect_foreign(tcx, "foreign", "unknown_abi", |t| self.nominal(t));
        for owner in tcx.hir_body_owners() {
            let def = owner.to_def_id();
            if !matches!(
                tcx.def_kind(def),
                DefKind::Fn | DefKind::AssocFn | DefKind::Closure | DefKind::Const | DefKind::Static { .. }
            ) {
                continue;
            }
            if tcx.impl_of_assoc(def).is_some_and(|i| tcx.is_automatically_derived(i)) {
                continue;
            }
            let mut visitor =
                Calls { view: self, ck: tcx.typeck(owner), owner: location(tcx, tcx.def_span(def)), body: def };
            intravisit::Visitor::visit_body(&mut visitor, tcx.hir_body_owned_by(owner));
        }
        Some(())
    }
}

struct Calls<'a, 'tcx> {
    view: &'a View<'tcx>,
    ck: &'tcx TypeckResults<'tcx>,
    owner: String,
    body: DefId,
}

impl<'tcx> Calls<'_, 'tcx> {
    fn record(&self, e: &hir::Expr<'tcx>) {
        let v = self.view;
        let tcx = v.tcx;
        let ck = self.ck;
        let ty = ck.expr_ty(e);
        let terminal = match e.kind {
            ExprKind::Path(_) if matches!(ty.kind(), ty::FnDef(..)) => match *ty.kind() {
                ty::FnDef(id, _) => Some(id),
                _ => None,
            },
            _ => ck.type_dependent_def_id(e.hir_id),
        };
        if let Some(id) = terminal {
            let mut point = if id.is_local()
                && let Some(span) = tcx.def_ident_span(id)
                && !span.from_expansion()
            {
                location(tcx, span)
            } else {
                format!("{:?}", tcx.def_path_hash(id))
            };
            let args = ck.node_args(e.hir_id);
            let view = args.types().any(|t| v.contains(t));
            // The extra borrowed-owner equality must select the exact
            // implementation previously reached by Rust's blanket impl.
            let equality = view
                && v.after
                && tcx.trait_of_assoc(id).is_some_and(|tr| Some(tr) == tcx.lang_items().eq_trait())
                && tcx.item_name(id).as_str() == "eq"
                && args.types().next().is_some_and(|t| v.nominal(t));
            if equality {
                let env = ty::TypingEnv::post_analysis(tcx, self.body);
                if let Ok(Some(inst)) = ty::Instance::try_resolve(tcx, env, id, args)
                    && let ty::InstanceKind::Item(method) = inst.def
                    && method.is_local()
                    && let Some(span) = tcx.def_ident_span(method)
                {
                    point = location(tcx, span);
                } else {
                    println!("unsupported_generic\t{}", tcx.def_path_str(id));
                }
            }
            if view
                && !equality
                && (tcx.get_diagnostic_item(sym::From).is_none_or(|from| id.krate != from.krate)
                    || !matches!(
                        tcx.def_path_str(id).split_once("::").map(|(_, path)| path),
                        Some("convert::TryInto::try_into" | "fmt::rt::Argument::<'_>::new_display" | "prelude::v1::Ok")
                    ))
            {
                println!("unsupported_generic\t{}", tcx.def_path_str(id));
            }
            if let ExprKind::MethodCall(_, recv, [], _) = e.kind
                && let ExprKind::Field(obj, field) = recv.kind
                && field.name == tcx.item_name(v.field)
                && v.nominal(ck.expr_ty(obj).peel_refs())
                && ck.expr_ty(recv) == v.slice
                && matches!(*ty.kind(),ty::Ref(_,s,Not) if s==v.slice)
                && tcx.trait_of_assoc(id).is_some_and(|tr| tcx.is_diagnostic_item(sym::AsRef, tr))
            {
                println!("identity\t{}", location(tcx, e.span));
            }
            println!(
                "observe\t{}\t{}\t{}\t{}\t{}\t{}",
                self.owner,
                location(tcx, e.span),
                point,
                view,
                tcx.def_path_str(id),
                tcx.item_name(id)
            );
        }
        if let ExprKind::Field(receiver, field) = e.kind
            && v.nominal(ck.expr_ty(receiver).peel_refs())
            && field.name == tcx.item_name(v.field)
        {
            println!("field\t{}\t{}\t{}", self.owner, location(tcx, field.span), location(tcx, e.span));
        }
        if let ExprKind::Cast(input, _) = e.kind
            && (v.contains(ty) || v.contains(ck.expr_ty(input)))
        {
            let known = matches!(*ty.kind(),ty::RawPtr(t,Not) if v.nominal(t))
                && matches!(*ck.expr_ty(input).kind(),ty::RawPtr(t,Not) if t==v.slice);
            println!("cast\t{}\t{known}", location(tcx, e.span));
        }
        if let ExprKind::Struct(..) = e.kind
            && v.nominal(ty)
        {
            println!("make\t{}", location(tcx, e.span));
        }
    }
}

impl<'tcx> intravisit::Visitor<'tcx> for Calls<'_, 'tcx> {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        self.record(e);
        intravisit::walk_expr(self, e);
    }
}

impl Callbacks for Inspect {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        for item in tcx.hir_free_items() {
            let id = item.owner_id.to_def_id();
            if tcx.def_kind(id) == DefKind::Struct
                && tcx.item_name(id).as_str() == self.0
                && let Some(view) = shape(tcx, id)
                && view.inventory().is_some()
            {
                println!("complete");
            }
        }
        Compilation::Stop
    }
}
