//! Closed, shared references to a private transparent slice wrapper.
//! Check the type chosen by rustc at each site and compare resolved calls
//! across the representation change, including calls in macro expansions.
use super::{
    Callbacks, Compilation, Compiler, DefKind, ExprKind, Res, Span, TyCtxt, TypeckResults, hir, intravisit, location,
    ty,
};
use hir::{Mutability::Not, def_id::DefId};
use rustc_span::hygiene::{ExpnKind, MacroKind};
use rustc_span::sym;

pub struct Inspect(pub String);

/// The source is an unsized tuple struct. Its replacement is a sized
/// transparent struct whose only field is the same shared slice.
struct View<'tcx> {
    tcx: TyCtxt<'tcx>,
    id: DefId,
    after: bool,
    slice: ty::Ty<'tcx>,
}

fn shape<'tcx>(tcx: TyCtxt<'tcx>, id: DefId) -> Option<View<'tcx>> {
    let adt = tcx.adt_def(id);
    let local = id.expect_local();
    if !adt.repr().transparent()
        || tcx.def_kind(tcx.parent(id)) != DefKind::Mod
        || tcx.effective_visibilities(()).is_reachable(local)
        || tcx.effective_visibilities(()).is_exported(local)
        || tcx.def_span(id).from_expansion()
    {
        return None;
    }
    let [f] = adt.non_enum_variant().fields.raw.as_slice() else { return None };
    let field = tcx.type_of(f.did).instantiate_identity().skip_norm_wip();
    let (after, slice) = match *field.kind() {
        ty::Ref(_, s, Not) => (true, s),
        ty::Slice(_) => (false, field),
        _ => return None,
    };
    if tcx.generics_of(id).count() != usize::from(after) || !matches!(slice.kind(), ty::Slice(t) if t.is_integral()) {
        return None;
    }
    Some(View { tcx, id, after, slice })
}

pub fn candidate(tcx: TyCtxt<'_>, id: DefId) {
    if let Some(View { after: false, .. }) = shape(tcx, id) {
        println!("borrowed_candidate\t{}", tcx.def_path(id).to_string_no_crate_verbose());
    }
}

impl<'tcx> View<'tcx> {
    fn nominal(&self, ty: ty::Ty<'tcx>) -> bool {
        matches!(ty.kind(), ty::Adt(d, _) if d.did() == self.id)
    }

    fn carried(&self, ty: ty::Ty<'tcx>) -> bool {
        if self.after { self.nominal(ty) } else { matches!(*ty.kind(),ty::Ref(_, inner, Not) if self.nominal(inner)) }
    }

    fn evidence(&self) -> Option<()> {
        let tcx = self.tcx;
        let ty = tcx.type_of(self.id).instantiate_identity().skip_norm_wip();
        let reference = |t| ty::Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, t);
        let view = if self.after { ty } else { reference(ty) };
        let env = ty::TypingEnv::fully_monomorphized();
        let layout = tcx.layout_of(env.as_query_input(view)).ok()?;
        let slice = tcx.layout_of(env.as_query_input(reference(self.slice))).ok()?;
        if layout.size != slice.size || layout.align != slice.align || layout.backend_repr != slice.backend_repr {
            return None;
        }
        let name = tcx.def_ident_span(self.id)?;
        println!(
            "shape\t{}\t{}\t{}\t{}\t{}\t{:?}",
            self.after,
            location(tcx, name),
            self.slice,
            layout.size.bytes(),
            layout.align.abi.bytes(),
            tcx.def_path_hash(self.id)
        );
        for i in tcx.hir_free_items() {
            let id = i.owner_id.to_def_id();
            let DefKind::Impl { of_trait } = tcx.def_kind(id) else { continue };
            let target = tcx.type_of(id).instantiate_identity().skip_norm_wip();
            if self.nominal(target) && !of_trait {
                self.site("impl", tcx.hir_item(i).span);
            } else if target.walk().filter_map(|a| a.as_type()).any(|t| self.nominal(t)) {
                let generated = self.after && self.nominal(target) && of_trait && tcx.is_automatically_derived(id) && {
                    let tr = tcx.impl_trait_ref(id).skip_binder().def_id;
                    Some(tr) == tcx.lang_items().copy_trait()
                        || Some(tr) == tcx.lang_items().clone_trait()
                        || Some(tr) == tcx.lang_items().trivial_clone_trait()
                };
                if !generated {
                    self.refuse("trait or indirect implementation", tcx.def_span(id));
                }
            }
        }
        super::inspect_foreign(tcx, "foreign", "unknown_abi", |t| self.nominal(t));
        if !self.after {
            tcx.hir_walk_toplevel_module(&mut Types(self));
        }
        for owner in tcx.hir_body_owners() {
            let body = tcx.hir_body_owned_by(owner);
            let key = match derived(tcx, owner.to_def_id()) {
                Some((d, tr)) if self.after && d == self.id && Some(tr) == tcx.lang_items().clone_trait() => {
                    // The only added method is the builtin Copy clone.
                    // It dereferences its receiver, returning the two words.
                    println!("clone");
                    continue;
                }
                Some((d, tr)) => format!(
                    "derive {:?} {:?} {}",
                    tcx.def_path_hash(d),
                    tcx.def_path_hash(tr),
                    tcx.item_name(owner.to_def_id())
                ),
                None => format!("{:?}", tcx.def_path_hash(owner.to_def_id())),
            };
            let mut calls = Calls { view: self, ck: tcx.typeck(owner), key };
            intravisit::Visitor::visit_body(&mut calls, body);
        }
        Some(())
    }

    fn site(&self, op: &str, span: Span) {
        println!("site\t{op}\t{}\t{}", location(self.tcx, span), location(self.tcx, span.shrink_to_hi()));
    }

    fn refuse(&self, reason: &str, span: Span) {
        println!("unsupported\t{reason}\t{}", location(self.tcx, span));
    }
}

impl Callbacks for Inspect {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        for i in tcx.hir_free_items() {
            let id = i.owner_id.to_def_id();
            if tcx.def_kind(id) == DefKind::Struct
                && tcx.def_path(id).to_string_no_crate_verbose() == self.0
                && let Some(view) = shape(tcx, id)
                && view.evidence().is_some()
            {
                println!("complete");
            }
        }
        Compilation::Stop
    }
}

struct Types<'a, 'tcx>(&'a View<'tcx>);
impl<'tcx> intravisit::Visitor<'tcx> for Types<'_, 'tcx> {
    type NestedFilter = rustc_middle::hir::nested_filter::All;
    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.0.tcx
    }
    fn visit_ty(&mut self, t: &'tcx hir::Ty<'tcx, hir::AmbigArg>) {
        let v = self.0;
        let tcx = v.tcx;
        if let hir::TyKind::Path(hir::QPath::Resolved(None, p)) = t.kind {
            let same = match p.res {
                Res::Def(DefKind::Struct, id) => id == v.id,
                Res::SelfTyAlias { alias_to, .. } if matches!(tcx.def_kind(alias_to), DefKind::Impl { .. }) => {
                    v.nominal(tcx.type_of(alias_to).instantiate_identity().skip_norm_wip())
                }
                _ => false,
            };
            if same {
                match tcx.parent_hir_node(t.hir_id) {
                    hir::Node::Ty(r) if matches!(r.kind,hir::TyKind::Ref(_, x) if x.mutbl==Not) => {
                        v.site("reference", r.span)
                    }
                    hir::Node::Item(it) if matches!(it.kind, hir::ItemKind::Impl(_)) => (),
                    hir::Node::Expr(e) if matches!(e.kind, ExprKind::Path(hir::QPath::TypeRelative(..))) => (),
                    _ => v.refuse("wrapper outside a shared reference", t.span),
                }
            }
        }
        intravisit::walk_ty(self, t)
    }
}

// Adding derives can renumber later generated impls in the same module.
// For a compiler-generated method on a concrete named type, identify its
// owner by the type, the single-argument trait and the method instead.
fn derived(tcx: TyCtxt<'_>, owner: DefId) -> Option<(DefId, DefId)> {
    if tcx.def_kind(owner) != DefKind::AssocFn {
        return None;
    }
    let (parent, DefKind::Impl { of_trait: true }) = tcx.assoc_parent(owner)? else { return None };
    let expn = tcx.def_span(parent).ctxt().outer_expn_data();
    if !tcx.is_automatically_derived(parent)
        || !matches!(expn.kind, ExpnKind::Macro(MacroKind::Derive, _))
        || expn.macro_def_id?.krate != tcx.get_diagnostic_item(sym::From)?.krate
    {
        return None;
    }
    let tr = tcx.impl_trait_ref(parent).skip_binder();
    let ty::Adt(def, _) = *tr.self_ty().kind() else { return None };
    (tr.args.len() == 1).then(|| (def.did(), tr.def_id))
}

struct Calls<'a, 'tcx> {
    view: &'a View<'tcx>,
    ck: &'tcx TypeckResults<'tcx>,
    key: String,
}

impl<'tcx> Calls<'_, 'tcx> {
    // A closure can carry the view privately in its environment. The body
    // is visited separately. Passing that closure to Iterator::map does
    // not provide the view to map as an argument.
    fn contains(&self, t: ty::Ty<'tcx>) -> bool {
        match *t.kind() {
            ty::Closure(..) => false,
            ty::Ref(_, t, _) | ty::RawPtr(t, _) | ty::Slice(t) | ty::Array(t, _) => self.contains(t),
            ty::Tuple(ts) => ts.iter().any(|t| self.contains(t)),
            ty::Adt(d, args) => d.did() == self.view.id || args.types().any(|t| self.contains(t)),
            _ => t.walk().filter_map(|a| a.as_type()).any(|t| self.view.nominal(t)),
        }
    }

    fn result_operation(&self, d: DefId) -> bool {
        let tcx = self.view.tcx;
        if matches!(tcx.def_kind(d), DefKind::Ctor(..)) {
            return tcx.is_diagnostic_item(sym::Result, tcx.parent(tcx.parent(d)));
        }
        if let Some((parent, DefKind::Impl { of_trait: false })) = tcx.assoc_parent(d)
            && let ty::Adt(def, _) = tcx.type_of(parent).instantiate_identity().skip_norm_wip().kind()
            && tcx.is_diagnostic_item(sym::Result, def.did())
            && matches!(tcx.item_name(d).as_str(), "map_err" | "expect" | "unwrap")
        {
            return true;
        }
        tcx.trait_of_assoc(d).is_some_and(|tr| Some(tr) == tcx.lang_items().try_trait())
    }

    fn check(&self, e: &hir::Expr<'tcx>) {
        let v = self.view;
        let tcx = v.tcx;
        let ck = self.ck;
        let t = ck.expr_ty(e);
        let parent = tcx.parent_hir_node(e.hir_id);
        let target = match e.kind {
            ExprKind::Path(_) => match *t.kind() {
                ty::FnDef(id, _) => Some(id),
                _ => None,
            },
            _ => ck.type_dependent_def_id(e.hir_id),
        };
        if let Some(d) = target {
            let args = ck.node_args(e.hir_id);
            let touches = args.types().any(|t| self.contains(t));
            let make = matches!(tcx.def_kind(d), DefKind::Ctor(..)) && tcx.parent(d) == v.id;
            let transmute = tcx.get_diagnostic_item(sym::From).is_some_and(|a| a.krate == d.krate)
                && tcx.opt_item_name(d) == Some(sym::transmute)
                && tcx.def_path(d).to_string_no_crate_verbose() == "::intrinsics::transmute";
            if make || (transmute && touches) {
                if make == v.after
                    && let hir::Node::Expr(call) = parent
                    && let ExprKind::Call(f, [input]) = call.kind
                    && f.hir_id == e.hir_id
                    && v.carried(ck.expr_ty(call))
                    && matches!(*ck.expr_ty(input).kind(),ty::Ref(_,s,Not) if s==v.slice)
                    && ck.expr_adjustments(input).is_empty()
                {
                    v.site("constructor", call.span);
                    println!("call\t{}\tconstructor", self.key);
                    return;
                }
                v.refuse("unchecked representation conversion", e.span);
            } else if touches && !self.result_operation(d) {
                v.refuse(&format!("generic observation by {}", tcx.def_path_str(d)), e.span);
            }
            println!("call\t{}\t{:?}", self.key, tcx.def_path_hash(d));
        }
        if let ExprKind::Field(obj, _) = e.kind
            && v.carried(ck.expr_ty(obj))
        {
            // Originally the field has type [T]. Its only valid observations
            // here produce &[T]. Keep any subsequent indexing or method.
            let op = match parent {
                hir::Node::Expr(p) => match p.kind {
                    ExprKind::AddrOf(hir::BorrowKind::Ref, Not, _) if !v.after => {
                        v.site("reborrow", p.span);
                        true
                    }
                    ExprKind::MethodCall(_, receiver, ..) if receiver.hir_id == e.hir_id => true,
                    ExprKind::Index(receiver, ..) if receiver.hir_id == e.hir_id => true,
                    _ => false,
                },
                _ => false,
            };
            if !op && !v.after {
                v.refuse("unsized field escapes its borrow", e.span);
            }
            println!("call\t{}\tfield", self.key);
        }
        if let ExprKind::Cast(input, _) | ExprKind::AddrOf(.., input) | ExprKind::Unary(hir::UnOp::Deref, input) =
            e.kind
            && (self.contains(ck.expr_ty(input)) || self.contains(t))
        {
            v.refuse("wrapper address, cast or dereference", e.span);
        }
        if v.carried(t) && !v.carried(ck.expr_ty_adjusted(e)) {
            let projection =
                matches!(parent,hir::Node::Expr(p) if matches!(p.kind,ExprKind::Field(b,_) if b.hir_id==e.hir_id));
            if !projection {
                v.refuse("implicit wrapper coercion", e.span);
            }
        }
    }
}

impl<'tcx> intravisit::Visitor<'tcx> for Calls<'_, 'tcx> {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        self.check(e);
        intravisit::walk_expr(self, e);
    }
}
