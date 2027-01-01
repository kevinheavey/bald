//! A private transparent byte DST has three distinct carriers. Check the
//! resolved types of all three and every use across the module boundary.
//! Recognizing the spelling of a Box cast alone is insufficient.
use super::{
    Callbacks, Compilation, Compiler, DefKind, ExprKind, Res, Span, TyCtxt, TypeckResults, forward, hir, intravisit,
    location, ty,
};
use hir::{
    Mutability::{Mut, Not},
    def_id::DefId,
};
use rustc_span::sym;
use std::collections::{HashMap, HashSet};

pub struct Inspect(pub String);

pub(super) fn original(tcx: TyCtxt<'_>, id: DefId) -> bool {
    let adt = tcx.adt_def(id);
    adt.repr().transparent()
        && tcx.generics_of(id).count() == 0
        && tcx.def_kind(tcx.parent(id)) == DefKind::Mod
        && matches!(adt.non_enum_variant().fields.raw.as_slice(),[f]
            if !f.name.as_str().starts_with(|c:char| c.is_ascii_digit()) &&
            tcx.type_of(f.did).instantiate_identity().skip_norm_wip()==ty::Ty::new_slice(tcx,tcx.types.u8))
}

pub fn candidate(tcx: TyCtxt<'_>, id: DefId) {
    if original(tcx, id) {
        println!("owner_candidate\t{}", tcx.def_path(id).to_string_no_crate_verbose());
        if tcx.effective_visibilities(()).is_exported(id.expect_local()) {
            println!("public_owner\t{}", tcx.def_path(id).to_string_no_crate_verbose());
        }
    }
}

struct Family<'tcx> {
    tcx: TyCtxt<'tcx>,
    root: DefId,
    forms: [ty::Ty<'tcx>; 3],
    ids: HashSet<DefId>,
    methods: HashMap<DefId, &'static str>,
    after: bool,
}
fn carriers<'tcx>(tcx: TyCtxt<'tcx>, inner: ty::Ty<'tcx>) -> [ty::Ty<'tcx>; 3] {
    let life = tcx.lifetimes.re_erased;
    [ty::Ty::new_imm_ref(tcx, life, inner), ty::Ty::new_mut_ref(tcx, life, inner), ty::Ty::new_box(tcx, inner)]
}
const MODES: [&str; 3] = ["Shared", "Unique", "Owned"];

impl<'tcx> Family<'tcx> {
    fn find(tcx: TyCtxt<'tcx>, root: DefId, exported: bool) -> Option<Self> {
        let after = tcx.def_kind(root) == DefKind::Enum;
        let name = tcx.item_name(root);
        if !after && !original(tcx, root) {
            return None;
        }
        let mut ids = HashSet::from([root]);
        let bytes = carriers(tcx, ty::Ty::new_slice(tcx, tcx.types.u8));
        let mut forms = carriers(tcx, tcx.type_of(root).instantiate_identity().skip_norm_wip());
        if after {
            for (i, mode) in MODES.into_iter().enumerate() {
                let target = format!("__Bald{mode}{name}");
                let id = tcx.hir_free_items().map(|i| i.owner_id.to_def_id()).find(|&d| {
                    tcx.def_kind(d) == DefKind::Struct
                        && tcx.parent(d) == tcx.parent(root)
                        && tcx.item_name(d).as_str() == target
                })?;
                ids.insert(id);
                let adt = tcx.adt_def(id);
                let [f] = adt.non_enum_variant().fields.raw.as_slice() else { return None };
                if !adt.repr().transparent()
                    || tcx.generics_of(id).count() != usize::from(i != 2)
                    || tcx.erase_and_anonymize_regions(tcx.type_of(f.did).instantiate_identity().skip_norm_wip())
                        != bytes[i]
                {
                    return None;
                }
                forms[i] = tcx.erase_and_anonymize_regions(tcx.type_of(id).instantiate_identity().skip_norm_wip());
            }
        }
        for &id in &ids {
            let vis = tcx.effective_visibilities(());
            if (vis.is_reachable(id.expect_local()) || vis.is_exported(id.expect_local())) != exported
                || tcx.def_span(id).from_expansion()
            {
                println!("unsupported\texternally visible or expanded owner\t{}", location(tcx, tcx.def_span(id)));
                return None;
            }
        }
        let env = ty::TypingEnv::fully_monomorphized();
        for (i, form) in forms.iter().enumerate() {
            let layout = tcx.layout_of(env.as_query_input(*form)).ok()?;
            let base = tcx.layout_of(env.as_query_input(bytes[i])).ok()?;
            if layout.size != base.size || layout.align != base.align || layout.backend_repr != base.backend_repr {
                return None;
            }
            println!("layout\t{}\t{}\t{}", MODES[i], layout.size.bytes(), layout.align.abi.bytes());
        }
        println!("type\t{}\t{}\t{:?}", after, location(tcx, tcx.def_ident_span(root)?), tcx.def_path_hash(root));
        Some(Self { tcx, root, ids, forms, methods: HashMap::new(), after })
    }
    fn nominal(&self, t: ty::Ty<'tcx>) -> bool {
        matches!(*t.kind(),ty::Adt(d,_) if self.ids.contains(&d.did()))
    }
    fn contains(&self, t: ty::Ty<'tcx>) -> bool {
        t.walk().filter_map(|a| a.as_type()).any(|t| self.nominal(t))
    }
    fn role(&self, id: DefId) -> Option<&'static str> {
        let tcx = self.tcx;
        let sig = tcx.erase_and_anonymize_regions(
            tcx.instantiate_bound_regions_with_erased(tcx.fn_sig(id).instantiate_identity().skip_norm_wip()),
        );
        let [input] = *sig.inputs() else { return None };
        let out = sig.output();
        let [shared, unique, owned] = self.forms;
        let [slice, mutable, boxed] = carriers(tcx, ty::Ty::new_slice(tcx, tcx.types.u8));
        Some(if input == slice && out == shared {
            "shared"
        } else if input == mutable && out == unique {
            "unique"
        } else if input == boxed && out == owned {
            "own"
        } else if input == owned && out == boxed {
            "release"
        } else if input == shared && out == slice {
            "access"
        } else if matches!(*input.kind(),ty::Ref(_,t,Not) if matches!(t.kind(),ty::Param(_))) && out == shared {
            "borrow"
        } else if matches!(*input.kind(),ty::Ref(_,t,Mut) if matches!(t.kind(),ty::Param(_))) && out == unique {
            "borrow_mut"
        } else {
            return None;
        })
    }
    fn inspect(&mut self) -> Option<()> {
        let tcx = self.tcx;
        let mut skipped = HashSet::new();
        let mut ignored = HashSet::new();
        for i in tcx.hir_free_items() {
            let id = i.owner_id.to_def_id();
            let DefKind::Impl { of_trait } = tcx.def_kind(id) else { continue };
            let target = tcx.type_of(id).instantiate_identity().skip_norm_wip();
            if of_trait {
                let tr = tcx.impl_trait_ref(id).skip_binder();
                if !tr.args.types().any(|t| self.contains(t)) {
                    continue;
                }
                if self.after
                    && tcx.erase_and_anonymize_regions(target) == self.forms[0]
                    && tcx.is_automatically_derived(id)
                    && [
                        tcx.lang_items().copy_trait(),
                        tcx.lang_items().clone_trait(),
                        tcx.lang_items().trivial_clone_trait(),
                    ]
                    .contains(&Some(tr.def_id))
                {
                    ignored.insert(id);
                    skipped.extend(tcx.associated_items(id).in_definition_order().map(|m| m.def_id));
                    continue;
                }
                println!("unsupported\ttrait implementation\t{}", location(tcx, tcx.def_span(id)));
                return None;
            }
            if !self.contains(target) {
                continue;
            }
            if !self.nominal(target) || tcx.def_span(id).from_expansion() {
                return None;
            }
            ignored.insert(id);
            if matches!(*target.kind(),ty::Adt(def,_) if def.did()==self.root) {
                println!("impl\t{}", location(tcx, tcx.hir_item(i).span));
            }
            for item in tcx.associated_items(id).in_definition_order() {
                let m = item.def_id;
                if tcx.def_kind(m) != DefKind::AssocFn || tcx.def_span(m).from_expansion() {
                    return None;
                }
                let role = self.role(m)?;
                self.methods.insert(m, role);
                println!("method\t{role}\t{}\t{}", tcx.item_name(m), location(tcx, tcx.def_ident_span(m)?));
            }
        }
        super::inspect_foreign(tcx, "foreign", "unknown_abi", |t| self.nominal(t));
        tcx.hir_walk_toplevel_module(&mut Types { family: self, ignored });
        for owner in tcx.hir_body_owners() {
            let id = owner.to_def_id();
            if skipped.contains(&id) {
                continue;
            }
            let role = self.methods.get(&id).copied();
            let mut visitor = Calls { family: self, ck: tcx.typeck(owner), role, owner: id };
            intravisit::Visitor::visit_body(&mut visitor, tcx.hir_body_owned_by(owner));
        }
        Some(())
    }
}

impl Callbacks for Inspect {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        for i in tcx.hir_free_items() {
            let id = i.owner_id.to_def_id();
            if matches!(tcx.def_kind(id), DefKind::Struct | DefKind::Enum)
                && tcx.def_path(id).to_string_no_crate_verbose() == self.0
                && let Some(mut family) = Family::find(tcx, id, false)
                && family.inspect().is_some()
            {
                println!("complete");
            }
        }
        Compilation::Stop
    }
}

struct Types<'a, 'tcx> {
    family: &'a Family<'tcx>,
    ignored: HashSet<DefId>,
}
impl<'tcx> intravisit::Visitor<'tcx> for Types<'_, 'tcx> {
    type NestedFilter = rustc_middle::hir::nested_filter::All;
    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.family.tcx
    }
    fn visit_item(&mut self, i: &'tcx hir::Item<'tcx>) {
        if !self.ignored.contains(&i.owner_id.to_def_id()) {
            intravisit::walk_item(self, i)
        }
    }
    fn visit_ty(&mut self, t: &'tcx hir::Ty<'tcx, hir::AmbigArg>) {
        let v = self.family;
        if let hir::TyKind::Path(hir::QPath::Resolved(None, p)) = t.kind
            && let Res::Def(_, id) = p.res
            && v.ids.contains(&id)
            && !matches!(v.tcx.parent_hir_node(t.hir_id),hir::Node::Expr(e)
                if matches!(e.kind,ExprKind::Path(hir::QPath::TypeRelative(..))))
        {
            println!("unsupported\texplicit carrier type\t{}", location(v.tcx, t.span));
        }
        intravisit::walk_ty(self, t)
    }
}

struct Calls<'a, 'tcx> {
    family: &'a Family<'tcx>,
    ck: &'tcx TypeckResults<'tcx>,
    role: Option<&'static str>,
    owner: DefId,
}

impl<'tcx> Calls<'_, 'tcx> {
    fn refuse(&self, reason: &str, span: Span) {
        println!("unsupported\t{reason}\t{}", location(self.family.tcx, span));
    }

    fn target(&self, e: &hir::Expr<'tcx>) -> Option<DefId> {
        if let ExprKind::Path(_) = e.kind {
            if let ty::FnDef(id, _) = *self.ck.expr_ty(e).kind() {
                return Some(id);
            }
            None
        } else {
            self.ck.type_dependent_def_id(e.hir_id)
        }
    }

    fn method_call(&self, role: &str, d: DefId, e: &hir::Expr<'tcx>) {
        let v = self.family;
        let tcx = v.tcx;
        let name = tcx.item_name(d);
        let kind = if let Some(inner) = v.methods.get(&d) {
            *inner
        } else if let Some((imp, DefKind::Impl { of_trait: false })) = tcx.assoc_parent(d)
            && tcx.type_of(imp).instantiate_identity().skip_norm_wip().is_box()
            && matches!(name.as_str(), "into_raw" | "from_raw")
        {
            "box"
        } else if let Some(tr) = tcx.trait_of_assoc(d)
            && tcx.is_diagnostic_item(sym::AsRef, tr)
        {
            "as_ref"
        } else if let Some(tr) = tcx.trait_of_assoc(d)
            && forward::standard(tcx, tr) == Some("AsMut")
        {
            "as_mut"
        } else {
            return self.refuse("unrecognized conversion", e.span);
        };
        println!("inside\t{role}\t{kind}\t{name}");
    }

    fn check(&self, e: &hir::Expr<'tcx>) {
        let v = self.family;
        let tcx = v.tcx;
        let ck = self.ck;
        let target = self.target(e);
        if let Some(role) = self.role {
            if let Some(d) = target {
                self.method_call(role, d, e)
            }
            return;
        }
        let parent = tcx.parent_hir_node(e.hir_id);
        let key = tcx.def_path_hash(self.owner);
        if let Some(d) = target {
            if let Some(role) = v.methods.get(&d) {
                let direct = match e.kind {
                    ExprKind::Path(_) => {
                        *role != "access"
                            && matches!(parent,hir::Node::Expr(p)
                        if matches!(p.kind,ExprKind::Call(f,[_]) if f.hir_id==e.hir_id))
                    }
                    ExprKind::MethodCall(..) => *role == "access",
                    _ => false,
                };
                if !direct {
                    self.refuse("indirect owner method", e.span)
                }
                println!("call\t{key:?}\t{role}");
            } else {
                if ck.node_args(e.hir_id).types().any(|t| v.contains(t)) {
                    self.refuse("generic observation of a carrier", e.span)
                }
                println!("call\t{key:?}\t{:?}", tcx.def_path_hash(d));
            }
        }
        let t = ck.expr_ty(e);
        if !v.contains(t) {
            return;
        }
        let Some(mode) = v.forms.iter().position(|&form| tcx.erase_and_anonymize_regions(t) == form) else {
            self.refuse("nonlocal or composite carrier", e.span);
            return;
        };
        if !matches!(e.kind, ExprKind::Path(_) | ExprKind::Call(..)) {
            return self.refuse("unsupported carrier expression", e.span);
        }
        // A carrier can only be bound to an untyped local, consumed by
        // its conversion, or have its slice field observed directly.
        let usage = match parent {
            hir::Node::LetStmt(s)
                if s.ty.is_none()
                    && matches!(s.pat.kind, hir::PatKind::Binding(hir::BindingMode::NONE, _, _, None)) =>
            {
                "bind"
            }
            hir::Node::Expr(p) => match p.kind {
                ExprKind::MethodCall(_, recv, [], _)
                    if mode == 0
                        && recv.hir_id == e.hir_id
                        && self.target(p).and_then(|d| v.methods.get(&d)) == Some(&"access") =>
                {
                    "access"
                }
                ExprKind::Call(f, [input])
                    if mode == 2
                        && input.hir_id == e.hir_id
                        && self.target(f).and_then(|d| v.methods.get(&d)) == Some(&"release") =>
                {
                    "release"
                }
                ExprKind::Field(obj, _) if mode != 2 && obj.hir_id == e.hir_id => {
                    let hir::Node::Expr(top) = tcx.parent_hir_node(p.hir_id) else {
                        return self.refuse("field escape", p.span);
                    };
                    match top.kind {
                        ExprKind::MethodCall(_, recv, [], _)
                            if recv.hir_id == p.hir_id
                                && self.target(top).is_some_and(|d| {
                                    !d.is_local()
                                        && matches!(
                                            tcx.item_name(d).as_str(),
                                            "len" | "is_empty" | "as_ptr" | "as_mut_ptr"
                                        )
                                }) =>
                        {
                            "field"
                        }
                        ExprKind::Index(recv, i, _)
                            if recv.hir_id == p.hir_id
                                && ck.expr_ty(i) == tcx.types.usize
                                && ck.expr_ty(top) == tcx.types.u8
                                && self.target(top).is_none() =>
                        {
                            "index"
                        }
                        _ => return self.refuse("unrecognized slice field use", p.span),
                    }
                }
                _ => return self.refuse("unrecognized carrier use", p.span),
            },
            _ => return self.refuse("carrier escapes local binding", e.span),
        };
        println!("use\t{key:?}\t{}\t{usage}", MODES[mode]);
    }
}
impl<'tcx> intravisit::Visitor<'tcx> for Calls<'_, 'tcx> {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        self.check(e);
        intravisit::walk_expr(self, e);
    }
}

// The public pass checks other impls, explicit uses and consumers
// separately. Share the exact carrier, constructor and allocation checks.
pub(super) fn exported(tcx: TyCtxt<'_>, root: DefId) -> Option<()> {
    let mut family = Family::find(tcx, root, true)?;
    for i in tcx.hir_free_items() {
        let id = i.owner_id.to_def_id();
        if tcx.def_kind(id) != (DefKind::Impl { of_trait: false }) {
            continue;
        }
        let t = tcx.type_of(id).instantiate_identity().skip_norm_wip();
        if !family.nominal(t) {
            continue;
        }
        let is_root = matches!(t.kind(),ty::Adt(d,_) if d.did()==root);
        if is_root {
            println!("impl\t{}", location(tcx, tcx.hir_item(i).span));
        }
        for item in tcx.associated_items(id).in_definition_order() {
            let m = item.def_id;
            if tcx.def_kind(m) != DefKind::AssocFn || tcx.def_span(m).from_expansion() {
                return None;
            }
            let role = family.role(m);
            // The original accessor stays in the defining module. Other
            // modules may expose forwarding trait methods on the carrier
            // with the very same input and output types.
            if !is_root && (role != Some("access") || tcx.parent(id) != tcx.parent(root)) {
                continue;
            }
            let role = role?;
            family.methods.insert(m, role);
            println!("method\t{role}\t{}\t{}", tcx.item_name(m), location(tcx, tcx.def_ident_span(m)?));
        }
    }
    for (&id, &role) in &family.methods {
        let owner = id.expect_local();
        let mut visitor = Calls { family: &family, ck: tcx.typeck(owner), role: Some(role), owner: id };
        intravisit::Visitor::visit_body(&mut visitor, tcx.hir_body_owned_by(owner));
    }
    super::inspect_foreign(tcx, "foreign", "unknown_abi", |t| family.nominal(t));
    Some(())
}
