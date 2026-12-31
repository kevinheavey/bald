//! Treat a shared unsized receiver as the complete borrow. The compiler,
//! rather than the spelling of the type, picks candidate traits.
use super::{
    Callbacks, Compilation, Compiler, DefKind, ExprKind, Res, TyCtxt, TypeckResults, Visitor, hir, intravisit,
    location, projection, ty,
};
use hir::def_id::DefId;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

pub struct Inspect(pub String, pub bool);

fn path(tcx: TyCtxt<'_>, id: DefId) -> String {
    tcx.def_path(id).to_string_no_crate_verbose()
}

pub(super) fn candidate(tcx: TyCtxt<'_>, id: DefId) {
    let tr = tcx.impl_trait_ref(id).skip_binder();
    if tr.def_id.is_local()
        && let ty::Adt(d, _) = tr.self_ty().kind()
        && tcx.get_diagnostic_name(d.did()).is_some_and(|s| matches!(s.as_str(), "OsStr" | "Path" | "cstr_type"))
    {
        println!("whole_receiver\t{}", path(tcx, tr.def_id));
    }
}

#[derive(Default)]
struct Index {
    after: bool,
    views: HashMap<DefId, BTreeSet<u32>>,
    helper: Option<DefId>,
    generated_method: Option<DefId>,
    traits: HashSet<DefId>,
    methods: HashSet<DefId>,
    inputs: HashMap<DefId, BTreeSet<u32>>,
    owners: HashSet<DefId>,
    slots: HashMap<DefId, BTreeSet<usize>>,
    captures: HashMap<DefId, BTreeSet<usize>>,
}

fn header(tcx: TyCtxt<'_>, id: DefId, kind: &str, payload: &str) {
    let span = tcx.def_span(id);
    println!(
        "site\t{kind}\t{}\t{}\t{}\t{payload}",
        path(tcx, id),
        location(tcx, span),
        location(tcx, span.shrink_to_hi())
    );
}

fn reject(tcx: TyCtxt<'_>, id: DefId, why: &str) {
    println!("unsupported\t{why}\t{}", path(tcx, id));
}

impl Index {
    fn collect(tcx: TyCtxt<'_>, target: &str, after: bool) -> Self {
        let mut this = Self { after, ..Self::default() };
        let chosen = target.lines().collect::<BTreeSet<_>>();
        for local in tcx.iter_local_def_id() {
            let id = local.to_def_id();
            if tcx.def_kind(id) == DefKind::Trait && chosen.contains(path(tcx, id).as_str()) {
                this.traits.insert(id);
                header(tcx, id, "trait", "-");
            }
        }
        if this.traits.len() != chosen.len() || chosen.is_empty() {
            println!("unsupported\tmissing trait\t-");
            return this;
        }
        for local in tcx.iter_local_def_id() {
            let id = local.to_def_id();
            if let DefKind::Impl { of_trait: true } = tcx.def_kind(id) {
                let tr = tcx.impl_trait_ref(id).skip_binder();
                if !this.traits.contains(&tr.def_id) {
                    continue;
                }
                let value = match (this.after, *tr.self_ty().kind()) {
                    (true, ty::Ref(_, value, hir::Mutability::Not)) => value,
                    (false, ty::Ref(..)) | (true, _) => {
                        reject(tcx, id, "invalid reference implementor");
                        continue;
                    }
                    _ => tr.self_ty(),
                };
                let subject = tcx.erase_and_anonymize_regions(value);
                // A test crate has a different crate disambiguator. A local
                // nominal type is stable by its definition path instead.
                let identity = if let ty::Adt(d, args) = subject.kind()
                    && d.did().is_local()
                    && args.is_empty()
                {
                    format!("local{}", path(tcx, d.did()))
                } else {
                    format!("{:?}", projection::fingerprint(tcx, &subject))
                };
                this.owners.insert(id);
                header(tcx, id, "impl", &format!("{}:{identity}", path(tcx, tr.def_id)));
            } else if !this.traits.contains(&id) {
                continue;
            }
            for item in tcx.associated_items(id).in_definition_order() {
                let method = item.def_id;
                if tcx.def_kind(method) != DefKind::AssocFn || !item.is_method() {
                    reject(tcx, method, "non-method in receiver trait");
                    continue;
                }
                this.methods.insert(method);
                header(tcx, method, "method", &path(tcx, id));
            }
        }
        for local in tcx.iter_local_def_id() {
            let id = local.to_def_id();
            if matches!(tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn) {
                this.function(tcx, id);
            } else if !this.traits.contains(&id)
                && matches!(
                    tcx.def_kind(id),
                    DefKind::Struct
                        | DefKind::Enum
                        | DefKind::Union
                        | DefKind::TyAlias
                        | DefKind::Trait
                        | DefKind::TraitAlias
                        | DefKind::Impl { .. }
                )
                && tcx
                    .param_env(id)
                    .caller_bounds()
                    .filter_map(|p| p.as_trait_clause())
                    .any(|tr| this.traits.contains(&tr.skip_binder().trait_ref.def_id))
            {
                reject(tcx, id, "receiver bound on a type or implementation");
            }
        }
        callbacks::collect(tcx, &mut this);
        this
    }

    fn function(&mut self, tcx: TyCtxt<'_>, id: DefId) {
        let mut params = BTreeMap::new();
        for pred in tcx.param_env(id).caller_bounds() {
            let Some(c) = pred.as_trait_clause() else { continue };
            let tr = c.skip_binder().trait_ref;
            if !self.traits.contains(&tr.def_id) {
                continue;
            }
            let ty::Param(p) = tr.self_ty().kind() else {
                reject(tcx, id, "non-generic trait use");
                continue;
            };
            if self.methods.contains(&id) && p.index == 0 && self.traits.contains(&tcx.parent(id)) {
                continue;
            }
            if !tcx.generics_of(id).own_params.iter().any(|arg| arg.index == p.index)
                || params.insert(p.index, (p.name, path(tcx, tr.def_id))).is_some()
            {
                reject(tcx, id, "repeated or inherited trait use");
            }
        }
        if params.is_empty() {
            return;
        }
        if self.methods.contains(&id) {
            reject(tcx, id, "additional receiver constraint");
            return;
        }
        let sig = tcx.fn_sig(id).instantiate_identity().skip_norm_wip().skip_binder();
        let mut slots = vec![];
        for (&index, (name, selected)) in &params {
            let mut positions = vec![];
            for (slot, ty) in sig.inputs().iter().enumerate() {
                let t = match (*ty.kind(), self.after) {
                    (ty::Ref(_, inner, hir::Mutability::Not), false) => inner,
                    (_, true) => *ty,
                    _ => continue,
                };
                if matches!(t.kind(),ty::Param(t) if t.index==index) {
                    positions.push(slot);
                }
            }
            if let [slot] = positions.as_slice() {
                self.slots.entry(id).or_default().insert(*slot);
                slots.push(format!("{name}@{slot}@{selected}"));
            } else {
                reject(tcx, id, "expected a single borrowed argument");
            }
        }
        header(tcx, id, "bound", &slots.join(","));
        self.inputs.insert(id, params.keys().copied().collect());
    }
}

#[path = "receiver_callbacks.rs"]
mod callbacks;
#[path = "receiver_views.rs"]
mod views;
use ty::{TypeFoldable, TypeFolder, TypeSuperFoldable};
pub(crate) use views::{CStrings, candidate as c_string_candidate};

struct Shape<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    index: &'a Index,
    root: DefId,
    shift: bool,
}
impl<'a, 'tcx> Shape<'a, 'tcx> {
    fn new(tcx: TyCtxt<'tcx>, index: &'a Index, root: DefId) -> Self {
        let shift = index.after && index.methods.contains(&root) && index.owners.contains(&tcx.parent(root));
        Self { tcx, index, root, shift }
    }
    fn adjust(&self, id: DefId, i: u32) -> bool {
        self.index.inputs.get(&id).is_some_and(|set| set.contains(&i))
            || i == 0 && self.index.methods.contains(&id) && self.index.traits.contains(&self.tcx.parent(id))
    }
    fn borrow(&self, ty: ty::Ty<'tcx>) -> ty::Ty<'tcx> {
        ty::Ty::new_imm_ref(self.tcx, self.tcx.lifetimes.re_erased, ty)
    }
    fn arguments(&mut self, def: DefId, args: ty::GenericArgsRef<'tcx>) -> ty::GenericArgsRef<'tcx> {
        let tcx = self.tcx;
        tcx.mk_args_from_iter(args.iter().enumerate().map(|(i, arg)| {
            let value = arg.fold_with(self);
            if !self.index.after
                && self.adjust(def, i as u32)
                && let Some(t) = value.as_type()
            {
                self.borrow(t).into()
            } else {
                value
            }
        }))
    }
}
impl<'tcx> TypeFolder<TyCtxt<'tcx>> for Shape<'_, 'tcx> {
    fn cx(&self) -> TyCtxt<'tcx> {
        self.tcx
    }
    fn fold_ty(&mut self, t: ty::Ty<'tcx>) -> ty::Ty<'tcx> {
        let tcx = self.tcx;
        match *t.kind() {
            ty::Param(param) if self.index.after && self.adjust(self.root, param.index) => self.borrow(t),
            ty::Param(param) if self.shift && param.index > 0 => ty::Ty::new_param(tcx, param.index - 1, param.name),
            ty::Closure(id, args) if id.is_local() => {
                let parent = tcx.typeck_root_def_id_local(id.expect_local()).to_def_id();
                let folded = self.arguments(parent, args);
                if self.index.after
                    && let Some(slots) = self.index.captures.get(&id)
                {
                    let fields = folded
                        .as_closure()
                        .upvar_tys()
                        .iter()
                        .enumerate()
                        .map(|(i, t)| {
                            if slots.contains(&i)
                                && let ty::Ref(_, inner, hir::Mutability::Not) = *t.kind()
                                && matches!(inner.kind(), ty::Ref(_, _, hir::Mutability::Not))
                            {
                                inner
                            } else {
                                t
                            }
                        })
                        .collect::<Vec<_>>();
                    let tuple = ty::Ty::new_tup(tcx, &fields);
                    let adjusted = tcx.mk_args_from_iter(folded.iter().take(folded.len() - 1).chain([tuple.into()]));
                    ty::Ty::new_closure(tcx, id, adjusted)
                } else {
                    ty::Ty::new_closure(tcx, id, folded)
                }
            }
            ty::FnDef(id, args) => ty::Ty::new_fn_def(tcx, id, args.map_bound(|a| self.arguments(id, a))),
            _ => t.super_fold_with(self),
        }
    }
}

struct Body<'a, 'tcx> {
    shape: Shape<'a, 'tcx>,
    ck: &'tcx TypeckResults<'tcx>,
    key: String,
    next: usize,
}

impl<'tcx> Body<'_, 'tcx> {
    fn borrowed_argument(&self, e: &hir::Expr<'tcx>) -> bool {
        let tcx = self.shape.tcx;
        let hir::Node::Expr(parent) = tcx.parent_hir_node(e.hir_id) else { return false };
        let (target, index) = match parent.kind {
            ExprKind::MethodCall(_, receiver, args, _) => {
                let slot = if receiver.hir_id == e.hir_id {
                    Some(0)
                } else {
                    args.iter().position(|arg| arg.hir_id == e.hir_id).map(|i| i + 1)
                };
                (self.ck.type_dependent_def_id(parent.hir_id), slot)
            }
            ExprKind::Call(f, args) => {
                let ExprKind::Path(ref q) = f.kind else { return false };
                let Res::Def(DefKind::Fn | DefKind::AssocFn, id) = self.ck.qpath_res(q, f.hir_id) else { return false };
                (Some(id), args.iter().position(|arg| arg.hir_id == e.hir_id))
            }
            _ => return false,
        };
        let (Some(id), Some(slot)) = (target, index) else { return false };
        self.shape.index.slots.get(&id).is_some_and(|set| set.contains(&slot))
            || slot == 0 && self.shape.index.methods.contains(&id)
    }
}
impl<'tcx> Visitor<'tcx> for Body<'_, 'tcx> {
    fn visit_pat(&mut self, p: &'tcx hir::Pat<'tcx>) {
        let tcx = self.shape.tcx;
        let ty = self.ck.pat_ty(p).fold_with(&mut self.shape);
        let hash = projection::fingerprint(tcx, &tcx.erase_and_anonymize_regions(ty));
        let kind = std::mem::discriminant(&p.kind);
        println!("pat\t{}\t{}\t{kind:?}\t{hash:?}", self.key, self.next);
        self.next += 1;
        intravisit::walk_pat(self, p)
    }
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        let tcx = self.shape.tcx;
        let resolved = self.ck.type_dependent_def_id(e.hir_id).or_else(|| {
            if let ExprKind::Path(ref q) = e.kind
                && let Res::Def(_, id) = self.ck.qpath_res(q, e.hir_id)
            {
                Some(id)
            } else {
                None
            }
        });
        let target = if let Some(def) = resolved {
            let args = self.ck.node_args(e.hir_id);
            if let Some(original) = views::original(self, e, def, args) {
                Some(original)
            } else {
                if Some(def) == self.shape.index.generated_method {
                    reject(tcx, self.shape.root, "indirect C string operation");
                }
                Some((def, self.shape.arguments(def, args)))
            }
        } else {
            None
        };
        let ty = self.ck.expr_ty(e).fold_with(&mut self.shape);
        let output = self.ck.expr_ty_adjusted(e).fold_with(&mut self.shape);
        let fingerprint = |ty| projection::fingerprint(tcx, &tcx.erase_and_anonymize_regions(ty));
        let tid = projection::fingerprint(tcx, &tcx.erase_and_anonymize_regions(target));
        let kind = std::mem::discriminant(&e.kind);
        let op = match &e.kind {
            ExprKind::Lit(lit) => Some(format!("{:?}", lit.node)),
            ExprKind::Unary(kind, _) => Some(format!("{kind:?}")),
            ExprKind::Binary(kind, ..) => Some(format!("{:?}", kind.node)),
            ExprKind::AssignOp(kind, ..) => Some(format!("{:?}", kind.node)),
            ExprKind::Field(_, field) => Some(field.name.to_string()),
            _ => None,
        };
        if let Some(op) = op {
            println!("op\t{}\t{}\t{op:?}", self.key, self.next);
        }

        use ty::adjustment::{Adjust, AutoBorrow, AutoBorrowMutability, DerefAdjustKind};
        let mut adjustments = self.ck.expr_adjustments(e).to_vec().fold_with(&mut self.shape);
        // rustc can reborrow &P as &*arg at a borrowed argument site.
        // Accept only that shared, built-in, identity adjustment at
        // the particular input that now takes its borrow by value.
        if let [deref, borrow] = adjustments.as_slice()
            && matches!(deref.kind, Adjust::Deref(DerefAdjustKind::Builtin))
            && matches!(borrow.kind, Adjust::Borrow(AutoBorrow::Ref(AutoBorrowMutability::Not)))
            && matches!(*ty.kind(),ty::Ref(_,inner,hir::Mutability::Not) if inner==deref.target)
            && fingerprint(ty) == fingerprint(output)
            && self.borrowed_argument(e)
        {
            adjustments.clear();
        }
        let hash = projection::fingerprint(tcx, &tcx.erase_and_anonymize_regions(adjustments));
        println!("adj\t{}\t{}\t{hash:?}", self.key, self.next);

        println!(
            "expr\t{}\t{}\t{kind:?}\t{:?}\t{:?}\t{tid:?}",
            self.key,
            self.next,
            fingerprint(ty),
            fingerprint(output)
        );
        self.next += 1;
        intravisit::walk_expr(self, e)
    }
}
impl Index {
    fn evidence(&self, tcx: TyCtxt<'_>) {
        for &id in self.methods.iter().chain(self.inputs.keys()).chain(self.views.keys()) {
            let mut shape = Shape::new(tcx, self, id);
            let sig = tcx.fn_sig(id).instantiate_identity().skip_norm_wip();
            let value = tcx.instantiate_bound_regions_with_erased(sig).fold_with(&mut shape);
            let fp = projection::fingerprint(tcx, &tcx.erase_and_anonymize_regions(value));
            println!("sig\t{}\t{fp:?}", path(tcx, id));
        }
        for owner in tcx.hir_body_owners() {
            if self.helper.is_some_and(|m| tcx.is_descendant_of(owner, m)) {
                continue;
            }
            let root = tcx.typeck_root_def_id_local(owner).to_def_id();
            let shape = Shape::new(tcx, self, root);
            let key = path(tcx, owner.to_def_id());
            let mut b = Body { ck: tcx.typeck(owner), shape, next: 0, key };
            b.visit_body(tcx.hir_body_owned_by(owner));
        }
    }
}
impl Callbacks for Inspect {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let selection = Index::collect(tcx, &self.0, self.1);
        selection.evidence(tcx);
        println!("complete");
        Compilation::Stop
    }
}
