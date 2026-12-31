//! A shared str argument can be borrowed once more only if its type
//! parameter is opaque throughout the call chain. Follow every use in
//! pre-inlining MIR to a method of a trait with a verified reference
//! implementation. Reject type queries, addresses, extra dispatch, and
//! values leaving the chain, including inside promoted constants.
use super::*;
use hir::def_id::DefId;
use rustc_middle::mir::{
    self, Operand, Rvalue, StatementKind, TerminatorKind,
    visit::{PlaceContext, Visitor as MirVisitor},
};
use std::collections::HashSet;
use ty::{TypeSuperVisitable, TypeVisitable};

struct Occurs {
    index: u32,
    seen: bool,
}
impl<'tcx> ty::TypeVisitor<TyCtxt<'tcx>> for Occurs {
    fn visit_ty(&mut self, t: ty::Ty<'tcx>) {
        if let ty::Param(p) = t.kind() {
            self.seen |= p.index == self.index;
        } else if !self.seen {
            t.super_visit_with(self);
        }
    }
}
fn mentions<'tcx>(value: &impl TypeVisitable<TyCtxt<'tcx>>, index: u32) -> bool {
    let mut check = Occurs { index, seen: false };
    value.visit_with(&mut check);
    check.seen
}

// The MIR type visitor finds type operands (including generic arguments
// of calls). Also check local uses, even where a type is only implicit.
struct Uses<'a> {
    refs: &'a HashSet<mir::Local>,
    found: Vec<mir::Local>,
}
impl<'tcx> MirVisitor<'tcx> for Uses<'_> {
    fn visit_local(&mut self, l: mir::Local, _: PlaceContext, _: mir::Location) {
        if self.refs.contains(&l) {
            self.found.push(l);
        }
    }
}
fn instance<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: ty::TypingEnv<'tcx>,
    id: DefId,
    types: ty::GenericArgsRef<'tcx>,
) -> Option<ty::Instance<'tcx>> {
    let sig = tcx.fn_sig(id).instantiate_identity().skip_norm_wip().skip_binder();
    if !sig.safety().is_safe() || sig.c_variadic() || sig.abi() != rustc_abi::ExternAbi::Rust {
        return None;
    }
    let inst = ty::Instance::try_resolve(tcx, env, id, types).ok()??;
    let ty::InstanceKind::Item(def) = inst.def else { return None };
    if ty::InstanceKind::Item(id).requires_caller_location(tcx)
        || inst.def.requires_caller_location(tcx)
        || !tcx.is_mir_available(def)
    {
        return None;
    }
    Some(inst)
}

fn plain<'tcx>(value: &Operand<'tcx>) -> Option<mir::Local> {
    match value {
        Operand::Move(p) | Operand::Copy(p) => p.as_local(),
        _ => None,
    }
}

fn reborrow(r: &Rvalue<'_>) -> Option<mir::Local> {
    match r {
        Rvalue::Ref(_, mir::BorrowKind::Shared, p) if matches!(&p.projection[..], [mir::ProjectionElem::Deref]) => {
            Some(p.local)
        }
        Rvalue::Use(op, _) => plain(op),
        _ => None,
    }
}

struct Step<'tcx> {
    method: DefId,
    args: ty::GenericArgsRef<'tcx>,
    position: usize,
    index: usize,
}

// Both checks rule out type-dependent operations anywhere except the
// transfer itself. A by-value argument may only move, never be borrowed.
#[derive(Clone, Copy)]
enum Parameter {
    Shared,
    Value,
}

pub(super) fn consumed_by(tcx: TyCtxt<'_>, def: DefId) -> Option<DefId> {
    let step = follow(tcx, def, 0, 0, Parameter::Value)?;
    (step.position == 0 && step.index == 0 && step.args.len() == 1).then_some(step.method)
}

fn follow<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: DefId,
    index: u32,
    position: usize,
    parameter: Parameter,
) -> Option<Step<'tcx>> {
    let body = tcx.optimized_mir(def);
    if body.coroutine.is_some() || body.spread_arg.is_some() || body.source_scopes.iter().any(|s| s.inlined.is_some()) {
        return None;
    }
    let mut refs = HashSet::new();
    for (l, decl) in body.local_decls.iter_enumerated() {
        if !mentions(&decl.ty, index) {
            continue;
        }
        let ty = match (parameter, *decl.ty.kind()) {
            (Parameter::Shared, ty::Ref(_, t, hir::Mutability::Not)) => t,
            (Parameter::Value, _) => decl.ty,
            _ => return None,
        };
        if !matches!(ty.kind(), ty::Param(p) if p.index == index)
            || l.as_usize() <= body.arg_count && l.as_usize() != position + 1
        {
            return None;
        }
        refs.insert(l);
    }
    if !refs.iter().any(|l| l.as_usize() == position + 1) {
        return None;
    }
    let promoted = tcx.promoted_mir(def);
    if matches!(parameter, Parameter::Value) && !promoted.is_empty() {
        return None;
    }
    for b in promoted.iter() {
        if b.local_decls.iter().any(|d| mentions(&d.ty, index))
            || b.basic_blocks.iter().any(|bb| {
                bb.statements.iter().any(|s| mentions(&s.kind, index)) || mentions(&bb.terminator().kind, index)
            })
        {
            return None;
        }
    }
    let mut uses = Uses { refs: &refs, found: vec![] };
    let mut next = None;
    for (block, b) in body.basic_blocks.iter_enumerated() {
        for (i, s) in b.statements.iter().enumerate() {
            uses.found.clear();
            uses.visit_statement(s, mir::Location { block, statement_index: i });
            if mentions(&s.kind, index) {
                // A promoted value carries all the parent's parameters.
                // Only its identity arguments may mention our type. Its
                // actual value and result type were checked above.
                let StatementKind::Assign(pair) = &s.kind else { return None };
                let Rvalue::Use(Operand::Constant(c), _) = &pair.1 else { return None };
                let mir::Const::Unevaluated(uneval, t) = c.const_ else { return None };
                if !uses.found.is_empty()
                    || mentions(&t, index)
                    || uneval.def != def
                    || promoted.get(uneval.promoted?).is_none()
                    || tcx.erase_and_anonymize_regions(uneval.args)
                        != tcx.erase_and_anonymize_regions(ty::GenericArgs::identity_for_item(tcx, def))
                    || pair.0.as_local().is_none()
                {
                    return None;
                }
                continue;
            }
            if uses.found.is_empty() {
                continue;
            }
            match &s.kind {
                StatementKind::StorageLive(_) | StatementKind::StorageDead(_) => {}
                StatementKind::Assign(pair) if refs.contains(&pair.0.as_local()?) => {
                    let from = match (parameter, &pair.1) {
                        (Parameter::Shared, value) => reborrow(value)?,
                        (Parameter::Value, Rvalue::Use(Operand::Move(place), _)) => place.as_local()?,
                        _ => return None,
                    };
                    if !refs.contains(&from) {
                        return None;
                    }
                }
                _ => return None,
            }
        }
        let term = b.terminator();
        uses.found.clear();
        uses.visit_terminator(term, mir::Location { block, statement_index: b.statements.len() });
        if uses.found.is_empty() && !mentions(&term.kind, index) {
            continue;
        }
        let [key] = uses.found.as_slice() else { return None };
        let TerminatorKind::Call { func: Operand::Constant(f), args, destination, .. } = &term.kind else {
            return None;
        };
        if next.is_some() || destination.as_local().is_none() || args.iter().any(|a| mentions(&a.node, index)) {
            return None;
        }
        let position = args.iter().position(|a| plain(&a.node) == Some(*key))?;
        if matches!(parameter, Parameter::Value) && (args.len() != 1 || !matches!(args[0].node, Operand::Move(_))) {
            return None;
        }
        let ty::FnDef(method, list) = *f.const_.ty().kind() else { return None };
        let list = list.no_bound_vars()?;
        let mut positions = list.iter().enumerate().filter(|(_, a)| mentions(a, index));
        let (at, a) = positions.next()?;
        if !matches!(a.as_type()?.kind(),ty::Param(p) if p.index==index) || positions.next().is_some() {
            return None;
        }
        next = Some(Step { method, args: list, index: at, position });
    }
    next
}

struct Evidence {
    path: Vec<String>,
    provider: String,
    contract: String,
    method: String,
}
fn name(tcx: TyCtxt<'_>, id: DefId) -> String {
    format!("{}{}", tcx.crate_name(id.krate), tcx.def_path(id).to_string_no_crate_verbose())
}

fn check<'tcx>(tcx: TyCtxt<'tcx>, env: ty::TypingEnv<'tcx>, mut step: Step<'tcx>) -> Option<Evidence> {
    let mut visited = HashSet::new();
    let mut path = vec![];
    let text = tcx.types.str_;
    let borrowed = ty::Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, text);
    loop {
        let Step { method, args, index, position } = step;
        if tcx.def_kind(method) != DefKind::AssocFn || !visited.insert(method) {
            return None;
        }
        let (tr, DefKind::Trait) = tcx.assoc_parent(method)? else { return None };
        if tcx.generics_of(tr).count() != 1 || args.get(index)?.as_type()? != text {
            return None;
        }
        let original = instance(tcx, env, method, args)?;
        let mut lifted = args.to_vec();
        lifted[index] = borrowed.into();
        let lifted = instance(tcx, env, method, tcx.mk_args(&lifted))?;
        if index == 0 {
            if position != 0 {
                return None;
            }
            let a = tcx.parent(original.def_id());
            let b = tcx.parent(lifted.def_id());
            let is_impl = |id| {
                tcx.def_kind(id) == (DefKind::Impl { of_trait: true })
                    && tcx.impl_trait_ref(id).skip_binder().def_id == tr
            };
            if !is_impl(a)
                || !is_impl(b)
                || a.krate != tr.krate
                || b.krate != tr.krate
                || tcx.impl_trait_ref(a).skip_binder().self_ty() != text
                || !matches!(*tcx.impl_trait_ref(b).skip_binder().self_ty().kind(),ty::Ref(_,t,hir::Mutability::Not) if matches!(t.kind(),ty::Param(_)))
            {
                return None;
            }
            path.push(name(tcx, method));
            return Some(Evidence {
                path,
                provider: tcx.crate_name(tr.krate).to_string(),
                contract: tcx.def_path(tr).to_string_no_crate_verbose(),
                method: tcx.item_name(method).to_string(),
            });
        }
        if original.def != lifted.def || original.args.len() != lifted.args.len() {
            return None;
        }
        let mut diff = original.args.iter().zip(lifted.args).enumerate().filter(|(_, (a, b))| a != b);
        let (changed, (x, y)) = diff.next()?;
        if diff.next().is_some() || x.as_type()? != text || y.as_type()? != borrowed {
            return None;
        }
        let def = original.def_id();
        path.push(name(tcx, def));
        let next = follow(tcx, def, changed as u32, position, Parameter::Shared)?;
        step = Step {
            args: ty::EarlyBinder::bind(tcx, next.args).instantiate(tcx, original.args).skip_norm_wip(),
            ..next
        };
    }
}

// Restrict the caller to a qualified trait call that passes through
// its parameters in order. Record both the original form and the form
// with a single additional shared borrow for the post-edit check.
struct Calls<'tcx> {
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    body: &'tcx hir::Body<'tcx>,
    ck: &'tcx TypeckResults<'tcx>,
}
impl<'tcx> Calls<'tcx> {
    fn call(&self, e: &'tcx hir::Expr<'tcx>) -> Option<()> {
        let tcx = self.tcx;
        let ck = self.ck;
        let ExprKind::Call(f, values) = e.kind else { return None };
        let ExprKind::Path(hir::QPath::Resolved(None, path)) = f.kind else { return None };
        let ty::FnDef(id, types) = *ck.expr_ty(f).kind() else { return None };
        let types = types.no_bound_vars()?;
        if id.is_local()
            || tcx.def_kind(id) != DefKind::AssocFn
            || values.len() != self.body.params.len()
            || e.span.from_expansion()
            || f.span.from_expansion()
            || path.segments.iter().any(|s| s.args.is_some())
            || types.len() < 2
        {
            return None;
        }
        let (tr, DefKind::Trait) = tcx.assoc_parent(id)? else { return None };
        let ty::Adt(adt, _) = *types.type_at(0).kind() else { return None };
        if !adt.did().is_local() || tcx.generics_of(tr).count() != 1 {
            return None;
        }
        let applied = types[1].as_type()?;
        let lifted = match *applied.kind() {
            ty::Str => false,
            ty::Ref(_, t, hir::Mutability::Not) if t.is_str() => true,
            _ => return None,
        };
        let sig = tcx.fn_sig(id).instantiate_identity().skip_norm_wip().skip_binder();
        let mut keys = sig.inputs().iter().enumerate().filter(|(_, t)| {
            matches!(*t.kind(),
            ty::Ref(_,t,hir::Mutability::Not) if matches!(t.kind(),ty::Param(p) if p.index==1))
        });
        let (position, _) = keys.next()?;
        if position == 0 || keys.next().is_some() {
            return None;
        }
        for (i, (arg, p)) in values.iter().zip(self.body.params).enumerate() {
            let hir::PatKind::Binding(hir::BindingMode::NONE, binding, _, None) = p.pat.kind else { return None };
            let mut v = arg;
            if i == position {
                if !super::shared_reborrow(tcx, ck, arg) {
                    return None;
                }
                if lifted {
                    let ExprKind::AddrOf(hir::BorrowKind::Ref, hir::Mutability::Not, base) = v.kind else {
                        return None;
                    };
                    if !ck.expr_adjustments(base).is_empty() {
                        return None;
                    }
                    v = base;
                }
                if !matches!(*ck.expr_ty(v).kind(),ty::Ref(_,t,hir::Mutability::Not) if t.is_str()) {
                    return None;
                }
            }
            if v.span.from_expansion() || box_slice::binding(ck, v)? != binding {
                return None;
            }
        }
        let mut original = types.to_vec();
        original[1] = tcx.types.str_.into();
        let mode = if lifted { "borrowed" } else { "direct" };
        let site = location(tcx, values[position].span);
        let owner = self.owner.to_def_id();
        let env = ty::TypingEnv::post_analysis(tcx, self.owner);
        let entry = Step { method: id, args: tcx.mk_args(&original), index: 1, position };
        let Some(proof) = check(tcx, env, entry) else {
            println!("ref_flow_unknown\t{mode}\t{site}\t{}\t{}", tcx.crate_name(id.krate), name(tcx, id));
            return None;
        };
        println!(
            "ref_flow\t{mode}\t{site}\t{}\t{:?}\t{}\t{}\t{}\t{position}\t{}\t{}\t{}\t{}",
            tcx.def_path(owner).to_string_no_crate_verbose(),
            tcx.def_path_hash(tcx.parent(owner)),
            name(tcx, tr),
            tcx.item_name(id),
            values.len(),
            proof.provider,
            proof.contract,
            proof.method,
            proof.path.join("|")
        );
        Some(())
    }
}

impl<'tcx> Visitor<'tcx> for Calls<'tcx> {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        self.call(e);
        intravisit::walk_expr(self, e);
    }
}

pub struct Inspect;
impl Callbacks for Inspect {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        for owner in tcx.hir_body_owners() {
            if tcx.def_kind(owner) != DefKind::AssocFn
                || !matches!(tcx.def_kind(tcx.parent(owner.to_def_id())), DefKind::Impl { .. })
                || tcx.def_span(owner).from_expansion()
            {
                continue;
            }
            let Some(body) = tcx.hir_maybe_body_owned_by(owner) else { continue };
            let mut calls = Calls { tcx, owner, body, ck: tcx.typeck(owner) };
            calls.visit_body(body);
        }
        println!("ref-flow-complete");
        Compilation::Stop
    }
}
