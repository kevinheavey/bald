//! Check defaults such as O = <T as Trait>::Item with a simultaneous
//! equality T: Trait<Item = O>. Both the bound and the projection must
//! refer to the exact same associated type on the same type parameter.
use super::*;
use hir::def_id::DefId;
use rustc_data_structures::stable_hash::{StableHash, StableHasher};
use rustc_hashes::Hash128;

fn projection(ty: ty::Ty<'_>) -> Option<(DefId, u32)> {
    let ty::Alias(_, ty::AliasTy { kind: ty::Projection { def_id }, args, .. }) = *ty.kind() else {
        return None;
    };
    if args.len() != 1 {
        return None;
    }
    let ty::Param(p) = args.type_at(0).kind() else { return None };
    Some((def_id, p.index))
}

fn associated(tcx: TyCtxt<'_>, target: DefId) -> Option<(DefId, String)> {
    let tr = tcx.trait_of_assoc(target)?;
    let module = tcx.parent(tr);
    if !tr.is_local() || !tcx.opt_item_name(module).is_some_and(|n| n.as_str().starts_with("__bald_assoc_")) {
        return Some((target, "direct".into()));
    }
    // A generated private module has just one implementation, for
    // every T subject to the original trait requirement. Follow its
    // associated type definition, never just its spelling.
    let &[imp] = tcx.trait_impls_of(tr).blanket_impls() else { return None };
    let [param] = tcx.generics_of(imp).own_params.as_slice() else { return None };
    let tr_ref = tcx.impl_trait_ref(imp).skip_binder();
    if tcx.parent(imp) != module || !matches!(tr_ref.self_ty().kind(),ty::Param(t) if t.index==param.index) {
        return None;
    }
    let item = tcx.associated_items(imp).in_definition_order().find(|it| it.trait_item_def_id() == Some(target))?;
    let (source, index) = projection(tcx.type_of(item.def_id).instantiate_identity().skip_norm_wip())?;
    (index == param.index).then(|| (source, tcx.item_name(module).to_string()))
}

// A dialect trait method can expose two witnesses for the same field
// type if the default on its nominal input or result gets its own helper.
// Follow the resolved projection, including when a type alias hides it.
fn parameter(t: ty::Ty<'_>, index: u32) -> bool {
    matches!(t.kind(),ty::Param(p) if p.index==index)
}

fn shares_default(tcx: TyCtxt<'_>, t: ty::Ty<'_>, source: DefId, input: u32, output: u32) -> bool {
    let ty::Adt(d, args) = t.kind() else { return false };
    if !d.did().is_local() {
        return false;
    }
    tcx.generics_of(d.did()).own_params.iter().any(|param| {
        if !matches!(param.kind, ty::GenericParamDefKind::Type { has_default: true, synthetic: false, .. })
            || !parameter(args.type_at(param.index as usize), output)
        {
            return false;
        }
        let Some((item, index)) = projection(tcx.type_of(param.def_id).instantiate_identity().skip_norm_wip()) else {
            return false;
        };
        item == source && index < param.index && parameter(args.type_at(index as usize), input)
    })
}

fn role(tcx: TyCtxt<'_>, id: DefId, source: DefId, input: u32, output: u32) -> &'static str {
    if tcx.def_kind(id) == DefKind::Trait {
        let mut connects = false;
        for m in tcx.associated_items(id).in_definition_order() {
            if tcx.def_kind(m.def_id) != DefKind::AssocFn || tcx.defaultness(m.def_id).has_value() {
                return "separate";
            }
            let sig = tcx.fn_sig(m.def_id).instantiate_identity().skip_norm_wip().skip_binder();
            connects |= sig
                .inputs_and_output
                .iter()
                .any(|t| t.walk().filter_map(|v| v.as_type()).any(|v| shares_default(tcx, v, source, input, output)));
        }
        return if connects { "signature" } else { "separate" };
    }
    let mut used = false;
    for field in tcx.adt_def(id).all_fields() {
        let t = tcx.type_of(field.did).instantiate_identity().skip_norm_wip();
        for part in t.walk().filter_map(|v| v.as_type()) {
            // A nested omitted argument can rely on local normalization
            // of the original equality in a derived method. Preserve it.
            if projection(part) == Some((source, input)) {
                return "separate";
            }
            used |= parameter(part, output);
        }
    }
    // An equality can itself be the only use of a parameter. A predicate
    // on () would make that parameter unused (E0392).
    if used { "field" } else { "separate" }
}

const EQUALITY: &str = "__bald_assoc_equal";

// Apart from implicit sizedness, the helper must work for every
// type. In particular an impl limited to Copy would lose valid callers.
fn plain(tcx: TyCtxt<'_>, id: DefId, is_trait: bool) -> bool {
    let generics = tcx.generics_of(id);
    let n = if is_trait { 3 } else { 1 };
    if generics.count() != n
        || generics.has_self != is_trait
        || generics
            .own_params
            .iter()
            .any(|p| !matches!(p.kind, ty::GenericParamDefKind::Type { has_default: false, synthetic: false, .. }))
    {
        return false;
    }
    let mut seen = vec![false; n];
    for (clause, _) in tcx.explicit_clauses_of(id).instantiate_own(tcx, ty::GenericArgs::identity_for_item(tcx, id)) {
        let Some(bound) = clause.skip_norm_wip().as_trait_clause().and_then(|b| b.no_bound_vars()) else {
            return false;
        };
        let ty::Param(p) = bound.self_ty().kind() else { return false };
        let required =
            if is_trait && p.index == 0 { tcx.lang_items().meta_sized_trait() } else { tcx.lang_items().sized_trait() };
        if bound.polarity != ty::ClausePolarity::Positive || Some(bound.trait_ref.def_id) != required {
            return false;
        }
        let Some(slot) = seen.get_mut(p.index as usize) else { return false };
        if std::mem::replace(slot, true) {
            return false;
        }
    }
    seen.into_iter().all(|x| x)
}

// Authenticate the private marker as the unique positive impl on the
// unit type with the same type parameter in *both* argument positions.
// A name match or even a successful recompile cannot establish this.
fn equal(tcx: TyCtxt<'_>, tr: DefId) -> bool {
    if !tr.is_local() || tcx.item_name(tr).as_str() != "Same" {
        return false;
    }
    let module = tcx.parent(tr);
    if module.is_crate_root()
        || tcx.def_kind(module) != DefKind::Mod
        || !tcx.parent(module).is_crate_root()
        || tcx.opt_item_name(module).is_none_or(|n| n.as_str() != EQUALITY)
        || tcx.visibility(module).is_public()
        || !tcx.visibility(tr).is_public()
        || !plain(tcx, tr, true)
        || tcx.effective_visibilities(()).is_exported(tr.expect_local())
        || tcx.associated_items(tr).in_definition_order().next().is_some()
    {
        return false;
    }
    let mut impls = tcx.all_impls(tr);
    let Some(imp) = impls.next() else { return false };
    if impls.next().is_some()
        || !imp.is_local()
        || tcx.parent(imp) != module
        || tcx.impl_polarity(imp) != ty::ImplPolarity::Positive
        || !plain(tcx, imp, false)
    {
        return false;
    }
    let [param] = tcx.generics_of(imp).own_params.as_slice() else { return false };
    let reference = tcx.impl_trait_ref(imp).skip_binder();
    reference.self_ty().is_unit()
        && reference.args.len() == 3
        && parameter(reference.args.type_at(1), param.index)
        && parameter(reference.args.type_at(2), param.index)
}

fn marker(tcx: TyCtxt<'_>, id: DefId, source: DefId, input: u32, output: u32) -> bool {
    tcx.explicit_clauses_of(id)
        .instantiate_own(tcx, ty::GenericArgs::identity_for_item(tcx, id))
        .filter_map(|(clause, _)| clause.skip_norm_wip().as_trait_clause()?.no_bound_vars())
        .filter(|bound| {
            let tr = bound.trait_ref;
            bound.polarity == ty::ClausePolarity::Positive
                && tr.self_ty().is_unit()
                && tr.args.len() == 3
                && equal(tcx, tr.def_id)
                && tr.args.get(1).and_then(|a| a.as_type()).and_then(projection) == Some((source, input))
                && tr.args.get(2).and_then(|a| a.as_type()).is_some_and(|t| parameter(t, output))
        })
        .count()
        == 1
}

pub fn declaration(tcx: TyCtxt<'_>, id: DefId) {
    if !matches!(tcx.def_kind(id), DefKind::Struct | DefKind::Enum | DefKind::Trait) {
        return;
    }
    let generics = tcx.generics_of(id);
    for param in &generics.own_params {
        if !matches!(param.kind, ty::GenericParamDefKind::Type { has_default: true, synthetic: false, .. }) {
            continue;
        }
        let Some((item, index)) = projection(tcx.type_of(param.def_id).instantiate_identity().skip_norm_wip()) else {
            continue;
        };
        if index >= param.index || generics.has_self && index == 0 {
            continue;
        }
        let Some((source, via)) = associated(tcx, item) else { continue };
        let base = generics.param_at(index as usize, tcx);
        let args = ty::GenericArgs::identity_for_item(tcx, id);
        let matches = tcx
            .explicit_clauses_of(id)
            .instantiate_own(tcx, args)
            .filter_map(|(clause, _)| {
                let eq = clause.skip_norm_wip().as_projection_clause()?.no_bound_vars()?;
                (eq.def_id() == source
                    && eq.projection_term.args.len() == 1
                    && matches!(eq.self_ty().kind(),ty::Param(x) if x.index==index)
                    && matches!(eq.term.as_type()?.kind(),ty::Param(x) if x.index==param.index))
                .then_some(())
            })
            .count();
        let via = match matches {
            1 => via,
            0 if via == "direct" && marker(tcx, id, source, index, param.index) => EQUALITY.into(),
            _ => continue,
        };
        let role = if via == "direct" { role(tcx, id, source, index, param.index) } else { "rewritten" };
        let Some(at) = tcx.def_ident_span(param.def_id) else { continue };
        let Some(from) = tcx.def_ident_span(base.def_id) else { continue };
        let name = |def: DefId| {
            if def.is_local() {
                tcx.def_path(def).to_string_no_crate_verbose()
            } else {
                format!("{:?}", tcx.def_path_hash(def))
            }
        };
        println!(
            "bound_default\t{via}\t{role}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            location(tcx, at),
            location(tcx, from),
            name(id),
            param.index,
            param.name,
            index,
            base.name,
            name(source),
            tcx.item_name(source)
        );
    }
}

// The ordinary MIR printer abbreviates types whose last argument is
// structurally equal to a default. Changing the way that default is
// expressed can therefore change the spelling of unchanged MIR. Compare
// rustc's stable hash of each typed body, including all generic arguments.
fn record(tcx: TyCtxt<'_>, id: DefId, flavor: &str, value: &impl StableHash) {
    let fp = fingerprint(tcx, value);
    println!("mir\t{:?}\t{flavor}\t{fp:?}", tcx.def_path_hash(id));
}

pub(super) fn fingerprint(tcx: TyCtxt<'_>, value: &impl StableHash) -> Hash128 {
    tcx.with_stable_hashing_context(|mut hcx| {
        let mut hasher = StableHasher::new();
        hcx.while_hashing_spans(false, |hcx| value.stable_hash(hcx, &mut hasher));
        hasher.finish()
    })
}

pub enum Mode {
    Exact,
    Identity,
    Pointer(String),
    Functions,
    ByteSteps,
    Cyclic,
    Closures,
    SliceForward(String),
    OwnedItem(String),
    OsCalls,
    Queries,
    Indices,
    Family(String),
}
pub struct Inspect(pub Mode);

// A new path segment, shared borrow or call introduces one local HIR id. The
// containing function, sibling closures and nested closures can all carry
// later ids in their lint roots. Reindex only across these specific nodes,
// leaving owners, scope trees and the identity of each lint root intact.
#[derive(Default)]
struct SyntaxIds(std::collections::HashMap<LocalDefId, std::collections::BTreeSet<usize>>);

// Reconstruct the extra HIR nodes at the exact positions supplied by the
// two rewriters. A receiver type includes one node per path segment and
// possibly an outer slice type. A reborrow adds an address and a dereference.
// Never count a pre-existing qualified path or reborrow elsewhere.
struct Inserted<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    sites: std::collections::BTreeSet<&'a str>,
    ids: &'a mut SyntaxIds,
    reborrow: bool,
}

impl<'tcx> Visitor<'tcx> for Inserted<'_, 'tcx> {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        if !e.span.from_expansion() {
            let mut added = Vec::new();
            match e.kind {
                ExprKind::Path(hir::QPath::Resolved(Some(t), path))
                    if !self.reborrow && path.segments.last().is_some_and(|s| s.ident.name.as_str() == "to_owned") =>
                {
                    let inner = if let hir::TyKind::Slice(elem) = t.kind { elem } else { t };
                    if let hir::TyKind::Path(hir::QPath::Resolved(None, ty)) = inner.kind
                        && ty.segments.iter().all(|seg| seg.args().is_empty())
                    {
                        added.push(t.hir_id);
                        if inner.hir_id != t.hir_id {
                            added.push(inner.hir_id);
                        }
                        added.extend(ty.segments.iter().map(|seg| seg.hir_id));
                    }
                }
                ExprKind::AddrOf(hir::BorrowKind::Ref, _, deref)
                    if self.reborrow && matches!(deref.kind, ExprKind::Unary(hir::UnOp::Deref, _)) =>
                {
                    added.extend([e.hir_id, deref.hir_id]);
                }
                _ => {}
            }
            if !added.is_empty() && self.sites.remove(location(self.tcx, e.span).as_str()) {
                for id in added {
                    if id.owner != e.hir_id.owner
                        || !self.ids.0.entry(id.owner.def_id).or_default().insert(id.local_id.as_usize())
                    {
                        self.tcx.dcx().err("ambiguous HIR node in inserted syntax");
                    }
                }
            }
        }
        intravisit::walk_expr(self, e);
    }
}

impl SyntaxIds {
    fn collect(tcx: TyCtxt<'_>, mode: &Mode) -> Self {
        let mut ids = Self::default();
        if let Mode::OwnedItem(sites) | Mode::SliceForward(sites) = mode
            && !sites.is_empty()
        {
            let mut visitor = Inserted {
                tcx,
                sites: sites.lines().collect(),
                ids: &mut ids,
                reborrow: matches!(mode, Mode::SliceForward(_)),
            };
            if visitor.sites.len() != sites.lines().count() {
                tcx.dcx().err("duplicate location in inserted syntax");
            }
            for owner in tcx.hir_body_owners() {
                visitor.visit_expr(tcx.hir_body_owned_by(owner).value);
            }
            if !visitor.sites.is_empty() {
                tcx.dcx().err("inserted syntax did not match the recorded HIR locations");
            }
        }
        if let Mode::Pointer(spec) = mode
            && let Some(getter) = spec.strip_prefix("call:")
        {
            for owner in tcx.hir_body_owners().filter(|&d| tcx.def_kind(d) == DefKind::Fn) {
                if let Some(id) = foreign_pointer::added_call(tcx, owner, getter) {
                    ids.0.entry(id.owner.def_id).or_default().insert(id.local_id.as_usize());
                }
            }
        }
        if matches!(mode, Mode::Queries | Mode::Indices) {
            for owner in tcx.hir_body_owners().filter(|&d| tcx.def_kind(d) == DefKind::Closure) {
                let inserted = match mode {
                    Mode::Queries => query_ref::borrow_id(tcx, owner),
                    Mode::Indices => closure_index::inspect(tcx, owner, false),
                    _ => unreachable!(),
                };
                if let Some(id) = inserted {
                    ids.0.entry(id.owner.def_id).or_default().insert(id.local_id.as_usize());
                }
            }
        }
        ids
    }

    fn renumber(&self, body: &mut rustc_middle::mir::Body<'_>) {
        for scope in body.source_scopes.iter_mut() {
            if let rustc_middle::mir::ClearCrossCrate::Set(data) = &mut scope.local_data
                && let Some(nodes) = self.0.get(&data.lint_root.owner.def_id)
            {
                let local = data.lint_root.local_id.as_usize();
                if nodes.contains(&local) {
                    println!("invalid lint root inside added syntax");
                    return;
                }
                data.lint_root.local_id = hir::ItemLocalId::from_usize(local - nodes.range(..local).count());
            }
        }
    }
}

// In a private copy used for comparison, remove only one temporary
// with no remaining reads, borrows, debug bindings or references.
pub(super) fn remove_temporary<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mut rustc_middle::mir::Body<'tcx>,
    temp: rustc_middle::mir::Local,
) -> Option<()> {
    use rustc_middle::mir::{
        Local, Location,
        visit::{MutVisitor, PlaceContext},
    };
    if temp.as_usize() <= body.arg_count || temp.as_usize() >= body.local_decls.len() {
        return None;
    }
    struct Shift<'tcx> {
        tcx: TyCtxt<'tcx>,
        removed: Local,
        escaped: bool,
    }
    impl<'tcx> MutVisitor<'tcx> for Shift<'tcx> {
        fn tcx(&self) -> TyCtxt<'tcx> {
            self.tcx
        }
        fn visit_local(&mut self, l: &mut Local, _: PlaceContext, _: Location) {
            if *l == self.removed {
                self.escaped = true;
            }
            if *l > self.removed {
                *l = Local::from_usize(l.as_usize() - 1);
            }
        }
    }

    let mut shift = Shift { tcx, removed: temp, escaped: false };
    shift.visit_body_preserves_cfg(body);
    if shift.escaped {
        return None;
    }
    body.local_decls.raw.remove(temp.as_usize());
    Some(())
}

fn erase_scopes<'tcx>(tcx: TyCtxt<'tcx>, body: &mut rustc_middle::mir::Body<'tcx>) {
    use rustc_middle::mir::{OUTERMOST_SOURCE_SCOPE, SourceScope, visit::MutVisitor};
    struct Outer<'tcx>(TyCtxt<'tcx>);
    impl<'tcx> MutVisitor<'tcx> for Outer<'tcx> {
        fn tcx(&self) -> TyCtxt<'tcx> {
            self.0
        }
        fn visit_source_scope(&mut self, scope: &mut SourceScope) {
            *scope = OUTERMOST_SOURCE_SCOPE;
        }
    }
    Outer(tcx).visit_body_preserves_cfg(body);
}

// A local helper and a prebuilt standard library method have distinct
// DefIds, debug tables and inlining scopes. Compare the actual typed
// instructions, argument and result types, temporaries and CFG instead.
pub(super) fn operations(tcx: TyCtxt<'_>, id: DefId) -> Option<String> {
    if !tcx.is_mir_available(id) || ty::InstanceKind::Item(id).requires_caller_location(tcx) {
        return None;
    }
    let body = tcx.optimized_mir(id).clone();
    if body.coroutine.is_some() || body.spread_arg.is_some() || !tcx.promoted_mir(id).is_empty() {
        return None;
    }
    body_hash(tcx, body)
}

pub(super) fn body_hash<'tcx>(tcx: TyCtxt<'tcx>, mut body: rustc_middle::mir::Body<'tcx>) -> Option<String> {
    erase_scopes(tcx, &mut body);
    let locals = body.local_decls.iter().map(|decl| decl.ty).collect::<Vec<_>>();
    let hash: Hash128 = tcx.with_stable_hashing_context(|mut hcx| {
        let mut hasher = StableHasher::new();
        hcx.while_hashing_spans(false, |hcx| {
            body.arg_count.stable_hash(hcx, &mut hasher);
            locals.stable_hash(hcx, &mut hasher);
            body.basic_blocks.stable_hash(hcx, &mut hasher);
        });
        hasher.finish()
    });
    Some(format!("{hash:?}"))
}

// Replace a verified call in a private copy used only for hashing.
// Change exactly its function operand and corresponding monomorphization
// obligation. Preserve all argument and result places and control flow.
type Direct<'tcx> = (DefId, ty::GenericArgsRef<'tcx>);
pub(super) fn compare_calls<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mut rustc_middle::mir::Body<'tcx>,
    mut redirect: impl FnMut(Direct<'tcx>, Span) -> Option<Direct<'tcx>>,
) {
    use rustc_middle::mir::{MentionedItem, Operand, TerminatorKind};
    for bb in body.basic_blocks.as_mut_preserves_cfg() {
        let span = bb.terminator().source_info.span;
        let TerminatorKind::Call { func, fn_span, .. } = &mut bb.terminator_mut().kind else {
            continue;
        };
        let Some(call) = func.const_fn_def() else {
            continue;
        };
        let Operand::Constant(source) = func else {
            continue;
        };
        let old = source.const_.ty();
        // Only direct calls with the receiver lifetime already instantiated.
        if source.user_ty.is_some() || !matches!(old.kind(),ty::FnDef(_,a) if a.bound_vars().is_empty()) {
            continue;
        }
        let Some((target, args)) = redirect(call, span) else {
            continue;
        };
        let new = ty::Ty::new_fn_def(tcx, target, ty::Binder::dummy(args));
        for mention in body.mentioned_items.iter_mut().flatten() {
            if mention.span == span && mention.node == MentionedItem::Fn(old) {
                mention.node = MentionedItem::Fn(new);
            }
        }
        *func = Operand::zero_sized_constant(new, *fn_span);
    }
}

// An explicit intermediate borrow introduces a debug variable and a
// lexical scope. The closure's lint root also gets a new HIR number.
// Compare every executable operation, type, local, edge and unwind path.
// Never discard inlining metadata. The caller disables MIR inlining.
fn executable<'tcx>(tcx: TyCtxt<'tcx>, id: DefId, mir: &rustc_middle::mir::Body<'tcx>) {
    use rustc_middle::mir::{ClearCrossCrate, OUTERMOST_SOURCE_SCOPE};
    if mir.source_scopes.iter().any(|s| s.inlined.is_some()) {
        return record(tcx, id, "body", mir);
    }
    let mut body = mir.clone();
    body.var_debug_info.clear();
    body.source_scopes.truncate(1);
    body.source_scopes[OUTERMOST_SOURCE_SCOPE].local_data = ClearCrossCrate::Clear;
    erase_scopes(tcx, &mut body);
    record(tcx, id, "body", &body);
}

impl Callbacks for Inspect {
    fn config(&mut self, c: &mut Config) {
        Inputs.config(c);
    }

    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        println!("inputs-complete");
        locations::inspect(tcx);
        let family = if let Mode::Family(spec) = &self.0 {
            let Some(family) = family::verify(tcx, spec) else {
                return Compilation::Stop;
            };
            Some(family)
        } else {
            None
        };
        let cycle = if matches!(self.0, Mode::Cyclic) {
            let Some(mapping) = super::cyclic::Mapping::new(tcx) else {
                tcx.dcx().err("missing or ambiguous cyclic owner and standard library evidence");
                return Compilation::Stop;
            };
            Some(mapping)
        } else {
            None
        };
        let syntax = SyntaxIds::collect(tcx, &self.0);
        for &owner in tcx.mir_keys(()) {
            let id = owner.to_def_id();
            if cycle.as_ref().is_some_and(|c| c.helper(id)) {
                // The private helper itself has no equivalent body in the caller.
                // Its source and concurrency protocol have separate checks.
                continue;
            }
            let retained = family.as_ref().filter(|v| v.retained(tcx, id));
            // This is the sole body added by this pass. Its entire
            // optimized implementation is checked independently.
            if matches!(self.0, Mode::OsCalls) && os_collect::generated(tcx, id) {
                println!("os_helper\t{:?}", tcx.def_path_hash(id));
                continue;
            }
            if matches!(self.0, Mode::Functions) {
                let tag = match tcx.def_kind(id) {
                    DefKind::Fn | DefKind::AssocFn => Some("function"),
                    DefKind::AnonConst => Some("anonymous constant"),
                    _ => None,
                };
                if let Some(tag) = tag {
                    println!("mir\t{:?}\t{tag}\t{}", tcx.def_path_hash(id), tcx.def_path_str(id));
                }
            }
            if tcx.is_const_fn(owner) {
                if !matches!(tcx.constness(owner), hir::Constness::Const { always: true }) {
                    record(tcx, id, "fn", tcx.optimized_mir(owner));
                }
                record(tcx, id, "ctfe", tcx.mir_for_ctfe(owner));
            } else if let Some(value) = tcx.trivial_const(owner) {
                record(tcx, id, "const", &value);
                continue;
            } else {
                let body = tcx.instance_mir(ty::InstanceKind::Item(id));
                if let Mode::Pointer(spec) = &self.0 {
                    let mut copy = if tcx.def_kind(id) == DefKind::Fn {
                        foreign_pointer::canonicalize(tcx, owner, body, spec).unwrap_or_else(|| body.clone())
                    } else {
                        body.clone()
                    };
                    syntax.renumber(&mut copy);
                    record(tcx, id, "body", &copy);
                } else if matches!(self.0, Mode::Identity)
                    && matches!(tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn | DefKind::Closure)
                {
                    record(tcx, id, "body", &identity::canonicalize(tcx, owner, body));
                } else if matches!(self.0, Mode::Indices | Mode::Queries) {
                    let mut copy = body.clone();
                    syntax.renumber(&mut copy);
                    if matches!(self.0, Mode::Queries)
                        && tcx.def_kind(id) == DefKind::Closure
                        && query_ref::canonicalize(tcx, owner, &mut copy).is_some()
                    {
                        println!("query_route\t{}", tcx.def_path(id).to_string_no_crate_verbose());
                    }
                    record(tcx, id, "body", &copy);
                } else if let Some(c) = &cycle {
                    let Some(copy) = c.canonical(body) else {
                        tcx.dcx().err(format!("unsupported cyclic owner use at {}", tcx.def_path_str(id)));
                        return Compilation::Stop;
                    };
                    record(tcx, id, "body", &copy);
                } else if matches!(self.0, Mode::ByteSteps)
                    && matches!(tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn | DefKind::Closure)
                    && body.coroutine.is_none()
                    && body.spread_arg.is_none()
                {
                    // The standard library and the explicit byte-pointer
                    // chain have different inline scopes. Keep every typed
                    // operation, control-flow edge, local and argument.
                    let hash = body_hash(tcx, body.clone()).unwrap();
                    println!("mir\t{:?}\toperations\t{hash}", tcx.def_path_hash(id));
                } else if matches!(self.0, Mode::Closures)
                    && matches!(tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn | DefKind::Closure)
                {
                    executable(tcx, id, body);
                } else if matches!(self.0, Mode::SliceForward(_) | Mode::OwnedItem(_) | Mode::OsCalls)
                    && matches!(tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn | DefKind::Closure)
                {
                    let mut copy = body.clone();
                    if matches!(self.0, Mode::OsCalls) {
                        os_collect::canonicalize(tcx, owner, &mut copy);
                    } else if matches!(self.0, Mode::SliceForward(_)) {
                        slice_forward::canonicalize(tcx, owner, &mut copy);
                    }
                    syntax.renumber(&mut copy);
                    record(tcx, id, "body", &copy);
                } else {
                    record(tcx, id, "body", body);
                    if let Some(v) = retained
                        && matches!(tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn | DefKind::Closure)
                    {
                        let mut copy = body.clone();
                        if v.redirect(tcx, &mut copy) {
                            record(tcx, id, "redirect", &copy);
                        }
                    }
                }
            }
            for (i, body) in tcx.promoted_mir(owner).iter().enumerate() {
                record(tcx, id, &format!("promoted-{i}"), body);
            }
        }
        println!("mir-complete");
        Compilation::Stop
    }
}
