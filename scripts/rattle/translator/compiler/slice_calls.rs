//! A reference to text, a slice or a dynamic callback is sized, but its
//! referent is not. Discover direct, local calls and
//! compare the concrete copies to rustc's actual substitutions.
use super::*;
use hir::def_id::DefId;
use rustc_middle::mir::TerminatorKind;
use rustc_middle::ty::{TypeFoldable, TypeVisitableExt};
use std::collections::{BTreeMap, HashMap, HashSet};

fn ordinary(tcx: TyCtxt<'_>, id: DefId) -> bool {
    matches!(
        (tcx.def_kind(id), tcx.def_kind(tcx.parent(id))),
        (DefKind::Fn, DefKind::Mod) | (DefKind::AssocFn, DefKind::Impl { of_trait: false })
    )
}

fn referent(tcx: TyCtxt<'_>, arg: ty::Ty<'_>, access: hir::Mutability) -> Option<String> {
    match (arg.kind(), access) {
        (ty::Str, hir::Mutability::Not) => Some("str".into()),
        (ty::Slice(element), hir::Mutability::Mut) if element.is_integral() => Some(element.to_string()),
        (ty::Dynamic(bounds, _), hir::Mutability::Not)
            if bounds.principal_def_id()? == tcx.lang_items().fn_trait()? && bounds.auto_traits().next().is_none() =>
        {
            Some("dyn Fn".into())
        }
        _ => None,
    }
}

fn slot(tcx: TyCtxt<'_>, id: DefId) -> Option<(usize, usize, hir::Mutability)> {
    if !ordinary(tcx, id) {
        return None;
    }
    let g = tcx.generics_of(id);
    let [param] = g.own_params.as_slice() else { return None };
    if !matches!(param.kind, ty::GenericParamDefKind::Type { .. }) {
        return None;
    }
    let sig = tcx.fn_sig(id).instantiate_identity().skip_norm_wip().skip_binder();
    let mut candidates = sig.inputs().iter().enumerate().filter_map(|(index, t)| match *t.kind() {
        ty::Ref(_, p, access) if matches!(p.kind(),ty::Param(a) if a.index==param.index) => Some((index, access)),
        _ => None,
    });
    let (index, access) = candidates.next()?;
    candidates.next().is_none().then_some((index, param.index as usize, access))
}

// Do not send every &str use through specialization. We can check a
// direct projection followed by a single method call on the field.
fn delegated_key(tcx: TyCtxt<'_>, id: DefId) -> Option<rustc_span::Span> {
    if tcx.generics_of(tcx.parent(id)).count() != 0 {
        return None;
    }
    let body = tcx.hir_maybe_body_owned_by(id.as_local()?)?;
    let [receiver, key] = body.params else { return None };
    let hir::PatKind::Binding(_, this, _, None) = receiver.pat.kind else { return None };
    let hir::PatKind::Binding(hir::BindingMode::NONE, arg, _, None) = key.pat.kind else { return None };
    let ExprKind::Block(b, None) = body.value.kind else { return None };
    let expr = match (b.stmts, b.expr) {
        ([], Some(e)) => e,
        ([stmt], None) => match stmt.kind {
            hir::StmtKind::Semi(e) if matches!(e.kind, ExprKind::Ret(Some(_))) => e,
            _ => return None,
        },
        _ => return None,
    };
    let call = if let ExprKind::Ret(Some(c)) = expr.kind { c } else { expr };
    let ExprKind::MethodCall(segment, field, [value], _) = call.kind else { return None };
    if segment.args.is_some() {
        return None;
    }
    let ExprKind::Field(base, _) = field.kind else { return None };
    if [base, field, call, value].iter().any(|e| e.span.from_expansion()) {
        return None;
    }
    let ck = tcx.typeck(id.as_local()?);
    (box_slice::binding(ck, base)? == this && box_slice::binding(ck, value)? == arg).then_some(segment.ident.span)
}

fn key_id(tcx: TyCtxt<'_>, id: DefId) -> String {
    let path = tcx.def_path_hash(id);
    format!("{:016x}{:016x}", path.stable_crate_id().as_u64(), path.local_hash().as_u64())
}

// Unused public wrappers may still be selected by a downstream crate.
// Ask rustc about the exact monomorphization. In particular, a sized key
// or an unrelated borrowed key is not a candidate for a text entry point.
pub(super) fn export(tcx: TyCtxt<'_>, owner: LocalDefId) -> Option<()> {
    let id = owner.to_def_id();
    if !tcx.visibility(id).is_public()
        || !tcx.effective_visibilities(()).is_reachable(owner)
        || tcx.def_ident_span(id)?.from_expansion()
    {
        return None;
    }
    if tcx.def_kind(id) == DefKind::Fn {
        let (0, 0, hir::Mutability::Mut) = slot(tcx, id)? else { return None };
        let call = compression::byte_sink(tcx, id)?;
        let bytes = ty::Ty::new_slice(tcx, tcx.types.u8);
        if tcx.instantiate_and_check_impossible_clauses((id, tcx.mk_args(&[bytes.into()]))) {
            return None;
        }
        println!(
            "sink_export\t{}\t{}\t{}\t{}",
            location(tcx, tcx.def_ident_span(id)?),
            location(tcx, call),
            tcx.item_name(id),
            key_id(tcx, id)
        );
        return Some(());
    }
    let (1, 0, hir::Mutability::Not) = slot(tcx, id)? else { return None };
    let decl = tcx.def_ident_span(id)?;
    let call = delegated_key(tcx, id)?;
    let sig = tcx.fn_sig(id).instantiate_identity().skip_norm_wip().skip_binder();
    if decl.from_expansion()
        || sig.output().has_param()
        || tcx.instantiate_and_check_impossible_clauses((id, tcx.mk_args(&[tcx.types.str_.into()])))
    {
        return None;
    }
    println!(
        "key_export\t{}\t{}\t{}\t{}",
        location(tcx, decl),
        location(tcx, call),
        tcx.item_name(id),
        key_id(tcx, id)
    );
    Some(())
}

pub(super) fn discover<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<()> {
    let (id, types, token, args, offset) = match e.kind {
        ExprKind::MethodCall(seg, _, args, _) if seg.args.is_none() => {
            (ck.type_dependent_def_id(e.hir_id)?, ck.node_args(e.hir_id), seg.ident.span, args, 1)
        }
        ExprKind::Call(f, args) => {
            let ExprKind::Path(hir::QPath::Resolved(None, path)) = f.kind else { return None };
            let ty::FnDef(id, types) = *ck.expr_ty(f).kind() else { return None };
            if !id.is_local() {
                let [_, seg] = path.segments else { return None };
                let types = types.skip_binder();
                let bytes = ty::Ty::new_slice(tcx, tcx.types.u8);
                let span = seg.ident.span;
                let caller = tcx.hir_enclosing_body_owner(e.hir_id);
                let parent = tcx.def_ident_span(tcx.typeck_root_def_id_local(caller))?;
                if !matches!(tcx.def_kind(caller), DefKind::Fn | DefKind::AssocFn | DefKind::Closure)
                    || path.segments.iter().any(|s| s.args.is_some())
                    || [span, e.span, parent].iter().any(|s| s.from_expansion())
                    || tcx.def_kind(id) != DefKind::Fn
                    || !tcx.parent(id).is_crate_root()
                    || types.len() != 1
                    || types.get(0)?.as_type()? != bytes
                    || slot(tcx, id)? != (0, 0, hir::Mutability::Mut)
                    || !matches!(*ck.expr_ty_adjusted(args.first()?).kind(),ty::Ref(_,t,hir::Mutability::Mut) if t==bytes)
                    || seg.ident.name != tcx.item_name(id)
                {
                    return None;
                }
                println!(
                    "sink_call\t{}\t{}\t{}\t{}\t{}\t{}",
                    location(tcx, span),
                    location(tcx, parent),
                    tcx.def_path(caller.to_def_id()).to_string_no_crate_verbose(),
                    tcx.crate_name(id.krate),
                    key_id(tcx, id),
                    tcx.item_name(id)
                );
                return Some(());
            }
            let [seg] = path.segments else { return None };
            if seg.args.is_some() || tcx.def_kind(id) != DefKind::Fn {
                return None;
            }
            (id, types.skip_binder(), seg.ident.span, args, 0)
        }
        _ => return None,
    };
    if !matches!(tcx.def_kind(owner), DefKind::Fn | DefKind::AssocFn)
        || (!id.is_local() && (offset != 1 || types.len() != 1 || !types.get(0)?.as_type()?.is_str()))
    {
        return None;
    }
    let (index, generic, access) = slot(tcx, id)?;
    let actual = types.get(generic)?.as_type()?;
    let element = referent(tcx, actual, access)?;
    if actual.is_str() {
        if offset != 1 || index != 1 {
            return None;
        }
        if id.is_local() {
            delegated_key(tcx, id)?;
        }
    }
    let arg = args.get(index.checked_sub(offset)?)?;
    if matches!(actual.kind(), ty::Dynamic(..)) {
        box_slice::binding(ck, arg)?;
        if ck.expr_ty(arg) != ck.expr_ty_adjusted(arg) {
            return None;
        }
    }
    let parent = tcx.def_ident_span(owner)?;
    if [token, e.span, parent].iter().any(|s| s.from_expansion())
        || !matches!(*ck.expr_ty_adjusted(arg).kind(),ty::Ref(_,t,m) if t==actual && m==access)
    {
        return None;
    }
    if !id.is_local() {
        println!(
            "key_call\t{}\t{}\t{}\t{}\t{}\t{}",
            location(tcx, token),
            location(tcx, parent),
            tcx.def_path(owner.to_def_id()).to_string_no_crate_verbose(),
            tcx.crate_name(id.krate),
            key_id(tcx, id),
            tcx.item_name(id)
        );
        return Some(());
    }
    let decl = tcx.def_ident_span(id)?;
    if decl.from_expansion() {
        return None;
    }
    println!(
        "slice_call\t{}\t{}\t{}\t{}\t{index}\t{element}\t{}\t{}",
        location(tcx, token),
        location(tcx, decl),
        location(tcx, parent),
        tcx.item_name(id),
        offset,
        tcx.def_path(owner.to_def_id()).to_string_no_crate_verbose()
    );
    Some(())
}

pub(super) struct Inspect {
    pub(super) copies: String,
    pub(super) callers: String,
}

type Replaced<'tcx> = HashMap<DefId, (DefId, ty::Ty<'tcx>)>;
// Passing &dyn Fn to a concrete &dyn Fn parameter introduces an
// identity Unsize in rustc's unoptimized MIR. Remove only that sequence,
// at this argument of a checked copy. A different vtable, auto trait,
// lifetime inside Fn's signature, or intervening statement cannot match.
fn callback_borrows<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mut rustc_middle::mir::Body<'tcx>,
    replaced: &Replaced<'tcx>,
) -> Option<()> {
    use rustc_middle::mir::{
        BorrowKind, CastKind, CoercionSource, Operand, ProjectionElem, Rvalue, StatementKind as S,
    };
    use ty::adjustment::PointerCoercion;
    let mut temps = std::collections::BTreeSet::new();
    let locals = &body.local_decls;
    for block in body.basic_blocks.as_mut_preserves_cfg().iter_mut() {
        let TerminatorKind::Call { func, args, .. } = &block.terminator().kind else { continue };
        let Some((target, _)) = func.const_fn_def() else { continue };
        let Some(&(old, object)) = replaced.get(&target) else { continue };
        if !matches!(object.kind(), ty::Dynamic(..)) {
            continue;
        }
        let (index, _, _) = slot(tcx, old)?;
        let Operand::Move(place) = args.get(index)?.node else { return None };
        let dst = place.as_local()?;
        let expected = locals[dst].ty;
        if !matches!(*expected.kind(),ty::Ref(_,t,hir::Mutability::Not) if t==object) {
            return None;
        }
        let mut found = None;
        for (at, window) in block.statements.windows(5).enumerate() {
            let [start, live, assign, convert, end] = window else { return None };
            if !matches!(start.kind,S::StorageLive(l) if l==dst) {
                continue;
            }
            let S::StorageLive(tmp) = live.kind else { continue };
            let S::Assign(from) = &assign.kind else { continue };
            let Rvalue::Ref(_, BorrowKind::Shared, source) = from.1 else { continue };
            let S::Assign(into) = &convert.kind else { continue };
            let Rvalue::Cast(
                CastKind::PointerCoercion(PointerCoercion::Unsize, CoercionSource::Implicit),
                Operand::Move(input),
                ty,
            ) = into.1
            else {
                continue;
            };
            if from.0.as_local() == Some(tmp)
                && into.0.as_local() == Some(dst)
                && matches!(source.projection[..], [ProjectionElem::Deref])
                && source.local != tmp
                && tmp != dst
                && source.local != dst
                && locals[source.local].ty == expected
                && locals[tmp].ty == expected
                && ty == expected
                && input.as_local() == Some(tmp)
                && matches!(end.kind,S::StorageDead(l) if l==tmp)
            {
                if found.is_some() {
                    return None;
                }
                found = Some((at, tmp));
            }
        }
        if let Some((at, tmp)) = found {
            if !temps.insert(tmp) {
                return None;
            }
            let statements = &mut block.statements;
            let S::Assign(from) = &mut statements[at + 2].kind else { return None };
            from.0 = dst.into();
            statements.drain(at + 3..at + 5);
            statements.remove(at + 1);
        }
    }
    for temp in temps.into_iter().rev() {
        projection::remove_temporary(tcx, body, temp)?;
    }
    Some(())
}

fn instantiation<'tcx>(
    tcx: TyCtxt<'tcx>,
    old: DefId,
    new: DefId,
    index: &str,
    element: &str,
) -> Option<(ty::GenericArgsRef<'tcx>, ty::GenericArgsRef<'tcx>, ty::Ty<'tcx>)> {
    let (position, generic, access) = slot(tcx, old)?;
    if position != index.parse::<usize>().ok()? || !tcx.generics_of(new).own_params.is_empty() {
        return None;
    }
    let sig = tcx.fn_sig(new).instantiate_identity().skip_norm_wip();
    let ty::Ref(_, actual, mode) = *sig.skip_binder().inputs().get(position)?.kind() else {
        return None;
    };
    let base = ty::GenericArgs::identity_for_item(tcx, new);
    if mode != access || referent(tcx, actual, mode)? != element || base.len() != generic {
        return None;
    }
    let source = tcx.mk_args_from_iter(base.iter().chain(std::iter::once(actual.into())));
    // The lifetime of a borrowed trait object can be bound by
    // this signature. Substitute inside that binder so a region
    // of the new signature stays at the same binding depth.
    let generic_sig = tcx.fn_sig(old).instantiate_identity().skip_norm_wip();
    if generic_sig.bound_vars().len() != sig.bound_vars().len() {
        return None;
    }
    let expected = generic_sig
        .rebind(ty::EarlyBinder::bind(tcx, generic_sig.skip_binder()).instantiate(tcx, source).skip_norm_wip());
    // Only after checking the complete lifetime relationships can
    // we instantiate the body. Erase the outer binder, retaining
    // higher-ranked arguments inside a callback object.
    if tcx.anonymize_bound_vars(expected) != tcx.anonymize_bound_vars(sig) {
        eprintln!("specialized signature changed for {}", tcx.item_name(old));
        return None;
    }
    let source = tcx.instantiate_bound_regions_with_erased(sig.rebind(source));
    let concrete = tcx.erase_and_anonymize_regions(source);

    Some((concrete, tcx.erase_and_anonymize_regions(base), concrete.type_at(generic)))
}

// For an imported call, look up the old method in the *same* inherent
// impl as the new target. Do not accept a same-named method on another
// type, a trait fallback, or a helper with a different signature.
fn imported<'tcx>(tcx: TyCtxt<'tcx>, new: DefId, hash: &str, original: &str) -> Option<(DefId, ty::Ty<'tcx>)> {
    if !new.is_local()
        && tcx.def_kind(new) == DefKind::Fn
        && tcx.visibility(new).is_public()
        && tcx.item_name(new).as_str().starts_with("__rattle_sink_")
    {
        let old = compression::sink_original(tcx, new, original)?;
        if key_id(tcx, old) != hash {
            return None;
        }
        let (_, _, ty) = instantiation(tcx, old, new, "0", "u8")?;
        return Some((old, ty));
    }
    if new.is_local()
        || tcx.def_kind(new) != DefKind::AssocFn
        || !ordinary(tcx, new)
        || !tcx.visibility(new).is_public()
    {
        return None;
    }
    let parent = tcx.parent(new);
    let mut methods = tcx
        .associated_items(parent)
        .in_definition_order()
        .map(|a| a.def_id)
        .filter(|&d| tcx.def_kind(d) == DefKind::AssocFn && tcx.item_name(d).as_str() == original);
    let old = methods.next()?;
    if methods.next().is_some() || tcx.generics_of(parent).count() != 0 || key_id(tcx, old) != hash {
        return None;
    }
    let (_, _, ty) = instantiation(tcx, old, new, "1", "str")?;
    Some((old, ty))
}

fn check<'tcx>(tcx: TyCtxt<'tcx>, spec: &Inspect) -> Option<()> {
    let defs = tcx
        .hir_body_owners()
        .map(|x| x.to_def_id())
        .filter(|id| matches!(tcx.def_kind(*id), DefKind::Fn | DefKind::AssocFn))
        .collect::<Vec<_>>();
    let children = defaults::children(tcx);
    let mut replaced = Replaced::new();
    let mut exports = HashSet::new();
    let mut imports = HashMap::new();
    for row in spec.copies.split('|').filter(|s| !s.is_empty()) {
        let fields = row.split(',').collect::<Vec<_>>();
        let (name, original, index, element, public) = match fields.as_slice() {
            ["import", name, hash, original] => {
                if imports.insert(*name, (*hash, *original)).is_some() {
                    return None;
                }
                continue;
            }
            ["sink", name, hash, original] => (*name, *original, "0", "u8", Some(*hash)),
            ["export", name, hash, original] => (*name, *original, "1", "str", Some(*hash)),
            [name, original, index, element] => (*name, *original, *index, *element, None),
            _ => return None,
        };
        let mut found = defs.iter().copied().filter(|id| ordinary(tcx, *id) && tcx.item_name(*id).as_str() == name);
        let new = found.next()?;
        if found.next().is_some() || !tcx.generics_of(new).own_params.is_empty() {
            return None;
        }
        let mut from = defs
            .iter()
            .copied()
            .filter(|id| tcx.parent(*id) == tcx.parent(new) && tcx.item_name(*id).as_str() == original);
        let old = from.next()?;
        if from.next().is_some() {
            return None;
        }
        if let Some(hash) = public {
            if !tcx.visibility(new).is_public() || key_id(tcx, old) != hash || !exports.insert(new) {
                return None;
            }
            if element == "u8" {
                compression::byte_sink(tcx, old)?;
                compression::byte_sink(tcx, new)?;
            } else {
                if tcx.def_kind(new) != DefKind::AssocFn {
                    return None;
                }
                delegated_key(tcx, old)?;
                delegated_key(tcx, new)?;
            }
        }
        let (concrete, base, ty) = instantiation(tcx, old, new, index, element)?;
        if !defaults::compare(tcx, concrete, base, old, new, &children) || replaced.insert(new, (old, ty)).is_some() {
            eprintln!("specialized MIR changed for {original}");
            return None;
        }
    }
    let mut callers = BTreeMap::new();
    for row in spec.callers.split('|').filter(|r| !r.is_empty()) {
        let (path, expected) = row.split_once(',')?;
        let mut uses = expected.split(',').collect::<Vec<_>>();
        uses.sort_unstable();
        if callers.insert(path, uses).is_some() {
            return None;
        }
    }
    let mut bodies = BTreeMap::new();
    if callers.is_empty() && (exports.is_empty() || exports.len() != replaced.len() || !imports.is_empty()) {
        return None;
    }
    let mut used = exports;
    let mut seen_imports = HashSet::new();
    // A direct invocation inside a parallel callback lives in the
    // closure's MIR, separate from its enclosing function.
    for id in defs
        .into_iter()
        .chain(tcx.hir_body_owners().filter(|&x| tcx.def_kind(x) == DefKind::Closure).map(|x| x.to_def_id()))
    {
        let path = tcx.def_path(id).to_string_no_crate_verbose();
        let Some(expected) = callers.remove(path.as_str()) else { continue };
        // Count direct calls before erasing substitutions. Checking one
        // occurrence would miss an omitted edit to a repeated call.
        if !replaced.is_empty() || !imports.is_empty() {
            let mut actual = vec![];
            for body in std::iter::once(tcx.optimized_mir(id)).chain(tcx.promoted_mir(id).iter()) {
                for bb in body.basic_blocks.iter() {
                    if let TerminatorKind::Call { func, .. } = &bb.terminator().kind
                        && let ty::FnDef(target, _) = func.ty(&body.local_decls, tcx).kind()
                    {
                        if !imports.is_empty()
                            && let Some(name) = tcx.opt_item_name(*target)
                            && let Some(&(hash, original)) = imports.get(name.as_str())
                        {
                            let pair = imported(tcx, *target, hash, original)?;
                            if replaced.insert(*target, pair).is_some_and(|old| old != pair) {
                                return None;
                            }
                            seen_imports.insert(name);
                        }
                        if replaced.contains_key(target) {
                            actual.push(tcx.item_name(*target).to_string());
                        }
                    }
                }
            }
            actual.sort_unstable();
            if actual != expected {
                eprintln!("wrong number or kind of specialized calls in {path}");
                return None;
            }
        }
        // Undo only the checked callee substitution in each caller.
        // The entire operand evaluation, adjustments, cleanup paths and
        // return handling must match the pre-edit MIR.
        let mut folder = ty::BottomUpFolder {
            tcx,
            lt_op: |r| r,
            ct_op: |c| c,
            ty_op: |t: ty::Ty<'tcx>| {
                if let ty::FnDef(target, args) = t.kind()
                    && let Some(&(orig, actual)) = replaced.get(target)
                {
                    used.insert(*target);
                    ty::Ty::new_fn_def(
                        tcx,
                        orig,
                        args.map_bound(|a| tcx.mk_args_from_iter(a.iter().chain(std::iter::once(actual.into())))),
                    )
                } else {
                    t
                }
            },
        };
        let code = std::iter::once(tcx.optimized_mir(id))
            .chain(tcx.promoted_mir(id).iter())
            .map(|body| {
                let mut copy = body.clone();
                callback_borrows(tcx, &mut copy, &replaced)?;
                Some(defaults::code(&copy.fold_with(&mut folder)))
            })
            .collect::<Option<Vec<_>>>()?;
        if bodies.insert(path, code).is_some() {
            return None;
        }
    }
    if !callers.is_empty() || seen_imports.len() != imports.len() || used.len() != replaced.len() {
        return None;
    }
    for (path, code) in bodies {
        println!("caller\t{path}\t{code:?}");
    }
    println!("slice-calls-complete");
    Some(())
}

impl Callbacks for Inspect {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        ty::print::with_no_trimmed_paths!(ty::print::with_no_visible_paths!(check(tcx, self)));
        Compilation::Stop
    }
}
