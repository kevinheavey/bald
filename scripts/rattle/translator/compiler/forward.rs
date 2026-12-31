//! Inspect the source before moving overrides. Rustc decides both which
//! trait was selected and which implementation a concrete call will use.
use super::*;
use hir::def_id::DefId;

pub(super) fn standard(tcx: TyCtxt<'_>, trait_id: DefId) -> Option<&'static str> {
    if trait_id.is_local() || trait_id.krate != tcx.get_diagnostic_item(rustc_span::sym::From)?.krate {
        return None;
    }
    if tcx.lang_items().iterator_trait() == Some(trait_id) {
        return Some("Iterator");
    }
    if tcx.lang_items().deref_trait() == Some(trait_id) {
        return Some("Deref");
    }
    // Match the definition path, independent of pub use and import aliases.
    let path = tcx.def_path(trait_id).to_string_no_crate_verbose();
    match path.as_str() {
        "::iter::traits::double_ended::DoubleEndedIterator" => Some("DoubleEndedIterator"),
        "::io::write::Write" => Some("IoWrite"),
        "::fmt::Write" => Some("Write"),
        "::clone::Clone" => Some("Clone"),
        "::convert::AsMut" => Some("AsMut"),
        _ => None,
    }
}

pub(super) fn id(tcx: TyCtxt<'_>, def: DefId) -> String {
    format!("{}:{:?}", tcx.crate_name(def.krate), tcx.def_path_hash(def))
}

// Rust can implement a trait independently on the value and on a
// reference to it. Use the same identity at the impl, at calls (after
// auto-borrow) and after monomorphization, including default methods.
fn receiver(tcx: TyCtxt<'_>, ty: ty::Ty<'_>) -> Option<String> {
    let (inner, suffix) = match ty.kind() {
        ty::Ref(_, inner, mutability) => (*inner, if mutability.is_mut() { ":&mut" } else { ":&" }),
        _ => (ty, ""),
    };
    let ty::Adt(adt, _) = inner.kind() else { return None };
    Some(format!("{}{suffix}", id(tcx, adt.did())))
}

pub(super) fn slot(tcx: TyCtxt<'_>, def: DefId) -> String {
    tcx.def_ident_span(def).map(|s| location(tcx, s)).unwrap_or_else(|| "unknown".to_owned())
}

fn transferable(tcx: TyCtxt<'_>, param: DefId) -> bool {
    tcx.def_kind(param) == DefKind::TyParam
        && matches!(tcx.def_kind(tcx.parent(param)), DefKind::Fn | DefKind::AssocFn | DefKind::Impl { of_trait: true })
}

// A direct return-position impl Trait can expose one more bound without
// naming the hidden type. Exclude trait declarations, nested opaques,
// async futures and code whose signature we cannot edit.
fn local_result<'tcx>(tcx: TyCtxt<'tcx>, ty: ty::Ty<'tcx>) -> Option<(Span, DefId)> {
    let ty::Alias(_, ty::AliasTy { kind: ty::Opaque { def_id }, .. }) = *ty.kind() else { return None };
    let opaque = def_id.as_local()?;
    let parent = tcx.parent(def_id).as_local()?;
    if tcx.def_kind(parent) != DefKind::Fn {
        return None;
    }
    let sig = tcx.hir_node_by_def_id(parent).fn_decl()?;
    let hir::FnRetTy::Return(ret) = sig.output else { return None };
    let hir::TyKind::OpaqueDef(item) = ret.kind else { return None };
    if item.def_id != opaque || ret.span.from_expansion() {
        return None;
    }
    let ty::Adt(adt, _) = tcx.type_of(def_id).instantiate_identity().skip_norm_wip().kind() else { return None };
    Some((ret.span, adt.did()))
}

// Only propagate an obligation along an exact parameter substitution.
// Passing Map<I, F> does not in general imply any new bound on I.
fn transfers<'tcx>(tcx: TyCtxt<'tcx>, owner: LocalDefId, def: DefId, args: ty::GenericArgsRef<'tcx>, resolved: bool) {
    if args.is_empty() || !matches!(tcx.def_kind(def), DefKind::Fn | DefKind::AssocFn) {
        return;
    }
    // An impl-level parameter and a method-level parameter have
    // different substitutions. Only the selected instance has the
    // former. Keep its method identity so lowering can ignore callers
    // of methods that stayed in the original trait.
    let (item, record) = if resolved {
        if tcx.def_kind(def) != DefKind::AssocFn {
            return;
        }
        let Some((imp, DefKind::Impl { of_trait: true })) = tcx.assoc_parent(def) else { return };
        (imp, format!("forward_impl_arg\t{}", id(tcx, def)))
    } else {
        (def, "forward_arg".into())
    };
    let root = tcx.typeck_root_def_id_local(owner);
    let from = tcx.generics_of(root);
    for formal in &tcx.generics_of(item).own_params {
        if let Some(actual) = args.get(formal.index as usize).and_then(|a| a.as_type())
            && let ty::Param(p) = actual.kind()
            && (p.index as usize) < from.count()
        {
            let param = from.param_at(p.index as usize, tcx).def_id;
            let outward = if transferable(tcx, param) { id(tcx, param) } else { "-".into() };
            println!(
                "{record}\t{}\t{outward}\t{}\t{}",
                id(tcx, formal.def_id),
                slot(tcx, param),
                slot(tcx, root.to_def_id())
            );
        } else if let Some(actual) = args.get(formal.index as usize).and_then(|a| a.as_type())
            && let ty::Adt(adt, params) = actual.kind()
            && params.is_empty()
        {
            let selected = if resolved { id(tcx, def) } else { "-".into() };
            println!("forward_nominal\t{selected}\t{}\t{}", id(tcx, formal.def_id), id(tcx, adt.did()));
        } else if let Some(actual) = args.get(formal.index as usize).and_then(|a| a.as_type())
            && let Some((span, _)) = local_result(tcx, actual)
        {
            println!("{record}\t{}\t-\t{}\tresult", id(tcx, formal.def_id), location(tcx, span));
        }
    }
}

pub fn declaration(tcx: TyCtxt<'_>, def: DefId) {
    let tr = tcx.impl_trait_ref(def).skip_binder();
    extend::declaration(tcx, def, tr.def_id);
    if [tcx.lang_items().drop_trait(), tcx.lang_items().unpin_trait()].contains(&Some(tr.def_id))
        && let ty::Adt(adt, _) = tr.self_ty().kind()
    {
        println!("forward_pin_hook\t{}", id(tcx, adt.did()));
    }
    let Some(trait_name) = standard(tcx, tr.def_id) else { return };
    // A consumer can need the companion on an ordinary concrete Clone
    // type. Ask the compiler for the actual selection. In particular
    // Copy, derive names and the absence of a source token do not prove
    // that the optimized method is absent.
    if trait_name == "Clone"
        && let ty::Adt(adt, params) = tr.self_ty().kind()
        && params.is_empty()
        && adt.did().is_local()
        && tcx.def_kind(tcx.parent(adt.did())) == DefKind::Mod
        && let Some(span) = tcx.def_ident_span(adt.did())
        && !span.from_expansion()
        && let Some(method) = tcx
            .associated_items(tr.def_id)
            .in_definition_order()
            .find(|m| tcx.item_name(m.def_id).as_str() == "clone_from")
        && let Ok(Some(instance)) =
            ty::Instance::try_resolve(tcx, ty::TypingEnv::fully_monomorphized(), method.def_id, tr.args)
        && instance.def_id() == method.def_id
    {
        println!("forward_default_clone\t{}\t{}", id(tcx, adt.did()), location(tcx, span));
    }
    if trait_name == "AsMut" && !tr.args.type_at(1).is_str() {
        return;
    }
    let span = tcx.def_span(def);
    let source = location(tcx, span.source_callsite());
    let owner = receiver(tcx, tr.self_ty()).unwrap_or_else(|| "other".into());
    for method in tcx.associated_items(def).in_definition_order() {
        if let Some(item) = method.trait_item_def_id()
            && tcx.def_kind(item) == DefKind::AssocFn
        {
            println!(
                "forward_impl\t{source}\t{}\t{owner}\t{trait_name}\t{}\t{}",
                slot(tcx, method.def_id),
                tcx.item_name(item),
                id(tcx, method.def_id)
            );
        }
    }
}

// A chain of standard maps folds through its input. Record the chain only
// if the compiler selected the standard implementations at *every* hop.
// Rust's Sum for a primitive integer folds from zero, with the overflow
// policy of the calling crate. Custom Sum implementations are opaque.
fn mapped<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    results: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
    def: DefId,
    args: ty::GenericArgsRef<'tcx>,
) -> Option<()> {
    let ExprKind::MethodCall(seg, mut input, _, _) = e.kind else { return None };
    let iterator = tcx.lang_items().iterator_trait()?;
    let env = ty::TypingEnv::post_analysis(tcx, owner);
    let terminal = ty::Instance::try_resolve(tcx, env, def, args).ok()??.def_id();
    let method = tcx.item_name(def);
    let mut total = "-".to_owned();
    match method.as_str() {
        "sum" if terminal == def && results.expr_ty(e).is_integral() => {
            total = results.expr_ty(e).to_string();
        }
        "fold" if terminal != def && terminal.krate == iterator.krate => (),
        _ => return None,
    }
    let mut sites = Vec::new();
    while let ExprKind::MethodCall(map, source, [_], _) = input.kind {
        let method = results.type_dependent_def_id(input.hir_id)?;
        if tcx.trait_of_assoc(method) != Some(iterator) || tcx.item_name(method).as_str() != "map" {
            break;
        }
        let params = results.node_args(input.hir_id);
        if params.len() != 3
            || map.ident.span.from_expansion()
            || !results.expr_adjustments(source).is_empty()
            || !results.expr_adjustments(input).is_empty()
            || tcx.generics_of(method).count() != 3
            || ty::Instance::try_resolve(tcx, env, method, params).ok()??.def_id() != method
        {
            return None;
        }
        if sites.is_empty() && total != "-" && params.type_at(1) != results.expr_ty(e) {
            return None;
        }
        let ty::Adt(adt, _) = results.expr_ty(input).kind() else { return None };
        if adt.did().krate != iterator.krate
            || tcx.def_path(adt.did()).to_string_no_crate_verbose() != "::iter::adapters::map::Map"
        {
            return None;
        }
        sites.push(location(tcx, map.ident.span));
        input = source;
    }
    if sites.is_empty() || seg.ident.span.from_expansion() {
        return None;
    }
    let ty::Adt(base, _) = results.expr_ty(input).kind() else { return None };
    println!(
        "forward_maps\t{}\t{method}\t{}\t{total}\t{}\t{}",
        location(tcx, seg.ident.span),
        id(tcx, base.did()),
        tcx.sess.overflow_checks(),
        sites.join("\t")
    );
    Some(())
}

// On the pinned compiler, the provided count consumes its receiver
// through fold. Resolve next (a required method with no extra generic
// arguments) to find the actual Iterator impl, including in crates with
// several disjoint impls of the same nominal type. Never infer the
// presence of fold from the receiver's spelling.
fn counted<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    e: &'tcx hir::Expr<'tcx>,
    args: ty::GenericArgsRef<'tcx>,
) -> Option<()> {
    let ExprKind::MethodCall(seg, _, [], _) = e.kind else { return None };
    if seg.ident.span.from_expansion() || !matches!(args.type_at(0).kind(), ty::Adt(..)) {
        return None;
    }
    let iterator = tcx.lang_items().iterator_trait()?;
    let method = |name: &str| {
        tcx.associated_items(iterator)
            .in_definition_order()
            .find(|item| tcx.item_name(item.def_id).as_str() == name)
            .map(|item| item.def_id)
    };
    let next =
        ty::Instance::try_resolve(tcx, ty::TypingEnv::post_analysis(tcx, owner), method("next")?, args).ok()??;
    let imp = tcx.impl_of_assoc(next.def_id())?;
    let fold = method("fold")?;
    let selected = tcx.associated_items(imp).in_definition_order().find(|m| m.trait_item_def_id() == Some(fold))?;
    // Only the two value arguments of the standard equality assertions
    // will be considered by the syntax pass. A user macro with the same
    // name can stringify a method call or reuse it at a different type.
    let assertion = tcx.hir_parent_iter(e.hir_id).find_map(|(_, node)| {
        let hir::Node::Expr(parent) = node else { return None };
        if !parent.span.from_expansion() {
            return None;
        }
        let x = parent.span.ctxt().outer_expn_data();
        let id = x.macro_def_id?;
        (tcx.is_diagnostic_item(rustc_span::sym::assert_eq_macro, id)
            || tcx.is_diagnostic_item(rustc_span::sym::assert_ne_macro, id))
        .then(|| location(tcx, x.call_site))
    });
    println!(
        "forward_count\t{}\t{}\t{}\t{}",
        location(tcx, seg.ident.span),
        id(tcx, selected.def_id),
        tcx.sess.overflow_checks(),
        assertion.as_deref().unwrap_or("-"),
    );
    Some(())
}

pub fn usage<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    results: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
    def: DefId,
) {
    transfers(tcx, owner, def, results.node_args(e.hir_id), false);
    if tcx.def_kind(def) != DefKind::AssocFn {
        return;
    }
    let (kind, method) = match e.kind {
        ExprKind::MethodCall(seg, ..) => ("dot", seg.ident.span),
        ExprKind::Path(hir::QPath::Resolved(_, p)) => ("trait", p.segments.last().unwrap().ident.span),
        ExprKind::Path(hir::QPath::TypeRelative(_, seg)) => ("type", seg.ident.span),
        _ => return,
    };
    if !method.from_expansion() {
        println!("forward_binding\t{}\t{}", location(tcx, method), id(tcx, def));
    }
    if let Some(impl_id) = tcx.impl_of_assoc(def)
        && let ty::Adt(a, _) = tcx.type_of(impl_id).instantiate_identity().skip_norm_wip().kind()
        && tcx.lang_items().pin_type() == Some(a.did())
        && matches!(tcx.item_name(def).as_str(), "get_unchecked_mut" | "get_ref" | "new_unchecked")
    {
        if let Some((imp, DefKind::Impl { of_trait: false })) = tcx.assoc_parent(owner.to_def_id())
            && let ty::Adt(adt, _) = tcx.type_of(imp).instantiate_identity().skip_norm_wip().kind()
        {
            println!("forward_pin\t{}\t{}\t{}", slot(tcx, owner.to_def_id()), id(tcx, adt.did()), tcx.item_name(def));
        }
    }
    let Some(tr) = tcx.trait_of_assoc(def) else {
        return;
    };
    if kind == "dot" && !method.from_expansion() {
        extend::usage(tcx, owner, results, e, def, tr);
    }
    let Some(trait_name) = standard(tcx, tr) else { return };
    let args = match (e.kind, results.expr_ty(e).kind()) {
        (ExprKind::Path(_), ty::FnDef(item, args)) if *item == def && args.bound_vars().is_empty() => {
            args.skip_binder()
        }
        _ => results.node_args(e.hir_id),
    };
    if args.len() != tcx.generics_of(def).count() {
        println!("forward_unknown\t{trait_name}\t{}\t{}", tcx.item_name(def), location(tcx, method));
        return;
    }
    if trait_name == "AsMut" && !args.type_at(1).is_str() {
        return;
    }
    if trait_name == "Iterator" && matches!(tcx.item_name(def).as_str(), "fold" | "sum") {
        mapped(tcx, owner, results, e, def, args);
    }
    let self_ty = args.type_at(0);
    let enclosing = tcx.typeck_root_def_id_local(owner);
    let receiver = match self_ty.kind() {
        ty::Adt(..) | ty::Ref(..) => receiver(tcx, self_ty).unwrap_or_else(|| "other".into()),
        ty::Param(p) => {
            let def = tcx.generics_of(enclosing).param_at(p.index as usize, tcx).def_id;
            if transferable(tcx, def) {
                println!("forward_parameter\t{}\t{}", slot(tcx, def), id(tcx, def));
            }
            format!("param:{}", slot(tcx, def))
        }
        _ if matches!(trait_name, "Iterator" | "DoubleEndedIterator") => {
            if let Some((span, hidden)) = local_result(tcx, self_ty) {
                format!("result:{}|{}", id(tcx, hidden), location(tcx, span))
            } else {
                "other".to_string()
            }
        }
        _ => "other".to_owned(),
    };
    let chosen = match ty::Instance::try_resolve(tcx, ty::TypingEnv::post_analysis(tcx, owner), def, args) {
        Ok(Some(inst)) if inst.def_id() == def => "default".to_owned(),
        Ok(Some(inst)) => {
            transfers(tcx, owner, inst.def_id(), inst.args, true);
            id(tcx, inst.def_id())
        }
        Ok(None) => "bound".to_owned(),
        Err(_) => "error".to_owned(),
    };
    if trait_name == "Iterator" && tcx.item_name(def).as_str() == "count" && chosen == "default" {
        counted(tcx, owner, e, args);
    }
    println!(
        "forward_use\t{}\t{kind}\t{trait_name}\t{}\t{receiver}\t{chosen}\t{}\t{}",
        location(tcx, method),
        tcx.item_name(def),
        slot(tcx, enclosing.to_def_id()),
        location(tcx, e.span.source_callsite())
    );
}

// When one macro generates both the impl and checks for unsized targets,
// identify the invocation to specialize by the *resolved* AsMut<str>.
pub struct Bounds<'tcx>(pub TyCtxt<'tcx>);
impl<'tcx> Visitor<'tcx> for Bounds<'tcx> {
    fn visit_trait_ref(&mut self, tr: &'tcx hir::TraitRef<'tcx>) {
        if tr.trait_def_id().is_some_and(|d| self.0.is_diagnostic_item(rustc_span::sym::IntoIterator, d)) {
            println!("extend_bound\t{}", location(self.0, tr.path.span));
        }
        if tr.trait_def_id().and_then(|id| standard(self.0, id)) == Some("AsMut")
            && let Some(last) = tr.path.segments.last()
            && let [hir::GenericArg::Type(t)] = last.args().args
            && let hir::TyKind::Path(hir::QPath::Resolved(_, p)) = t.kind
            && matches!(p.res, Res::PrimTy(hir::PrimTy::Str))
        {
            println!(
                "forward_text\t{}\t{}",
                location(self.0, tr.path.span),
                location(self.0, tr.path.span.source_callsite())
            );
        }
        intravisit::walk_trait_ref(self, tr)
    }
}

// Rustc has resolved associated types, opaque return types, adapter
// internals and vtables by this point. A default still instantiated for
// an override owner in the translated Rust form is a dispatch failure.
pub struct Concrete;
impl Callbacks for Concrete {
    fn config(&mut self, c: &mut Config) {
        Inputs.config(c);
    }

    fn after_analysis<'tcx>(&mut self, compiler: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        use rustc_middle::mono::MonoItem;
        LocationInputs.after_analysis(compiler, tcx);
        let mut seen = std::collections::HashSet::new();
        for unit in tcx.collect_and_partition_mono_items(()).codegen_units {
            for item in unit.items().keys() {
                let MonoItem::Fn(instance) = item else { continue };
                let def = instance.def_id();
                if tcx.def_kind(def) != DefKind::AssocFn || !seen.insert(instance) {
                    continue;
                }
                if matches!(tcx.assoc_parent(def), Some((_, DefKind::Impl { of_trait: false })))
                    && instance.def.requires_caller_location(tcx)
                {
                    println!(
                        "concrete_tracked\t{}\t{}{}",
                        tcx.crate_name(def.krate),
                        tcx.def_path_str(def),
                        locations::accessor(tcx, def)
                    );
                }
                let (tr, recv, source) = if let Some(trait_id) = tcx.trait_of_assoc(def) {
                    (trait_id, instance.args.type_at(0), "trait")
                } else if let Some((imp, DefKind::Impl { of_trait: true })) = tcx.assoc_parent(def) {
                    let tr = tcx.impl_trait_ref(imp).instantiate(tcx, instance.args).skip_norm_wip();
                    (tr.def_id, tr.self_ty(), "impl")
                } else {
                    continue;
                };
                let Some(owner) = receiver(tcx, recv) else { continue };
                if let Some(t) = standard(tcx, tr) {
                    if t == "AsMut"
                        && (source == "impl"
                            && !tcx
                                .impl_trait_ref(tcx.parent(def))
                                .instantiate(tcx, instance.args)
                                .skip_norm_wip()
                                .args
                                .type_at(1)
                                .is_str()
                            || source == "trait" && !instance.args.type_at(1).is_str())
                    {
                        continue;
                    }
                    println!(
                        "concrete\t{source}\t{}\t{t}\t{}\t{}\t{recv} via {instance}",
                        owner,
                        tcx.item_name(def),
                        id(tcx, def)
                    );
                } else if tcx.item_name(def).as_str().starts_with("__bald_") {
                    println!(
                        "concrete\tforward\t{}\t{}\t{}\t{}\t{recv}",
                        owner,
                        tcx.item_name(tr),
                        tcx.item_name(def),
                        id(tcx, def)
                    );
                }
            }
        }
        println!("concrete-complete");
        Compilation::Stop
    }
}
