//! Locate the concrete string and byte arguments at the call, including
//! those inferred from a closure. Check both borrows and the Rust layout
//! again after lifting the reference types into the enum's type arguments.
use super::{DefKind, ExprKind, TyCtxt, TypeckResults, hir, location, ty};
use rustc_span::sym;
use ty::{GenericParamDefKind, Ty};

fn common<'tcx>(tcx: TyCtxt<'tcx>, t: Ty<'tcx>) -> Option<&'static str> {
    match *t.kind() {
        ty::Str => Some("str"),
        ty::Slice(elem) if elem == tcx.types.u8 => Some("[u8]"),
        _ => None,
    }
}

pub(super) fn inspect<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, expr: &'tcx hir::Expr<'tcx>) -> Option<()> {
    let ExprKind::MethodCall(seg, _, _, _) = expr.kind else { return None };
    let method = ck.type_dependent_def_id(expr.hir_id)?;
    let local = method.as_local()?;
    if tcx.def_kind(method) != DefKind::AssocFn || tcx.visibility(method).is_public() || expr.span.from_expansion() {
        return None;
    }
    let parent = tcx.opt_parent(method)?;
    if !matches!(tcx.def_kind(parent), DefKind::Impl { of_trait: false }) {
        return None;
    }
    let generics = tcx.generics_of(method);
    let mut params = generics.own_params.iter().filter(|p| matches!(p.kind, GenericParamDefKind::Type { .. }));
    let slot = params.next()?;
    let _callback = params.next()?;
    if params.next().is_some()
        || slot.index != 2
        || generics.parent_count != 1
        || tcx.effective_visibilities(()).is_exported(local)
    {
        return None;
    }
    let arg = ck.node_args(expr.hir_id).get(slot.index as usize)?.as_type()?;
    let (phase, leaf) = match *arg.kind() {
        ty::Ref(_, t, hir::Mutability::Not) if seg.args.is_some() => ("lifted", t),
        _ if seg.args.is_none() => ("plain", arg),
        _ => return None,
    };
    let tag = common(tcx, leaf)?;
    let owner = tcx.hir_enclosing_body_owner(expr.hir_id);
    if !matches!(tcx.def_kind(owner), DefKind::Fn | DefKind::AssocFn) {
        return None;
    }
    let env = ty::TypingEnv::post_analysis(tcx, owner);
    let result = tcx.erase_and_anonymize_regions(ck.expr_ty(expr));
    let ty::Adt(wrapper, output) = *result.kind() else { return None };
    if !tcx.is_diagnostic_item(sym::Result, wrapper.did()) {
        return None;
    }
    let returned = output.type_at(0);
    let ty::Adt(adt, args) = *returned.kind() else { return None };
    let id = adt.did().as_local()?;
    let first = adt.variants().iter().next()?;
    let second = adt.variants().iter().nth(1)?;
    if !adt.is_enum()
        || adt.variants().len() != 2
        || tcx.effective_visibilities(()).is_exported(id)
        || tcx.sess.opts.unstable_opts.randomize_layout
        || tcx.parent(adt.did()) != tcx.parent(parent)
    {
        return None;
    }
    let borrow = Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, leaf);
    match phase {
        "plain"
            if args.len() == 3
                && args[0].as_region().is_some()
                && args[1].as_region().is_some()
                && args[2].as_type() == Some(leaf) =>
        {
            ()
        }
        "lifted" if args.len() == 2 && args.iter().all(|t| t.as_type() == Some(borrow)) => (),
        _ => return None,
    }
    for variant in [first, second] {
        let [field] = variant.fields.raw.as_slice() else { return None };
        if field.ty(tcx, args).skip_norm_wip() != borrow {
            return None;
        }
    }
    let mut impls = 0;
    for item in tcx.hir_free_items() {
        let def = item.owner_id.to_def_id();
        if !matches!(tcx.def_kind(def), DefKind::Impl { of_trait: true }) {
            continue;
        }
        let tr = tcx.impl_trait_ref(def).skip_binder();
        if let ty::Adt(data, _) = *tr.self_ty().kind()
            && data == adt
        {
            if Some(tr.def_id) != tcx.lang_items().deref_trait() || tcx.def_span(def).from_expansion() {
                return None;
            }
            impls += 1;
        }
    }
    if impls != if phase == "plain" { 1 } else { 2 } {
        return None;
    }
    if !tcx.variances_of(id).iter().all(|v| *v == ty::Covariant) {
        return None;
    }
    let data = tcx.def_ident_span(adt.did())?;
    let function = tcx.def_ident_span(method)?;
    let name = seg.ident.span;
    if [data, function, name].iter().any(|s| s.from_expansion()) {
        return None;
    }
    let mut layout = (**tcx.layout_of(env.as_query_input(returned)).ok()?.layout).clone();
    // Rust seeds layout randomization with the nominal type. No field
    // position, niche, alignment, tag or ABI class may be discarded.
    layout.randomization_seed = Default::default();
    let path = |id| tcx.def_path(id).to_string_no_crate_verbose();
    let ty::Adt(receiver, _) = *tcx.type_of(parent).instantiate_identity().skip_norm_wip().kind() else { return None };
    let names = format!("{}\t{}\t{}\t{}", path(adt.did()), path(receiver.did()), path(method), path(owner.to_def_id()));
    println!(
        "enum_view\t{phase}\t{}\t{}\t{}\t{names}\t{tag}\t{}\t{}\t{layout:?}",
        location(tcx, data),
        location(tcx, function),
        location(tcx, name),
        layout.size.bytes(),
        layout.align.abi.bytes()
    );
    Some(())
}
