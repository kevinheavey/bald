//! On a generic slice the local type is the index, not the receiver.
//! Keep the two families disjoint even when the same ID also indexes Vec.
use super::*;
use hir::def_id::DefId;
use rustc_span::hygiene::{ExpnKind, MacroKind};

pub fn key(tcx: TyCtxt<'_>, receiver: ty::Ty<'_>, selector: ty::Ty<'_>) -> Option<String> {
    if matches!(receiver.kind(), ty::Slice(_)) {
        let ty::Adt(adt, _) = selector.kind() else { return None };
        if tcx.lang_items().index_trait()?.krate == adt.did().krate {
            return None;
        }
        return Some(format!("element:{}", slice_output::key(tcx, selector)?));
    }
    slice_output::key(tcx, receiver)
}

pub fn candidate(tcx: TyCtxt<'_>, def: DefId) -> bool {
    let tr = tcx.impl_trait_ref(def).skip_binder();
    Some(tr.def_id) == tcx.lang_items().index_trait()
        && matches!(tr.self_ty().kind(), ty::Slice(t) if matches!(t.kind(), ty::Param(_)))
        && matches!(tr.args.type_at(1).kind(), ty::Adt(adt, _) if adt.did().is_local())
}

fn trait_name(op: &str) -> Option<&'static str> {
    match op {
        "index" => Some("ElementIndex"),
        "index_mut" => Some("ElementIndexMut"),
        _ => None,
    }
}

// Never accept a same-spelled inherent method or an unrelated trait. The
// trait and ID have to come from the same crate, including across reexports.
pub fn generated<'tcx>(tcx: TyCtxt<'tcx>, tr: DefId, args: ty::GenericArgsRef<'tcx>, op: &str) -> bool {
    let Some(name) = trait_name(op) else { return false };
    args.len() == 2
        && tcx.def_path(tr).to_string_no_crate_verbose() == format!("::__bald_elements::{name}")
        && args[1].as_type().is_some()
        && matches!(args[0].as_type().map(|t| t.kind()), Some(ty::Adt(adt, _)) if adt.did().krate == tr.krate)
}

pub fn call<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) -> Option<()> {
    let ExprKind::Call(f, [base, index]) = e.kind else { return None };
    let ty::FnDef(def, args) = ck.expr_ty(f).kind() else { return None };
    if tcx.def_kind(*def) != DefKind::AssocFn {
        return None;
    }
    let args = args.skip_binder();
    let name = tcx.item_name(*def);
    let op = name.as_str().strip_prefix("__bald_row_")?;
    if !generated(tcx, tcx.trait_of_assoc(*def)?, args, op) {
        return None;
    }
    let t = ty::Ty::new_slice(tcx, args.type_at(1));
    let id = args.type_at(0);
    let k = key(tcx, t, id)?;
    let valid = ty::InstanceKind::Item(*def).requires_caller_location(tcx)
        && ck.expr_ty_adjusted(index) == id
        && ck.expr_ty(base).peel_refs() == t
        && ck.expr_ty_adjusted(base).peel_refs() == t;
    println!(
        "call\t{k}\t{op}\tmethod\t{valid}\t{}\t{}\t{t}\t{id}\t{}",
        location(tcx, e.span),
        location(tcx, e.span.shrink_to_hi()),
        tcx.value_path_str_with_args(*def, args)
    );
    println!("accessor\t{k}\t{:?}", tcx.def_path_hash(*def));
    Some(())
}

// An expanded declaration must come from a local, private item macro.
// Record the definition's physical span. The syntax pass checks that it
// actually names a whole impl directly in that macro's single arm.
fn source(tcx: TyCtxt<'_>, span: Span) -> Option<(String, String, String)> {
    let mut origin = "direct".to_owned();
    if span.from_expansion() {
        let data = span.ctxt().outer_expn_data();
        let id = data.macro_def_id?.as_local()?;
        if !matches!(data.kind, ExpnKind::Macro(MacroKind::Bang, _))
            || data.call_site.from_expansion()
            || tcx.effective_visibilities(()).is_exported(id)
        {
            return None;
        }
        origin = location(tcx, tcx.def_span(id));
    }
    let map = tcx.sess.source_map();
    let file = map.lookup_source_file(span.lo());
    let end = map.lookup_source_file(span.hi());
    if file.start_pos != end.start_pos {
        return None;
    }
    let place = |at| format!("{}:{}", file.name.prefer_local_unconditionally(), file.original_relative_byte_pos(at).0);
    Some((place(span.lo()), place(span.hi()), origin))
}

pub fn declaration(tcx: TyCtxt<'_>, def: DefId) {
    let tr = tcx.impl_trait_ref(def).skip_binder();
    let (op, after) = if Some(tr.def_id) == tcx.lang_items().index_trait() {
        ("index", false)
    } else if Some(tr.def_id) == tcx.lang_items().index_mut_trait() {
        ("index_mut", false)
    } else if generated(tcx, tr.def_id, tr.args, "index") {
        ("index", true)
    } else if generated(tcx, tr.def_id, tr.args, "index_mut") {
        ("index_mut", true)
    } else {
        return;
    };
    let (elem, id) = if after {
        (tr.args.type_at(1), tr.self_ty())
    } else {
        let ty::Slice(t) = tr.self_ty().kind() else { return };
        (*t, tr.args.type_at(1))
    };
    if !matches!(elem.kind(), ty::Param(_)) {
        return;
    }
    let ty::Adt(adt, params) = id.kind() else { return };
    if !adt.did().is_local() {
        return;
    }
    let Some(k) = key(tcx, ty::Ty::new_slice(tcx, elem), id) else { return };
    let method = if after { format!("__bald_row_{op}") } else { op.into() };
    let items = tcx.associated_items(def);
    let valid = matches!(tcx.def_kind(tcx.parent(def)), DefKind::Mod)
        && params.is_empty()
        && adt.is_struct()
        && tcx.type_is_copy_modulo_regions(ty::TypingEnv::fully_monomorphized(), id)
        && (after
            || op == "index_mut"
            || items.in_definition_order().any(|a| {
                tcx.def_kind(a.def_id) == DefKind::AssocTy
                    && tcx.type_of(a.def_id).instantiate_identity().skip_norm_wip() == elem
            }))
        && items.in_definition_order().any(|a| {
            tcx.def_kind(a.def_id) == DefKind::AssocFn
                && tcx.item_name(a.def_id).as_str() == method
                && ty::InstanceKind::Item(a.def_id).requires_caller_location(tcx)
        });
    let span = tcx.hir_expect_item(def.expect_local()).span;
    let (lo, hi, origin) =
        source(tcx, span).unwrap_or_else(|| ("expanded".into(), "expanded".into(), "unsupported".into()));
    let header = tcx.sess.source_map().span_to_diagnostic_string(tcx.def_span(def));
    let hash = tcx.def_path_hash(def);
    println!("element\t{k}\t{op}\t{valid}\t{after}\t{lo}\t{hi}\t{origin}\t{hash:?}\t{header}");
}
