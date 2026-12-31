//! Inspect host-only derive invocations and resolved import namespaces.
use super::{Callbacks, Compilation, Compiler, DefKind, Res, TyCtxt, hir, location};
use rustc_ast_pretty::pprust;
use rustc_expand::proc_macro::{EXPAND_DERIVE_MACRO_CACHED, expand_derive_macro};
use rustc_span::{
    LocalExpnId,
    hygiene::{ExpnKind, MacroKind},
};
use std::sync::Mutex;

pub struct Inspect;
static OBSERVED: Mutex<Vec<(LocalExpnId, String)>> = Mutex::new(Vec::new());

// Rattle's FnPtr implementations exclude extern functions. Only translate
// the compiler's own Debug formatter, never a user-supplied implementation.
pub(super) fn callback_debug(tcx: TyCtxt<'_>, id: hir::def_id::DefId) {
    use rustc_middle::ty;
    use rustc_span::sym;
    callback_enum(tcx, id);
    let expansion = tcx.def_span(id).ctxt().outer_expn_data();
    if !tcx.is_automatically_derived(id)
        || !matches!(expansion.kind, ExpnKind::Macro(MacroKind::Derive, sym::Debug))
        || !expansion.macro_def_id.is_some_and(|d| tcx.crate_name(d.krate) == sym::core)
        || Some(tcx.impl_trait_ref(id).skip_binder().def_id) != tcx.get_diagnostic_item(sym::Debug)
    {
        return;
    }
    let t = tcx.type_of(id).instantiate_identity().skip_norm_wip();
    let ty::Adt(def, args) = t.kind() else { return };
    if !def.did().is_local()
        || !def.is_struct()
        || !args.is_empty()
        || !def.repr().c()
        || def.repr().packed()
        || tcx.def_kind(tcx.parent(def.did())) != DefKind::Mod
    {
        return;
    }
    let mut fields = Vec::new();
    let mut has_callback = false;
    for field in &def.non_enum_variant().fields {
        let ty = tcx.type_of(field.did).instantiate_identity().skip_norm_wip();
        let is_callback = if let ty::Adt(option, args) = ty.kind()
            && Some(option.did()) == tcx.lang_items().option_type()
            && let ty::FnPtr(..) = args.type_at(0).kind()
        {
            let sig = args.type_at(0).fn_sig(tcx).skip_binder();
            sig.abi() == (rustc_abi::ExternAbi::C { unwind: false }) && sig.safety().is_unsafe() && !sig.c_variadic()
        } else {
            false
        };
        has_callback |= is_callback;
        // A development dependency can re-export e.g. core::ffi::c_void.
        // Its preferred diagnostic path is configuration-dependent.
        let canonical = ty::print::with_no_trimmed_paths!(ty::print::with_no_visible_paths!(ty.to_string()));
        fields.push(format!("{}:{}:{canonical}", field.name, is_callback));
    }
    if has_callback && let Some(span) = tcx.def_ident_span(def.did()) {
        println!(
            "callback_debug\t{}\t{}\t{}\t{}",
            location(tcx, span),
            location(tcx, expansion.call_site),
            tcx.def_path_str(def.did()),
            fields.join("\t")
        );
    }
}

impl Callbacks for Inspect {
    fn after_crate_root_parsing(&mut self, _: &Compiler, _: &mut rustc_ast::Crate) -> Compilation {
        // The pinned compiler exposes a callback before parsing a derive's
        // returned tokens. Always delegate to its uncached implementation.
        // Each inspection runs in its own process and fresh working directory.
        EXPAND_DERIVE_MACRO_CACHED.swap(
            &((|id, input, cx: &mut rustc_expand::base::ExtCtxt<'_>, client| {
                let result = expand_derive_macro(id, input, cx, client)?;
                OBSERVED.lock().unwrap().push((id, pprust::tts_to_string(&result)));
                Ok(result)
            }) as fn(_, _, &mut rustc_expand::base::ExtCtxt<'_>, _) -> _),
        );
        Compilation::Continue
    }
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        for (id, text) in OBSERVED.lock().unwrap().drain(..) {
            let data = id.expn_data();
            let ExpnKind::Macro(MacroKind::Derive, name) = data.kind else { panic!("not a derive") };
            let driver = data.macro_def_id.expect("missing derive definition");
            println!(
                "generated\t{}\t{}\t{}\t{:?}",
                tcx.crate_name(driver.krate),
                name,
                location(tcx, data.call_site),
                text
            );
        }
        for id in tcx.hir_free_items() {
            let item = tcx.hir_item(id);
            let hir::ItemKind::Use(tree) = item.kind else { continue };
            let mut names = Vec::new();
            for res in tree.resolutions() {
                if let Some(Res::Def(DefKind::Macro(kinds), d)) = res.macro_ns
                    && kinds == hir::def::MacroKinds::DERIVE
                    && res.type_ns.is_none()
                    && res.value_ns.is_none()
                {
                    names.push(format!("{}::{}", tcx.crate_name(d.krate), tcx.item_name(d)));
                } else {
                    names.push("-".to_string())
                }
            }
            if names.iter().any(|n| n != "-") {
                println!("imports\t{}\t{}", location(tcx, item.span), names.join(","));
            }
        }
        println!("derives-complete");
        Compilation::Stop
    }
}

fn callback_enum(tcx: TyCtxt<'_>, id: hir::def_id::DefId) {
    use rustc_middle::ty;
    use rustc_span::sym;
    let expansion = tcx.def_span(id).ctxt().outer_expn_data();
    if !tcx.is_automatically_derived(id)
        || !expansion.macro_def_id.is_some_and(|d| tcx.crate_name(d.krate) == sym::core)
    {
        return;
    }
    let ExpnKind::Macro(MacroKind::Derive, name @ (sym::Debug | sym::Hash)) = expansion.kind else {
        return;
    };
    let tr = tcx.impl_trait_ref(id).skip_binder();
    let t = tr.self_ty();
    let ty::Adt(def, args) = t.kind() else {
        return;
    };
    if !def.did().is_local()
        || !def.is_enum()
        || !args.is_empty()
        || tcx.def_kind(tcx.parent(def.did())) != DefKind::Mod
    {
        return;
    }
    let mut output = vec![];
    let mut any = false;
    for (i, disc) in def.discriminants(tcx) {
        let variant = def.variant(i);
        let mut fields = vec![];
        for f in &variant.fields {
            let v = tcx.type_of(f.did).instantiate_identity().skip_norm_wip();
            if let ty::FnPtr(..) = v.kind() {
                let sig = v.fn_sig(tcx).skip_binder();
                if matches!(sig.abi(), rustc_abi::ExternAbi::C { unwind: false }) && !sig.c_variadic() {
                    any = true;
                    let ty = ty::print::with_no_trimmed_paths!(ty::print::with_no_visible_paths!(v.to_string()));
                    fields.push(format!("cb:{ty}"));
                    continue;
                }
            }
            fields.push("value".into());
        }
        output.push(format!("{}:{}:{}:{}", variant.name, disc.ty, disc.val, fields.join("|")));
    }
    if any && let Some(span) = tcx.def_ident_span(def.did()) {
        println!(
            "c_enum\t{}\t{}\t{name}\t{}\t{}\t{}",
            location(tcx, span),
            location(tcx, expansion.call_site),
            tcx.def_path(def.did()).to_string_no_crate_verbose(),
            tcx.get_diagnostic_item(name) == Some(tr.def_id),
            output.join("\t")
        );
    }
}
