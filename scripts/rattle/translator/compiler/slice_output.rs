//! A user Index impl returning [T] cannot be expressed by the Rattle
//! Index trait. Resolve both sides of each bracket before removing it.
use super::*;
use hir::def_id::DefId;
use rustc_ast::visit as ast_visit;
use rustc_span::hygiene::{ExpnKind, MacroKind};

pub struct Inspect;

fn invocation(tcx: TyCtxt<'_>, span: Span) -> Option<String> {
    let data = span.ctxt().outer_expn_data();
    let ExpnKind::Macro(MacroKind::Bang, name) = data.kind else { return None };
    let call = data.call_site;
    if call.from_expansion() || !data.macro_def_id?.is_local() {
        return None;
    }
    Some(format!("{}\t{}\t{name}", location(tcx, call), location(tcx, call.shrink_to_hi())))
}

// Keep the compiler's expanded AST. A macro definition can emit the same
// bracket many times at different types, including non-indexed receivers.
struct Expansions<'tcx>(TyCtxt<'tcx>);
impl<'a> ast_visit::Visitor<'a> for Expansions<'_> {
    fn visit_item(&mut self, item: &'a rustc_ast::Item) {
        if item.span.from_expansion() {
            let call = item.span.source_callsite();
            let text = if matches!(item.kind, rustc_ast::ItemKind::Impl(_)) && invocation(self.0, item.span).is_some() {
                rustc_ast_pretty::pprust::item_to_string(item)
            } else {
                String::new()
            };
            println!("expanded-item\t{}\t{}\t{text:?}", location(self.0, call), location(self.0, call.shrink_to_hi()));
        }
        ast_visit::walk_item(self, item);
    }
}

fn impl_identity(tcx: TyCtxt<'_>, id: DefId) {
    let hash = tcx.def_path_hash(id);
    let span = tcx.def_span(id);
    let trait_ref = tcx.impl_trait_ref(id).skip_binder();
    let predicates = tcx
        .explicit_clauses_of(id)
        .instantiate_own(tcx, ty::GenericArgs::identity_for_item(tcx, id))
        .map(|(p, _)| p.skip_norm_wip().to_string())
        .collect::<Vec<_>>();
    let methods =
        tcx.associated_items(id).in_definition_order().map(|a| tcx.item_name(a.def_id).to_string()).collect::<Vec<_>>();
    println!("impl-identity\t{hash:?}\t{trait_ref}\t{predicates:?}\t{methods:?}");
    if let Some(call) = invocation(tcx, span) {
        let map = tcx.sess.source_map();
        let name = map.span_to_diagnostic_string(span);
        let start = map.span_to_diagnostic_string(span.source_callsite().shrink_to_lo());
        println!("expanded-impl\t{call}\t{hash:?}\t<impl at {name}>\t<impl at {start} {hash:?}>");
    }
}

pub(super) fn key(tcx: TyCtxt<'_>, t: ty::Ty<'_>) -> Option<String> {
    let ty::Adt(adt, _) = t.kind() else { return None };
    let id = adt.did();
    Some(format!("{}{}", tcx.crate_name(id.krate), tcx.def_path(id).to_string_no_crate_verbose()))
}

pub fn candidate(tcx: TyCtxt<'_>, id: DefId) -> bool {
    if element_index::candidate(tcx, id) {
        return true;
    }
    let tr = tcx.impl_trait_ref(id).skip_binder();
    Some(tr.def_id) == tcx.lang_items().index_trait()
        && tcx.associated_items(id).in_definition_order().any(|a| {
            if tcx.def_kind(a.def_id) != DefKind::AssocTy {
                return false;
            }
            match tcx.type_of(a.def_id).instantiate_identity().skip_norm_wip().kind() {
                ty::Slice(_) => true,
                ty::Alias(_, ty::AliasTy { kind: ty::Projection { def_id }, args, .. }) => {
                    if tcx.trait_of_assoc(*def_id) == tcx.lang_items().index_trait() {
                        return tcx.item_name(*def_id).as_str() == "Output"
                            && matches!(tr.args.type_at(1).kind(), ty::Param(_))
                            && args.type_at(1) == tr.args.type_at(1)
                            && matches!(args.type_at(0).kind(), ty::Slice(_));
                    }
                    tcx.trait_of_assoc(*def_id)
                        .is_some_and(|tr| tcx.is_diagnostic_item(rustc_span::sym::SliceIndex, tr))
                        && tcx.item_name(*def_id).as_str() == "Output"
                        && args.type_at(0) == tr.args.type_at(1)
                        && matches!(args.type_at(1).kind(), ty::Slice(_))
                }
                _ => false,
            }
        })
}

// Both forms must delegate to the slice's own Index method. A direct
// accessor must return the exact borrow without a user-defined conversion.
enum Delegation {
    Selector,
    Slice(Span),
}

fn delegates<'tcx>(tcx: TyCtxt<'tcx>, imp: DefId, method: DefId, tr: DefId, index: ty::Ty<'tcx>) -> Option<Delegation> {
    let local = method.as_local()?;
    let body = tcx.hir_body_owned_by(local);
    let ExprKind::Block(block, None) = body.value.kind else { return None };
    let e = block.expr?;
    let ExprKind::Call(f, [input, _]) = e.kind else { return None };
    let ck = tcx.typeck(local);
    let ty::FnDef(def, args) = ck.expr_ty(f).kind() else { return None };
    if !block.stmts.is_empty()
        || tcx.def_kind(*def) != DefKind::AssocFn
        || tcx.trait_of_assoc(*def) != Some(tr)
        || tcx.item_name(*def) != tcx.item_name(method)
    {
        return None;
    }
    // Only the resolved Index or IndexMut method has this parameter
    // list. Other two-operand functions may have no type parameters.
    let args = args.skip_binder();
    let slice = args.type_at(0);
    if !matches!(slice.kind(), ty::Slice(_)) || args.type_at(1) != index {
        return None;
    }
    let direct = matches!(input.kind, ExprKind::MethodCall(..));
    if direct {
        let ExprKind::MethodCall(_, recv, [], _) = input.kind else { return None };
        let view = ck.type_dependent_def_id(input.hir_id)?;
        let ty::Ref(_, result, access) = *ck.expr_ty(input).kind() else { return None };
        // Body typeck erases the receiver's regions. Compare in that
        // representation. The exact self expression and method are kept
        // in the generated Rust code, including its lifetime checks.
        let owner = tcx.impl_trait_ref(imp).skip_binder().self_ty();
        if !view.is_local()
            || !matches!(tcx.def_kind(tcx.parent(view)), DefKind::Impl { of_trait: false })
            || result != slice
            || access.is_mut() != (Some(tr) == tcx.lang_items().index_mut_trait())
            || tcx.erase_and_anonymize_regions(ck.expr_ty(recv).peel_refs()) != tcx.erase_and_anonymize_regions(owner)
            || input.span.from_expansion()
        {
            return None;
        }
    }
    let parameters = ty::GenericArgs::identity_for_item(tcx, imp);
    let mut predicates = tcx.explicit_clauses_of(imp).instantiate_own(tcx, parameters).filter_map(|(clause, span)| {
        let pred = clause.skip_norm_wip().as_trait_clause()?.no_bound_vars()?.trait_ref;
        (pred.def_id == tr && pred.self_ty() == slice && pred.args.type_at(1) == index).then_some(span)
    });
    match predicates.next() {
        Some(span) if predicates.next().is_none() => Some(Delegation::Slice(span)),
        None if !direct => Some(Delegation::Selector),
        _ => None,
    }
}

fn declaration(tcx: TyCtxt<'_>, id: DefId) {
    let tr = tcx.impl_trait_ref(id).skip_binder();
    if matches!(tr.self_ty().kind(), ty::Slice(_))
        || element_index::generated(tcx, tr.def_id, tr.args, "index")
        || element_index::generated(tcx, tr.def_id, tr.args, "index_mut")
    {
        element_index::declaration(tcx, id);
        return;
    }
    let op = if candidate(tcx, id) {
        "index"
    } else if Some(tr.def_id) == tcx.lang_items().index_mut_trait() {
        "index_mut"
    } else {
        return;
    };
    let k = key(tcx, tr.self_ty()).unwrap_or_else(|| "?".into());
    let Some(method) = tcx.associated_items(id).in_definition_order().find(|a| tcx.item_name(a.def_id).as_str() == op)
    else {
        return;
    };
    let arg = tr.args.type_at(1);
    let route =
        if matches!(arg.kind(), ty::Param(_)) { delegates(tcx, id, method.def_id, tr.def_id, arg) } else { None };
    let generic = route.is_some();
    let supported = matches!(tr.self_ty().kind(),ty::Adt(adt,_) if adt.did().is_local())
        && (arg == tcx.types.usize || generic)
        && matches!(tcx.def_kind(tcx.parent(id)), DefKind::Mod)
        && ty::InstanceKind::Item(method.def_id).requires_caller_location(tcx);
    println!("impl\t{k}\t{op}\t{supported}\t{}\t{:?}", location(tcx, tcx.def_span(id)), tcx.def_path_hash(id));
    if generic {
        println!("delegated\t{k}\t{op}");
    }
    if let Some(Delegation::Slice(span)) = route {
        println!("slice_predicate\t{k}\t{op}\t{}\t{}", location(tcx, span), location(tcx, span.shrink_to_hi()));
    }
}

struct Uses<'tcx> {
    tcx: TyCtxt<'tcx>,
    ck: &'tcx TypeckResults<'tcx>,
}

impl<'tcx> Uses<'tcx> {
    fn expression(&self, e: &'tcx hir::Expr<'tcx>) -> Option<()> {
        let tcx = self.tcx;
        let ck = self.ck;
        let start = location(tcx, e.span);
        let end = location(tcx, e.span.shrink_to_hi());
        if e.span.from_expansion() {
            let x = e.span.ctxt().outer_expn_data();
            if let Some(id) = x.macro_def_id
                && (Some(id.krate) == tcx.lang_items().index_trait().map(|d| d.krate)
                    && matches!(tcx.item_name(id).as_str(), "assert" | "assert_eq" | "assert_ne")
                    || tcx.get_diagnostic_name(id).is_some_and(|name| {
                        matches!(name.as_str(), "println_macro" | "print_macro" | "eprintln_macro" | "eprint_macro")
                    }))
                && !x.call_site.from_expansion()
            {
                println!(
                    "macro\t{}\t{}\t{}",
                    location(tcx, x.call_site),
                    location(tcx, x.call_site.shrink_to_hi()),
                    tcx.item_name(id)
                );
            }
            if x.macro_def_id.is_some_and(|id| tcx.is_diagnostic_item(rustc_span::sym::assert_macro, id))
                && let ExprKind::Call(_, [arg]) = e.kind
                && let ExprKind::Lit(literal) = arg.kind
                && let rustc_ast::LitKind::Str(text, _) = literal.node
                && text.as_str().starts_with("assertion failed: ")
            {
                println!(
                    "assert\t{}\t{}\t{:?}",
                    location(tcx, x.call_site),
                    location(tcx, x.call_site.shrink_to_hi()),
                    text.as_str()
                );
            }
        }
        let (base, kind, input) = match e.kind {
            ExprKind::Call(..) => return element_index::call(tcx, ck, e),
            ExprKind::Index(base, index, _) => (base, "bracket", Some(index)),
            ExprKind::MethodCall(_, base, args, _) => (base, "method", args.first()),
            ExprKind::Path(ref q) => {
                if let Res::Def(DefKind::AssocFn, def) = ck.qpath_res(q, e.hir_id)
                    && let Some(tr) = tcx.trait_of_assoc(def)
                    && (Some(tr) == tcx.lang_items().index_trait() || Some(tr) == tcx.lang_items().index_mut_trait())
                    && let args = ck.node_args(e.hir_id)
                    && args.len() >= 2
                    && let Some(k) = element_index::key(tcx, args.type_at(0), args.type_at(1))
                {
                    println!("explicit\t{k}");
                }
                return None;
            }
            _ => return None,
        };
        let Some(def) = ck.type_dependent_def_id(e.hir_id) else {
            if kind == "bracket" {
                println!("plain\t{start}\t{end}")
            }
            return None;
        };
        let args = ck.node_args(e.hir_id);
        let name = tcx.item_name(def);
        let tr = tcx.trait_of_assoc(def);
        let new = matches!(name.as_str(), "__bald_row_index" | "__bald_row_index_mut");
        let (t, op, valid) = if new {
            let op = name.as_str().strip_prefix("__bald_row_")?;
            let imp = tcx.inherent_impl_of_assoc(def)?;
            let t = tcx.type_of(imp).instantiate(tcx, args).skip_norm_wip();
            (t, op, ty::InstanceKind::Item(def).requires_caller_location(tcx))
        } else if tr.is_some() && (tr == tcx.lang_items().index_trait() || tr == tcx.lang_items().index_mut_trait()) {
            let t = args.type_at(0);
            let valid = input.is_some_and(|i| ck.expr_ty_adjusted(i) == args.type_at(1));
            (t, name.as_str(), valid)
        } else {
            return None;
        };
        let k =
            if matches!(t.kind(), ty::Slice(_)) { element_index::key(tcx, t, args.type_at(1)) } else { key(tcx, t) };
        if let Some(k) = k {
            if kind == "bracket"
                && let Some(call) = invocation(tcx, e.span)
            {
                println!("expanded-bracket\t{k}\t{call}");
            }
            let valid = valid
                && ck.expr_ty(base).peel_refs() == t
                && !base.span.from_expansion()
                && (!matches!(t.kind(), ty::Slice(_))
                    || matches!(ck.expr_ty(base).kind(),ty::Ref(_,target,_) if *target==t));
            let value = tcx.value_path_str_with_args(def, args);
            let selector = input.map(|i| ck.expr_ty_adjusted(i).to_string()).unwrap_or_default();
            println!("call\t{k}\t{op}\t{kind}\t{valid}\t{start}\t{end}\t{t}\t{selector}\t{value}");
            if new {
                println!("accessor\t{k}\t{:?}", tcx.def_path_hash(def));
            }
        } else if kind == "bracket" {
            println!("plain\t{start}\t{end}")
        }
        Some(())
    }
}
impl<'tcx> Visitor<'tcx> for Uses<'tcx> {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        self.expression(e);
        intravisit::walk_expr(self, e);
    }
}

impl Callbacks for Inspect {
    fn after_expansion<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let krate = tcx.resolver_for_lowering().1.borrow();
        let mut visitor = Expansions(tcx);
        for item in &krate.items {
            ast_visit::Visitor::visit_item(&mut visitor, item);
        }
        Compilation::Continue
    }

    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        tcx.hir_visit_all_item_likes_in_crate(&mut SliceBounds(tcx));
        for item in tcx.hir_free_items() {
            let def = item.owner_id.to_def_id();
            if matches!(tcx.def_kind(def), DefKind::Impl { of_trait: true }) {
                declaration(tcx, def);
                ty::print::with_no_trimmed_paths!(ty::print::with_no_visible_paths!(impl_identity(tcx, def)));
            }
        }
        ty::print::with_no_trimmed_paths!(ty::print::with_no_visible_paths!({
            for owner in tcx.hir_body_owners() {
                let mut v = Uses { tcx, ck: tcx.typeck(owner) };
                v.visit_body(tcx.hir_body_owned_by(owner));
            }
        }));
        QualifiedMir::write(tcx, true, false)
    }
}
