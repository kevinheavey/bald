//! Keep the length on non-null slice pointers. Recognize the standard
//! type through aliases of the import and the actual resolved methods.
//! Only shorten a raw pointer on an immediate cast to a sized pointee.
use super::{DefKind, ExprKind, Res, TyCtxt, TypeckResults, box_slice, hir, intravisit, location, ty};
use hir::def_id::DefId;
use rustc_span::{Span, sym};

fn non_null(tcx: TyCtxt<'_>, d: DefId) -> bool {
    tcx.get_diagnostic_item(sym::From).is_some_and(|id| id.krate == d.krate)
        && tcx.item_name(d).as_str() == "NonNull"
        && tcx.item_name(tcx.parent(d)) == sym::non_null
}

fn element<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Option<ty::Ty<'tcx>> {
    let ty::Adt(def, args) = *t.kind() else {
        return None;
    };
    if !non_null(tcx, def.did()) || args.len() != 1 {
        return None;
    }
    let ty::Slice(elem) = *args.type_at(0).kind() else {
        return None;
    };
    Some(elem)
}

fn support(tcx: TyCtxt<'_>, d: DefId) -> bool {
    !d.is_local() && tcx.crate_name(d.krate).as_str() == "rt_slice_ptr" && tcx.parent(d).is_crate_root()
}

fn site(tcx: TyCtxt<'_>, after: bool, name: &str, span: Span, info: &str) {
    let tag = if after { "slice_ptr_result" } else { "slice_ptr_edit" };
    println!("{tag}\t{name}\t{}\t{}\t{info}", location(tcx, span), location(tcx, span.shrink_to_hi()));
}

struct Types<'tcx>(TyCtxt<'tcx>);
impl<'tcx> intravisit::Visitor<'tcx> for Types<'tcx> {
    type NestedFilter = rustc_middle::hir::nested_filter::All;
    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.0
    }
    fn visit_ty(&mut self, t: &'tcx hir::Ty<'tcx, hir::AmbigArg>) {
        if let hir::TyKind::Path(hir::QPath::Resolved(None, path)) = t.kind
            && let Res::Def(kind @ (DefKind::Struct | DefKind::TyAlias), d) = path.res
            && let Some(args) = path.segments.last().and_then(|s| s.args)
            && let [hir::GenericArg::Type(arg)] = args.args
        {
            if kind == DefKind::Struct && non_null(self.0, d) && matches!(arg.kind, hir::TyKind::Slice(_)) {
                site(self.0, false, "type", t.span, "-");
            } else if kind == DefKind::TyAlias && support(self.0, d) && self.0.item_name(d).as_str() == "Slice" {
                site(self.0, true, "type", t.span, "-");
            }
        }
        intravisit::walk_ty(self, t);
    }
}

pub fn types(tcx: TyCtxt<'_>) {
    tcx.hir_walk_toplevel_module(&mut Types(tcx));
    super::inspect_foreign(tcx, "slice_ptr_foreign", "slice_ptr_maybe_foreign", |t| element(tcx, t).is_some());
}

pub(super) fn inherent(tcx: TyCtxt<'_>, method: DefId) -> bool {
    let Some((imp, DefKind::Impl { of_trait: false })) = tcx.assoc_parent(method) else {
        return false;
    };
    let ty::Adt(def, _) = *tcx.type_of(imp).instantiate_identity().skip_norm_wip().kind() else {
        return false;
    };
    def.did().krate == method.krate && non_null(tcx, def.did())
}

// A raw slice pointer has an observable length, even with no dereference.
// Keep the parent cast intact, including its original destination type.
fn cast<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) -> Option<ty::Ty<'tcx>> {
    let hir::Node::Expr(parent) = tcx.parent_hir_node(e.hir_id) else {
        return None;
    };
    if parent.span.from_expansion() || !ck.expr_adjustments(e).is_empty() {
        return None;
    }
    match parent.kind {
        ExprKind::MethodCall(seg, recv, [], _) if recv.hir_id == e.hir_id && seg.ident.name.as_str() == "cast" => {
            let id = ck.type_dependent_def_id(parent.hir_id)?;
            if id.krate != tcx.get_diagnostic_item(sym::From)?.krate
                || tcx.item_name(id).as_str() != "cast"
                || !matches!(tcx.assoc_parent(id), Some((_, DefKind::Impl { of_trait: false })))
            {
                return None;
            }
        }
        ExprKind::Cast(recv, _) if recv.hir_id == e.hir_id => {}
        _ => return None,
    }
    let out = ck.expr_ty(parent);
    let ty::RawPtr(target, _) = *out.kind() else {
        return None;
    };
    let env = ty::TypingEnv::post_analysis(tcx, e.hir_id.owner.def_id);
    target.is_sized(tcx, env).then_some(out)
}

fn projection<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
    input: &'tcx hir::Expr<'tcx>,
    after: bool,
) -> Option<()> {
    let elem = element(tcx, ck.expr_ty_adjusted(input))?;
    if let Some(out) = cast(tcx, ck, e)
        && ck.expr_adjustments(input).is_empty()
        && !input.span.from_expansion()
        && !e.span.from_expansion()
    {
        site(tcx, after, "data", e.span, &format!("{elem:?} -> {out:?}"));
    } else {
        println!("slice_ptr_block\tunhandled wide pointer projection\t{}", location(tcx, e.span));
    }
    Some(())
}

// Looking only at calls misses e.g. let project = NonNull::as_ptr;
// the call through 'project' is no longer a resolved associated function.
// A constructor can have a thin Self and a wide return type. Conversely
// NonNull::new returns Option<Self> and takes a raw pointer.
fn check_item<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) {
    let ExprKind::Path(ref path) = e.kind else { return };
    let Res::Def(DefKind::AssocFn, id) = ck.qpath_res(path, e.hir_id) else { return };
    if !inherent(tcx, id) {
        return;
    }
    let t = ck.expr_ty(e);
    let ty::FnDef(_, args) = *t.kind() else { return };
    let owner = tcx.type_of(tcx.parent(id)).instantiate(tcx, args.skip_binder()).skip_norm_wip();
    if element(tcx, owner).is_none() && element(tcx, t.fn_sig(tcx).skip_binder().output()).is_none() {
        return;
    }
    let direct = matches!(tcx.parent_hir_node(e.hir_id), hir::Node::Expr(parent)
        if matches!(parent.kind, ExprKind::Call(f, _) if f.hir_id == e.hir_id));
    if !direct {
        println!("slice_ptr_block\tindirect wide pointer operation\t{}", location(tcx, e.span));
    } else if !matches!(
        tcx.item_name(id).as_str(),
        "as_ptr" | "slice_from_raw_parts" | "new_unchecked" | "as_mut" | "as_ref" | "cast" | "len" | "is_empty"
    ) {
        println!("slice_ptr_block\tunhandled wide pointer operation\t{}", location(tcx, e.span));
    }
}

pub fn inspect<'tcx>(tcx: TyCtxt<'tcx>, ck: &TypeckResults<'tcx>, e: &'tcx hir::Expr<'tcx>) -> Option<()> {
    check_item(tcx, ck, e);
    if let ExprKind::MethodCall(seg, recv, _, _) = e.kind
        && element(tcx, ck.expr_ty_adjusted(recv).peel_refs()).is_some()
        && inherent(tcx, ck.type_dependent_def_id(e.hir_id)?)
    {
        match seg.ident.name.as_str() {
            "as_ptr" => return projection(tcx, ck, e, recv, false),
            "len" | "is_empty" | "cast" | "as_ref" | "as_mut" => {}
            other => println!("slice_ptr_block\tunhandled wide pointer method {other}\t{}", location(tcx, e.span)),
        }
    }
    if let ExprKind::Path(_) = e.kind
        && let ty::FnDef(id, args) = *ck.expr_ty(e).kind()
        && id.krate == tcx.get_diagnostic_item(sym::From)?.krate
        && tcx
            .opt_item_name(id)
            .is_some_and(|s| matches!(s.as_str(), "transmute" | "transmute_copy" | "transmute_unchecked"))
        && matches!(
            tcx.def_path(id).to_string_no_crate_verbose().as_str(),
            "::intrinsics::transmute" | "::mem::transmute_copy" | "::intrinsics::transmute_unchecked"
        )
    {
        match super::representation(tcx, args.skip_binder().types(), |ty| element(tcx, ty).is_some()) {
            super::Exposure::Clear => {}
            super::Exposure::Unknown => println!("slice_ptr_maybe_bits\t{}", location(tcx, e.span)),
            super::Exposure::Present => println!("slice_ptr_bits\t{}", location(tcx, e.span)),
        }
    }
    let ExprKind::Call(f, args) = e.kind else {
        return None;
    };
    let ExprKind::Path(ref path) = f.kind else {
        return None;
    };
    let Res::Def(kind @ (DefKind::Fn | DefKind::AssocFn), id) = ck.qpath_res(path, f.hir_id) else {
        return None;
    };
    let name = tcx.item_name(id);
    let after = kind == DefKind::Fn && support(tcx, id);
    if after
        && name.as_str() == "data"
        && let [arg] = args
    {
        return projection(tcx, ck, e, arg, true);
    }
    if kind == DefKind::AssocFn
        && name.as_str() == "as_ptr"
        && inherent(tcx, id)
        && let [arg] = args
        && element(tcx, ck.expr_ty_adjusted(arg)).is_some()
    {
        println!("slice_ptr_block\tqualified wide raw pointer\t{}", location(tcx, e.span));
        return None;
    }
    let elem = element(tcx, ck.expr_ty(e))?;
    let operation = if after {
        match name.as_str() {
            "raw" | "parts" | "shared" | "unique" => name.as_str(),
            _ => return None,
        }
    } else if kind == DefKind::AssocFn && inherent(tcx, id) {
        match (name.as_str(), args) {
            ("slice_from_raw_parts", [_, _]) => "parts",
            ("new_unchecked", [arg])
                if box_slice::raw_parts(tcx, ck, arg).is_some() && ck.expr_adjustments(arg).is_empty() =>
            {
                "raw"
            }
            _ => {
                println!("slice_ptr_block\tunhandled wide pointer constructor\t{}", location(tcx, e.span));
                return None;
            }
        }
    } else if kind == DefKind::AssocFn
        && tcx.trait_of_assoc(id) == Some(tcx.get_diagnostic_item(sym::From)?)
        && name.as_str() == "from"
    {
        let [arg] = args else {
            return None;
        };
        let ty::Ref(_, target, m) = *ck.expr_ty(arg).kind() else {
            return None;
        };
        if !matches!(*target.kind(),ty::Slice(t) if t==elem) || !ck.expr_adjustments(arg).is_empty() {
            return None;
        }
        if m == hir::Mutability::Mut { "unique" } else { "shared" }
    } else {
        return None;
    };
    site(tcx, after, operation, e.span, &format!("{elem:?}"));
    Some(())
}
