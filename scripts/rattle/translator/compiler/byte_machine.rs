//! Join an actual core scalar construction to a transition in its caller.
//! A spelling of char, From, a table or a local function alone is insufficient.
use super::{
    DefKind, ExprKind, LocalDefId, Res, TyCtxt, TypeckResults, Visitor, bindings, hir, intravisit, location, ty,
};
use rustc_span::{def_id::DefId, sym};
use ty::consts::ConstExt;

#[derive(Default)]
struct Sites {
    steps: Vec<(LocalDefId, String)>,
    widen: Vec<String>,
    constants: Vec<(String, String)>,
    views: Vec<String>,
    maxima: Vec<(&'static str, String)>,
}

struct Scan<'tcx> {
    tcx: TyCtxt<'tcx>,
    ck: &'tcx TypeckResults<'tcx>,
    owner: LocalDefId,
    sites: Sites,
}

// cmp::{min,max} and Ord::{min,max} pick the same usize (and use
// the same tie rule). The primitive methods have the stronger numeric
// contracts in the dialect. Observe unadjusted operands, the result and
// the defining item before and after the change, also in nested bodies.
fn extremum<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<(&'static str, &'static str, rustc_span::Span)> {
    if e.span.from_expansion() {
        return None;
    }
    let word = |a: &hir::Expr<'_>| ck.expr_ty(a) == tcx.types.usize && ck.expr_adjustments(a).is_empty();
    let core = tcx.get_diagnostic_item(sym::From)?.krate;
    // def_path_str can prefer a std re-export when std is linked.
    let in_cmp = |item: DefId| {
        let module = tcx.parent(item);
        item.krate == core
            && !module.is_crate_root()
            && tcx.parent(module).is_crate_root()
            && tcx.def_kind(module) == DefKind::Mod
            && tcx.item_name(module).as_str() == "cmp"
    };
    let (d, mode, at) = match e.kind {
        ExprKind::Call(f, [a, b]) if word(a) && word(b) && word(e) => {
            let ty::FnDef(d, _) = *ck.expr_ty(f).kind() else { return None };
            if tcx.def_kind(d) != DefKind::Fn || !in_cmp(d) {
                return None;
            }
            (d, "free", f.span)
        }
        ExprKind::MethodCall(segment, a, [b], _) if word(a) && word(b) && word(e) => {
            let d = ck.type_dependent_def_id(e.hir_id)?;
            let tr = tcx.trait_of_assoc(d)?;
            if !in_cmp(tr) || tcx.item_name(tr).as_str() != "Ord" {
                return None;
            }
            (d, "member", segment.ident.span)
        }
        _ => return None,
    };
    let name = match tcx.item_name(d).as_str() {
        "min" => "min",
        "max" => "max",
        _ => return None,
    };
    (!at.from_expansion()).then_some((name, mode, at))
}

impl<'tcx> Scan<'tcx> {
    fn in_body(tcx: TyCtxt<'tcx>, owner: LocalDefId) -> Sites {
        let mut v = Self { tcx, owner, ck: tcx.typeck(owner), sites: Sites::default() };
        v.visit_body(tcx.hir_body_owned_by(owner));
        v.sites
    }

    fn width(&mut self, e: &'tcx hir::Expr<'tcx>) -> Option<()> {
        if e.span.from_expansion() {
            return None;
        }
        let Self { tcx, ck, sites, .. } = self;
        if let ExprKind::MethodCall(segment, _, [], _) = e.kind
            && segment.ident.name.as_str() == "as_ref"
        {
            let method = ck.type_dependent_def_id(e.hir_id)?;
            if tcx.is_diagnostic_item(sym::AsRef, tcx.trait_of_assoc(method)?)
                && matches!(*ck.expr_ty(e).kind(), ty::Ref(_, t, hir::Mutability::Not)
                    if t == ty::Ty::new_slice(*tcx, tcx.types.u8))
            {
                sites.views.push(location(*tcx, segment.ident.span));
            }
            return None;
        }
        if let Some(("max", mode, at)) = extremum(*tcx, ck, e) {
            sites.maxima.push((mode, location(*tcx, at)));
        }
        Some(())
    }

    fn site(&mut self, e: &'tcx hir::Expr<'tcx>) -> Option<()> {
        let Self { tcx, ck, owner, sites } = self;
        if e.span.from_expansion() {
            return None;
        }
        if let ExprKind::Path(q) = &e.kind
            && let Res::Def(DefKind::Const, d) = ck.qpath_res(q, e.hir_id)
            && d.is_local()
            && tcx.parent(d) == tcx.parent(owner.to_def_id())
        {
            sites.constants.push((location(*tcx, e.span), location(*tcx, tcx.def_ident_span(d)?)));
        }
        let ExprKind::Call(f, args) = e.kind else { return None };
        let ty::FnDef(d, _) = *ck.expr_ty(f).kind() else { return None };
        if !matches!(f.kind, ExprKind::Path(_)) || f.span.from_expansion() {
            return None;
        }
        if let [byte] = args
            && tcx.def_kind(d) == DefKind::AssocFn
            && tcx.trait_of_assoc(d)? == tcx.get_diagnostic_item(sym::From)?
            && tcx.item_name(d).as_str() == "from"
            && ck.expr_ty(byte) == tcx.types.u8
            && ck.expr_ty(e) == tcx.types.u32
            && ck.expr_adjustments(byte).is_empty()
            && ck.expr_adjustments(e).is_empty()
        {
            sites.widen.push(location(*tcx, f.span));
        }
        if args.len() != 3
            || !d.is_local()
            || tcx.def_kind(d) != DefKind::Fn
            || tcx.parent(d) != tcx.parent(owner.to_def_id())
            || tcx.generics_of(d).count() != 0
            || tcx.is_foreign_item(d)
        {
            return None;
        }
        let sig = tcx.fn_sig(d).instantiate_identity().skip_norm_wip().skip_binder();
        let [s, x, b] = sig.inputs() else { return None };
        if matches!(s.kind(), ty::Ref(_, a, hir::Mutability::Mut) if *a == tcx.types.usize)
            && matches!(x.kind(), ty::Ref(_, a, hir::Mutability::Mut) if *a == tcx.types.u32)
            && *b == tcx.types.u8
            && sig.output().is_unit()
            && sig.safety().is_safe()
            && sig.abi() == rustc_abi::ExternAbi::Rust
        {
            sites.steps.push((d.as_local()?, location(*tcx, f.span)));
        }
        Some(())
    }
}

impl<'tcx> Visitor<'tcx> for Scan<'tcx> {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        self.width(e);
        self.site(e);
        intravisit::walk_expr(self, e);
    }
}

pub(super) fn inspect<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<()> {
    conversion(tcx, owner, ck, e);
    transfer(tcx, owner, ck, e);
    unique(tcx, owner, ck, e);
    gap::inspect(tcx, owner, ck, e);
    retained(tcx, owner, ck, e);
    validator(tcx, owner, ck, e);
    if matches!(e.kind, ExprKind::Index(..) | ExprKind::MethodCall(..)) {
        return lookup(tcx, owner, ck, e);
    }
    cursor(tcx, owner, ck, e);
    let ExprKind::Call(f, [arg]) = e.kind else { return None };
    if ck.expr_ty(e) != tcx.types.char
        || ck.expr_ty(arg) != tcx.types.u32
        || e.span.from_expansion()
        || f.span.from_expansion()
        || tcx.def_kind(owner) != DefKind::Fn
    {
        return None;
    }
    let ty::FnDef(d, _) = *ck.expr_ty(f).kind() else { return None };
    // A char import can resolve to the core module's free function,
    // or to the primitive's inherent method.
    if d.krate != tcx.get_diagnostic_item(sym::From)?.krate
        || match tcx.def_kind(d) {
            DefKind::Fn => {
                let parent = tcx.parent(d);
                tcx.item_name(d).as_str() != "from_u32_unchecked"
                    || parent.is_crate_root()
                    || !tcx.parent(parent).is_crate_root()
                    || tcx.def_kind(parent) != DefKind::Mod
                    || tcx.item_name(parent).as_str() != "char"
            }
            DefKind::AssocFn => {
                tcx.item_name(d).as_str() != "from_u32_unchecked"
                    || tcx.type_of(tcx.inherent_impl_of_assoc(d)?).instantiate_identity().skip_norm_wip()
                        != tcx.types.char
            }
            _ => true,
        }
    {
        return None;
    }
    let path = bindings::modules(tcx, owner.to_def_id())?;
    let caller = Scan::in_body(tcx, owner);
    let [(step, call)] = caller.steps.as_slice() else { return None };
    let body = Scan::in_body(tcx, *step);
    let [widen] = body.widen.as_slice() else { return None };
    if let ([view], [(mode, upper)]) = (caller.views.as_slice(), caller.maxima.as_slice()) {
        let constructor = if tcx.def_kind(d) == DefKind::Fn { "free" } else { "member" };
        println!("byte_width\t{}\t{view}\t{upper}\t{mode}\t{constructor}", location(tcx, tcx.def_ident_span(owner)?));
    }
    let mut line = format!(
        "byte_machine\t{path}\t{}\t{}\t{call}\t{}\t{widen}",
        location(tcx, tcx.def_ident_span(owner)?),
        location(tcx, tcx.def_ident_span(*step)?),
        location(tcx, f.span)
    );
    for (site, def) in caller.constants.iter().chain(&body.constants) {
        line.push_str(&format!("\t{site}\t{def}"));
    }
    println!("{line}");
    Some(())
}

// A nested transition may be valid only for states reached by its callers.
// Record the *definitions* of the class and edge tables. Recheck both
// resolutions and the checked and unchecked operation after inlining.
fn lookup<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<()> {
    if e.span.from_expansion() || tcx.def_kind(owner) != DefKind::Fn {
        return None;
    }
    let outer = tcx.parent(owner.to_def_id());
    if tcx.def_kind(outer) != DefKind::Fn {
        return None;
    }
    let (kind, base, index) = match e.kind {
        ExprKind::Index(base, index, _)
            if ck.expr_ty(e) == tcx.types.u8
                && matches!(*ck.expr_ty(base).kind(),ty::Array(item,n) if item==tcx.types.u8 && n.try_to_target_usize(tcx)==Some(256))
                && ck.type_dependent_def_id(e.hir_id).is_none() =>
        {
            ("class", base, index)
        }
        ExprKind::MethodCall(seg, base, [index], _) if seg.ident.name.as_str() == "get_unchecked" => {
            let d = ck.type_dependent_def_id(e.hir_id)?;
            if d.krate != tcx.get_diagnostic_item(sym::From)?.krate
                || !matches!(
                    tcx.type_of(tcx.inherent_impl_of_assoc(d)?).instantiate_identity().skip_norm_wip().kind(),
                    ty::Slice(_)
                )
                || !matches!(*ck.expr_ty(base).kind(), ty::Ref(_,ty,hir::Mutability::Not) if ty==ty::Ty::new_slice(tcx,tcx.types.u8))
                || !matches!(*ck.expr_ty(e).kind(), ty::Ref(_,ty,hir::Mutability::Not) if ty==tcx.types.u8)
            {
                return None;
            }
            ("edge", base, index)
        }
        _ => return None,
    };
    let ExprKind::Path(q) = &base.kind else { return None };
    let Res::Def(DefKind::Const, table) = ck.qpath_res(q, base.hir_id) else { return None };
    if !table.is_local()
        || ck.expr_ty(index) != tcx.types.usize
        || !ck.expr_adjustments(index).is_empty()
        || base.span.from_expansion()
    {
        return None;
    }
    let module = tcx.parent(outer);
    let record = if tcx.parent(table) == module {
        "byte_lookup"
    } else if tcx.def_kind(module) == DefKind::Mod && !module.is_crate_root() && tcx.parent(module) == tcx.parent(table)
    {
        "byte_lookup_import"
    } else {
        return None;
    };
    println!(
        "{record}\t{kind}\t{}\t{}\t{}\t{}",
        location(tcx, tcx.def_ident_span(outer)?),
        location(tcx, tcx.def_ident_span(owner)?),
        location(tcx, base.span),
        location(tcx, tcx.def_ident_span(table)?)
    );
    Some(())
}

// The two iterator methods may look like a byte reader but belong to a
// different trait, view an unrelated field, or call a nested namesake.
// Report all three actual callees, including the optimized prefix scan.
fn cursor<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<()> {
    let ExprKind::Call(f, [arg]) = e.kind else { return None };
    let ExprKind::Field(_, field) = arg.kind else { return None };
    if e.span.from_expansion()
        || f.span.from_expansion()
        || arg.span.from_expansion()
        || tcx.def_kind(owner) != DefKind::AssocFn
        || !matches!(*ck.expr_ty(arg).kind(), ty::Ref(_, t, hir::Mutability::Not) if t==ty::Ty::new_slice(tcx,tcx.types.u8))
    {
        return None;
    }
    let (imp, DefKind::Impl { of_trait: true }) = tcx.assoc_parent(owner.to_def_id())? else { return None };
    let tr = tcx.impl_trait_ref(imp).skip_binder();
    if tr.def_id != tcx.lang_items().iterator_trait()? {
        return None;
    }
    let ty::Adt(adt, _) = *tr.self_ty().kind() else { return None };
    let ty::FnDef(d, _) = *ck.expr_ty(f).kind() else { return None };
    if !adt.is_struct()
        || !adt.did().is_local()
        || !d.is_local()
        || tcx.def_kind(d) != DefKind::Fn
        || adt.non_enum_variant().fields.len() != 1
        || adt.has_dtor(tcx)
    {
        return None;
    }
    let method = tcx.item_name(owner.to_def_id());
    let kind = match *ck.expr_ty(e).kind() {
        ty::Tuple(fields) if fields.len() == 2 && fields[1] == tcx.types.usize => {
            if method.as_str() == "next" && fields[0] == tcx.types.char {
                "item"
            } else if method.as_str() == "count"
                && let ty::Adt(choice, args) = *fields[0].kind()
                && tcx.is_diagnostic_item(sym::Option, choice.did())
                && args.type_at(0) == tcx.types.char
            {
                "single"
            } else {
                return None;
            }
        }
        _ if method.as_str() == "count" && ck.expr_ty(e) == tcx.types.usize => "prefix",
        _ => return None,
    };
    println!(
        "byte_cursor\t{kind}\t{}\t{}\t{}\t{}\t{}\t{field}",
        location(tcx, tcx.def_ident_span(owner)?),
        location(tcx, f.span),
        location(tcx, tcx.def_ident_span(d)?),
        tcx.def_path_str(d),
        tcx.def_path_str(adt.did())
    );
    Some(())
}

// A default method may validate one borrow and later construct a string
// from a second one. It is unsound to merge arbitrary trait calls. Look
// through the *selected* local supertraits for a seal whose only positive
// implementations are byte slices and byte arrays.
fn only_bytes(tcx: TyCtxt<'_>, id: DefId) -> bool {
    id.is_local()
        && tcx.impl_polarity(id) == ty::ImplPolarity::Positive
        && matches!(*tcx.impl_trait_ref(id).skip_binder().self_ty().kind(),
        ty::Slice(el) | ty::Array(el, _) if el == tcx.types.u8)
}

fn pure_projection(tcx: TyCtxt<'_>, method: DefId) -> Option<DefId> {
    let tr = tcx.trait_of_assoc(method)?;
    if !tr.is_local() || tcx.generics_of(tr).count() != 1 {
        return None;
    }
    let vis = tcx.effective_visibilities(());
    let seal = ty::elaborate::supertrait_def_ids(tcx, tr).find(|&id| {
        id.is_local()
            && id != tr
            && !tcx.trait_is_auto(id)
            && !vis.is_exported(id.expect_local())
            && tcx.generics_of(id).count() == 1
            && tcx.all_impls(id).next().is_some()
            && tcx.all_impls(id).all(|imp| only_bytes(tcx, imp))
    })?;
    if tcx.all_impls(tr).next().is_none() {
        return None;
    }
    for imp in tcx.all_impls(tr) {
        if !only_bytes(tcx, imp) {
            return None;
        }
        let item = tcx
            .associated_items(imp)
            .in_definition_order()
            .find(|m| m.trait_item_def_id() == Some(method))?
            .def_id
            .as_local()?;
        let body = tcx.hir_maybe_body_owned_by(item)?;
        let [receiver] = body.params else { return None };
        let hir::PatKind::Binding(hir::BindingMode::NONE, id, _, None) = receiver.pat.kind else { return None };
        let ExprKind::Block(block, None) = body.value.kind else { return None };
        let last = block.expr?;
        let ExprKind::Path(ref q) = last.kind else { return None };
        let ck = tcx.typeck(item);
        if !block.stmts.is_empty()
            || body.value.span.from_expansion()
            || last.span.from_expansion()
            || ck.qpath_res(q, last.hir_id) != Res::Local(id)
            || !matches!(*ck.expr_ty(last).kind(),ty::Ref(_,ty,hir::Mutability::Not)
                  if ty==tcx.impl_trait_ref(imp).skip_binder().self_ty())
        {
            return None;
        }
    }
    Some(seal)
}

fn conversion<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<()> {
    if e.span.from_expansion() {
        return None;
    }
    let mut member = owner.to_def_id();
    if tcx.def_kind(member) == DefKind::Closure {
        member = tcx.parent(member)
    }
    if tcx.def_kind(member) != DefKind::AssocFn {
        return None;
    }
    let shared = |t| matches!(*ck.expr_ty(e).kind(),ty::Ref(_,to,hir::Mutability::Not) if to==t);
    let (kind, site, target, context) = match e.kind {
        ExprKind::MethodCall(seg, recv, [], _) if !seg.ident.span.from_expansion() => {
            let d = ck.type_dependent_def_id(e.hir_id)?;
            if !d.is_local() {
                return None;
            }
            if shared(ty::Ty::new_slice(tcx, tcx.types.u8)) {
                let seal = pure_projection(tcx, d)?;
                let body = tcx.hir_maybe_body_owned_by(member.as_local()?)?;
                let hir::PatKind::Binding(hir::BindingMode::NONE, var, _, None) = body.params.first()?.pat.kind else {
                    return None;
                };
                let ExprKind::Path(ref q) = recv.kind else { return None };
                if ck.qpath_res(q, recv.hir_id) != Res::Local(var) || recv.span.from_expansion() {
                    return None;
                }
                ("identity", seg.ident.span, d, tcx.def_path_str(seal))
            } else if ck.expr_ty(e) == tcx.types.usize {
                let ty::Adt(adt, _) = *ck.expr_ty(recv).peel_refs().kind() else { return None };
                if !adt.did().is_local() || tcx.inherent_impl_of_assoc(d).is_none() {
                    return None;
                }
                ("position", seg.ident.span, d, tcx.def_path_str(adt.did()))
            } else {
                return None;
            }
        }
        ExprKind::Call(f, [bytes]) if shared(tcx.types.str_) && !f.span.from_expansion() => {
            let ty::FnDef(d, _) = *ck.expr_ty(f).kind() else { return None };
            if d.krate != tcx.get_diagnostic_item(sym::From)?.krate
                || tcx.def_kind(d) != DefKind::Fn
                || tcx.item_name(d).as_str() != "from_utf8_unchecked"
                || !matches!(*ck.expr_ty_adjusted(bytes).kind(),ty::Ref(_,ty,hir::Mutability::Not) if ty==ty::Ty::new_slice(tcx,tcx.types.u8))
            {
                return None;
            }
            ("cast", f.span, d, "core".to_owned())
        }
        _ => return None,
    };
    let (parent, where_) = tcx.assoc_parent(member)?;
    let path = bindings::modules(tcx, parent)?;
    let hidden = if where_ == DefKind::Trait && kind == "cast" { hidden_values(tcx, parent) } else { String::new() };
    let def = if target.is_local() { location(tcx, tcx.def_ident_span(target)?) } else { "-".to_owned() };
    println!(
        "byte_conversion\t{kind}\t{path}\t{}\t{}\t{def}\t{}\t{context}\t{hidden}",
        location(tcx, tcx.def_ident_span(member)?),
        location(tcx, site),
        tcx.def_path_str(target)
    );
    Some(())
}

// A default body can use hidden representations abstracted by the trait,
// including methods outside that body. Keep the selected signature types
// distinct from homonyms brought into scope from the local crate.
fn hidden_values(tcx: TyCtxt<'_>, tr: DefId) -> String {
    let mut found = std::collections::BTreeSet::new();
    let mut visited = std::collections::HashSet::new();
    let mut work = Vec::new();
    for a in tcx.associated_items(tr).in_definition_order() {
        if tcx.def_kind(a.def_id) == DefKind::AssocFn {
            let sig = tcx.fn_sig(a.def_id).instantiate_identity().skip_norm_wip().skip_binder();
            work.extend(sig.inputs().iter().copied().chain(std::iter::once(sig.output())));
        }
    }
    let path = |d: DefId| format!("{}{}", tcx.crate_name(d.krate), tcx.def_path(d).to_string_no_crate_verbose());
    while let Some(t) = work.pop() {
        for item in t.walk().filter_map(|a| a.as_type()) {
            let ty::Adt(adt, args) = *item.kind() else { continue };
            let id = adt.did();
            if adt.is_box() && matches!(args.type_at(0).kind(), ty::Slice(_)) {
                found.insert("boxed");
            }
            if tcx.is_diagnostic_item(sym::Cow, id) {
                // The Rust Cow only names its borrowed type. Rattle's
                // value includes that type's selected owned representation.
                match args.type_at(1).kind() {
                    ty::Str => {
                        found.insert("string");
                    }
                    ty::Adt(os, _) if path(os.did()) == "std::ffi::os_str::OsStr" => {
                        found.insert("os");
                    }
                    _ => {}
                }
            }
            match path(id).as_str() {
                "alloc::vec::drain::Drain" => {
                    found.insert("gap");
                }
                "alloc::string::String" => {
                    found.insert("string");
                }
                "std::ffi::os_str::OsString" => {
                    found.insert("os");
                }
                _ if !matches!(tcx.crate_name(id.krate).as_str(), "std" | "alloc" | "core") && visited.insert(id) => {
                    // Nested public results can themselves own a slice.
                    // Traverse each field declaration at most once.
                    work.extend(adt.all_fields().map(|f| f.ty(tcx, args).skip_norm_wip()));
                }
                _ => {}
            }
        }
    }
    found.into_iter().collect::<Vec<_>>().join(",")
}

// Check the Result error type on the public validator, as well as the
// resolved calls made by nested functions. This is also run on the Rust
// projection of the final dialect module.
fn validator<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<()> {
    let f = match e.kind {
        ExprKind::Call(f, _) if !f.span.from_expansion() => Some(f),
        ExprKind::MethodCall(seg, _, [_], _) if matches!(seg.ident.name.as_str(), "min" | "max") => None,
        _ => return None,
    };
    if e.span.from_expansion() || tcx.def_kind(owner) != DefKind::Fn {
        return None;
    }
    let parent = tcx.parent(owner.to_def_id());
    if tcx.def_kind(parent) != DefKind::Fn {
        return None;
    }
    let sig = tcx.fn_sig(parent).instantiate_identity().skip_norm_wip().skip_binder();
    if !matches!(sig.inputs(),[arg] if matches!(*arg.kind(),ty::Ref(_,t,hir::Mutability::Not) if t==ty::Ty::new_slice(tcx,tcx.types.u8)))
    {
        return None;
    }
    let ty::Adt(result, args) = *sig.output().kind() else { return None };
    if !tcx.is_diagnostic_item(sym::Result, result.did()) || !args.type_at(0).is_unit() {
        return None;
    }
    let ty::Adt(err, _) = *args.type_at(1).kind() else { return None };
    if !err.did().is_local() || !err.is_struct() {
        return None;
    }
    let (target, path, at) = if let Some((name, mode, at)) = extremum(tcx, ck, e) {
        let scope = if mode == "member" { "Ord::" } else { "" };
        ("-".to_owned(), format!("core::cmp::{scope}{name}::<usize>"), at)
    } else {
        let f = f?;
        let ty::FnDef(d, _) = *ck.expr_ty(f).kind() else { return None };
        if !d.is_local() || tcx.def_kind(d) != DefKind::Fn {
            return None;
        }
        (location(tcx, tcx.def_ident_span(d)?), tcx.def_path_str(d), f.span)
    };
    println!(
        "byte_validator\t{}\t{}\t{}\t{}\t{target}\t{path}",
        location(tcx, tcx.def_ident_span(parent)?),
        location(tcx, tcx.def_ident_span(owner)?),
        location(tcx, tcx.def_ident_span(err.did())?),
        location(tcx, at)
    );
    Some(())
}

// A by-value extension can inherit the exact contents of its receiver
// only if every implementation has that storage. Require a local seal
// that admits just the actual global-allocator Vec<u8>, including in the
// test configuration. The translation also checks the accessor bodies.
fn one_vector(tcx: TyCtxt<'_>, tr: DefId) -> Option<DefId> {
    if !tr.is_local() || tcx.generics_of(tr).count() != 1 || tcx.trait_is_auto(tr) {
        return None;
    }
    let mut impls = tcx.all_impls(tr);
    let imp = impls.next()?;
    if !imp.is_local() || impls.next().is_some() || tcx.impl_polarity(imp) != ty::ImplPolarity::Positive {
        return None;
    }
    let receiver = tcx.impl_trait_ref(imp).skip_binder().self_ty();
    (super::join::vector(tcx, receiver) == Some(tcx.types.u8)).then_some(imp)
}

// The source pass checks the order of the two copies and every operand.
// Establish independently that all of the methods used to derive those
// operands really are the standard ones or the sealed trait's own views.
mod gap {
    use super::super::join::vector;
    use super::{
        DefId, DefKind, ExprKind, LocalDefId, TyCtxt, TypeckResults, Visitor, hir, intravisit, location, sym, ty,
    };

    struct Operations<'a, 'tcx> {
        tcx: TyCtxt<'tcx>,
        ck: &'a TypeckResults<'tcx>,
        tr: DefId,
        access: [Option<DefId>; 2],
        copies: [Option<rustc_span::Span>; 2],
        valid: bool,
    }

    impl<'tcx> Operations<'_, 'tcx> {
        fn record(&mut self, e: &'tcx hir::Expr<'tcx>) -> Option<()> {
            let Self { tcx, ck, tr, access, copies, .. } = self;
            let bytes = ty::Ty::new_slice(*tcx, tcx.types.u8);
            let raw = |expr| matches!(*ck.expr_ty(expr).kind(), ty::RawPtr(t, _) if t == tcx.types.u8);
            match e.kind {
                ExprKind::Call(f, [source, dest, count]) if !f.span.from_expansion() => {
                    let ty::FnDef(d, args) = *ck.expr_ty(f).kind() else { return None };
                    let which = [sym::ptr_copy, sym::ptr_copy_nonoverlapping]
                        .iter()
                        .position(|key| tcx.is_diagnostic_item(*key, d))?;
                    (args.skip_binder().type_at(0) == tcx.types.u8
                        && raw(source)
                        && raw(dest)
                        && ck.expr_ty(count) == tcx.types.usize
                        && copies[which].replace(f.span).is_none())
                    .then_some(())
                }
                ExprKind::Call(..) => None,
                ExprKind::MethodCall(seg, recv, _, _) => {
                    let d = ck.type_dependent_def_id(e.hir_id)?;
                    if seg.ident.span.from_expansion() || seg.ident.name != tcx.item_name(d) {
                        return None;
                    }
                    if let Some(parent) = tcx.trait_of_assoc(d) {
                        let ty::Ref(_, output, access_kind) = *ck.expr_ty(e).kind() else { return None };
                        if tcx.is_diagnostic_item(sym::AsRef, parent) {
                            return (access_kind == hir::Mutability::Not && output == bytes).then_some(());
                        }
                        let slot = &mut access[usize::from(access_kind.is_mut())];
                        return (parent == *tr
                            && vector(*tcx, output) == Some(tcx.types.u8)
                            && slot.replace(d).is_none_or(|id| id == d))
                        .then_some(());
                    }
                    let imp = tcx.inherent_impl_of_assoc(d)?;
                    let inner = ck.expr_ty(recv).peel_refs();
                    let name = seg.ident.name.as_str();
                    if let ty::Adt(adt, _) = *inner.kind()
                        && vector(*tcx, inner) == Some(tcx.types.u8)
                    {
                        return (tcx.inherent_impls(adt.did()).contains(&imp)
                            && matches!(name, "len" | "reserve" | "as_ptr" | "as_mut_ptr" | "set_len"))
                        .then_some(());
                    }
                    (d.krate == tcx.get_diagnostic_item(sym::From)?.krate
                        && ((inner == bytes && matches!(name, "len" | "as_ptr")) || (raw(recv) && name == "add")))
                        .then_some(())
                }
                _ => Some(()),
            }
        }
    }

    impl<'tcx> Visitor<'tcx> for Operations<'_, 'tcx> {
        fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
            if !e.span.from_expansion() {
                if self.record(e).is_none() {
                    self.valid = false;
                }
                intravisit::walk_expr(self, e);
            }
        }
    }

    pub(super) fn inspect<'tcx>(
        tcx: TyCtxt<'tcx>,
        owner: LocalDefId,
        ck: &TypeckResults<'tcx>,
        e: &'tcx hir::Expr<'tcx>,
    ) -> Option<()> {
        let ExprKind::Call(f, [_, _, _]) = e.kind else { return None };
        if e.span.from_expansion() || tcx.def_kind(owner) != DefKind::AssocFn {
            return None;
        }
        let ty::FnDef(d, _) = *ck.expr_ty(f).kind() else { return None };
        if !tcx.is_diagnostic_item(sym::ptr_copy_nonoverlapping, d) {
            return None;
        }
        let member = owner.to_def_id();
        let (tr, DefKind::Trait) = tcx.assoc_parent(member)? else { return None };
        let body = tcx.hir_maybe_body_owned_by(owner)?;
        let [_, at, _] = body.params else { return None };
        let ExprKind::Block(b, None) = body.value.kind else { return None };
        let [_, _, guard, _] = b.stmts else { return None };
        let hir::StmtKind::Semi(check) = guard.kind else { return None };
        let origin = check.span.ctxt().outer_expn_data();
        if ck.node_type(at.pat.hir_id) != tcx.types.usize
            || !tcx.is_diagnostic_item(sym::assert_macro, origin.macro_def_id?)
            || origin.call_site.from_expansion()
            || body.value.span.from_expansion()
            || b.expr.is_none()
        {
            return None;
        }
        let mut ops = Operations { tcx, ck, tr, access: [None; 2], copies: [None; 2], valid: true };
        ops.visit_body(body);
        if !ops.valid {
            return None;
        }
        let loc = |id: DefId| Some(location(tcx, tcx.def_ident_span(id)?));
        println!(
            "byte_gap\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            loc(tr)?,
            loc(member)?,
            loc(ops.access[0]?)?,
            loc(ops.access[1]?)?,
            location(tcx, origin.call_site),
            location(tcx, ops.copies[0]?),
            location(tcx, ops.copies[1]?)
        );
        Some(())
    }
}

// Identify an actual mutable self projection and calls through it.
// Standard Vec methods can be shadowed by a trait on the reference
// itself. Require the inherent method and the global allocator.
fn unique<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<()> {
    if e.span.from_expansion()
        || !matches!(e.kind, ExprKind::Path(_) | ExprKind::MethodCall(..))
        || tcx.def_kind(owner) != DefKind::AssocFn
    {
        return None;
    }
    let member = owner.to_def_id();
    let (parent, kind) = tcx.assoc_parent(member)?;
    let vector = |t| super::join::vector(tcx, t) == Some(tcx.types.u8);
    let (action, tr, item, site) = match (kind, e.kind) {
        (DefKind::Impl { of_trait: true }, ExprKind::Path(ref q)) => {
            let ty::Ref(_, referent, hir::Mutability::Mut) = *ck.expr_ty(e).kind() else { return None };
            let receiver = tcx.impl_trait_ref(parent).skip_binder().self_ty();
            let role = if receiver == ty::Ty::new_slice(tcx, tcx.types.u8) {
                "slice"
            } else if vector(receiver) {
                "vector"
            } else {
                return None;
            };
            let body = tcx.hir_maybe_body_owned_by(owner)?;
            let [arg] = body.params else { return None };
            let hir::PatKind::Binding(hir::BindingMode::NONE, id, _, None) = arg.pat.kind else { return None };
            if referent != receiver
                || ck.qpath_res(q, e.hir_id) != Res::Local(id)
                || !matches!(*ck.expr_ty(body.value).kind(),ty::Ref(_,t,hir::Mutability::Mut) if t==receiver)
            {
                return None;
            }
            let decl = tcx.associated_item(member).trait_item_def_id()?;
            (role, tcx.trait_of_assoc(decl)?, decl, e.span)
        }
        (DefKind::Trait, ExprKind::MethodCall(step, view, args, _)) => {
            let ExprKind::MethodCall(_, _, [], _) = view.kind else { return None };
            let ty::Ref(_, output, hir::Mutability::Mut) = *ck.expr_ty(view).kind() else { return None };
            let ty::Adt(adt, _) = *output.kind() else { return None };
            let op = ck.type_dependent_def_id(e.hir_id)?;
            let project = ck.type_dependent_def_id(view.hir_id)?;
            if !vector(output)
                || step.ident.span.from_expansion()
                || view.span.from_expansion()
                || tcx.trait_of_assoc(project)? != parent
                || !tcx.inherent_impls(adt.did()).contains(&tcx.inherent_impl_of_assoc(op)?)
            {
                return None;
            }
            let action = match (tcx.item_name(op).as_str(), args) {
                ("push", [arg]) if ck.expr_ty(arg) == tcx.types.u8 => "push",
                ("pop", []) => "pop",
                _ => return None,
            };
            (action, parent, project, step.ident.span)
        }
        _ => return None,
    };
    if !tr.is_local() {
        return None;
    }
    let loc = |d| Some(location(tcx, tcx.def_ident_span(d)?));
    println!("byte_unique\t{action}\t{}\t{}\t{}\t{}", loc(tr)?, loc(item)?, loc(member)?, location(tcx, site));
    Some(())
}

fn transfer<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<()> {
    if e.span.from_expansion() || tcx.def_kind(owner) != DefKind::AssocFn {
        return None;
    }
    let member = owner.to_def_id();
    let (tr, DefKind::Trait) = tcx.assoc_parent(member)? else { return None };
    let output = ck.expr_ty(e);
    let is_string = owned_text(tcx, output)?;
    let (kind, site, target) = match e.kind {
        ExprKind::Call(f, [arg])
            if is_string
                && !f.span.from_expansion()
                && super::join::vector(tcx, ck.expr_ty(arg)) == Some(tcx.types.u8) =>
        {
            let ty::FnDef(d, _) = *ck.expr_ty(f).kind() else { return None };
            let ty::Adt(s, _) = *output.kind() else { return None };
            if d.krate != s.did().krate
                || tcx.item_name(d).as_str() != "from_utf8_unchecked"
                || tcx.type_of(tcx.inherent_impl_of_assoc(d)?).instantiate_identity().skip_norm_wip() != output
            {
                return None;
            }
            ("cast", f.span, None)
        }
        ExprKind::MethodCall(seg, recv, [], _) if !seg.ident.span.from_expansion() && !recv.span.from_expansion() => {
            let d = ck.type_dependent_def_id(e.hir_id)?;
            if !d.is_local() {
                return None;
            }
            let kind = if tcx.trait_of_assoc(d)? == tr {
                if !matches!(recv.kind,ExprKind::Path(ref q) if matches!(ck.qpath_res(q,recv.hir_id),Res::Local(_))) {
                    return None;
                }
                if is_string {
                    "string"
                } else if super::join::vector(tcx, output) == Some(tcx.types.u8) {
                    "move"
                } else if matches!(*output.kind(),ty::Ref(_,v,hir::Mutability::Not) if super::join::vector(tcx,v)==Some(tcx.types.u8))
                {
                    "borrow"
                } else {
                    return None;
                }
            } else if matches!(*output.kind(),ty::Adt(c,a) if tcx.is_diagnostic_item(sym::Cow,c.did())
                && a.type_at(1)==tcx.types.str_)
                && matches!(*ck.expr_ty(recv).kind(),ty::Ref(_,v,hir::Mutability::Not) if super::join::vector(tcx,v)==Some(tcx.types.u8))
            {
                "lossy"
            } else {
                return None;
            };
            (kind, seg.ident.span, Some(d))
        }
        _ => return None,
    };
    let imp = one_vector(tcx, tr)?;
    let vis = tcx.effective_visibilities(());
    let seal = ty::elaborate::supertrait_def_ids(tcx, tr).find(|&id| {
        id != tr && id.is_local() && !vis.is_exported(id.expect_local()) && one_vector(tcx, id).is_some()
    })?;
    let loc = |d: DefId| Some(location(tcx, tcx.def_ident_span(d)?));
    let peer = if matches!(kind, "move" | "borrow") {
        let method = tcx.associated_items(imp).in_definition_order().find(|m| m.trait_item_def_id() == target)?;
        loc(method.def_id)?
    } else {
        "-".into()
    };
    let def = if let Some(id) = target { loc(id)? } else { "-".into() };
    let hidden = if kind == "cast" { hidden_values(tcx, tr) } else { String::new() };
    println!(
        "byte_transfer\t{kind}\t{}\t{}\t{}\t{}\t{def}\t{peer}\t{}\t{hidden}",
        bindings::modules(tcx, tr)?,
        loc(tr)?,
        loc(member)?,
        location(tcx, site),
        loc(seal)?
    );
    Some(())
}

fn owned_text<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Option<bool> {
    Some(matches!(*t.kind(),ty::Adt(s,_) if s.did().krate==tcx.get_diagnostic_item(sym::Vec)?.krate
            && tcx.def_path(s.did()).to_string_no_crate_verbose()=="::string::String"))
}

// Locate an owned conversion's actual error payload, independently of
// field names, alias spellings and inherent methods on other error types.
// Record the field definitions on both sides of construction/recovery.
fn retained<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<()> {
    if !(matches!(e.kind,ExprKind::Call(_, [a]) if matches!(a.kind,ExprKind::Struct(_, [_, _], hir::StructTailExpr::None)))
        || matches!(e.kind, ExprKind::Field(..)))
        || e.span.from_expansion()
        || tcx.def_kind(owner) != DefKind::AssocFn
    {
        return None;
    }
    let member = owner.to_def_id();
    let sig = tcx.fn_sig(member).instantiate_identity().skip_norm_wip().skip_binder();
    let output = sig.output();
    let (ty, read, site) = match e.kind {
        ExprKind::Call(ctor, [arg]) if !ctor.span.from_expansion() && !arg.span.from_expansion() => {
            let ty::Adt(result, args) = *output.kind() else { return None };
            let ty::FnDef(d, _) = *ck.expr_ty(ctor).kind() else { return None };
            if !tcx.is_diagnostic_item(sym::Result, result.did())
                || tcx.opt_parent(d)? != tcx.lang_items().result_err_variant()?
                || !owned_text(tcx, args.type_at(0))?
                || args.type_at(1) != ck.expr_ty(arg)
                || tcx.trait_of_assoc(member).is_none()
            {
                return None;
            }
            (ck.expr_ty(arg), None, arg.span)
        }
        ExprKind::Field(base, field) if matches!(base.kind, ExprKind::Path(_)) && !field.span.from_expansion() => {
            let imp = tcx.inherent_impl_of_assoc(member)?;
            (tcx.type_of(imp).instantiate_identity().skip_norm_wip(), Some(field.name), e.span)
        }
        _ => return None,
    };
    let ty::Adt(def, args) = *ty.kind() else { return None };
    if !def.is_struct() || !def.did().is_local() || !args.is_empty() || def.has_dtor(tcx) {
        return None;
    }
    let fields = &def.non_enum_variant().fields;
    if fields.len() != 2 {
        return None;
    }
    // Both the original accessor and the projected one must read the
    // actual offset / length on the validator's error type. A local
    // Option or an adjustment to a different result is insufficient.
    if let Some(name) = read
        && matches!(sig.inputs(),[arg] if matches!(*arg.kind(),ty::Ref(_,t,hir::Mutability::Not) if t==ty))
        && ck.expr_adjustments(e).is_empty()
        && output == ck.expr_ty(e)
        && let Some(field) = fields.iter().find(|f| f.name == name)
        && field.ty(tcx, args).skip_norm_wip() == output
    {
        let offset = |t| t == tcx.types.usize;
        let length = |t: ty::Ty<'tcx>| {
            matches!(*t.kind(), ty::Adt(opt, parts)
            if tcx.is_diagnostic_item(sym::Option, opt.did()) && parts.type_at(0) == tcx.types.usize)
        };
        let other = fields.iter().find(|f| f.did != field.did)?.ty(tcx, args).skip_norm_wip();
        let kind = if offset(output) && length(other) {
            Some("position")
        } else if length(output) && offset(other) {
            Some("length")
        } else {
            None
        };
        if let Some(kind) = kind {
            println!(
                "byte_error_field\t{kind}\t{}\t{}\t{}",
                location(tcx, tcx.def_ident_span(member)?),
                location(tcx, site),
                location(tcx, tcx.def_ident_span(def.did())?)
            );
            return Some(());
        }
    }
    let bytes =
        fields.iter().find(|f| super::join::vector(tcx, f.ty(tcx, args).skip_norm_wip()) == Some(tcx.types.u8))?;
    let detail = fields.iter().find(|f| f.did != bytes.did)?;
    let reason = detail.ty(tcx, args).skip_norm_wip();
    let ty::Adt(err, inner) = *reason.kind() else { return None };
    if !err.did().is_local() || !err.is_struct() || !inner.is_empty() {
        return None;
    }
    let kind = match read {
        None => "construct",
        Some(name) if name == bytes.name && super::join::vector(tcx, output) == Some(tcx.types.u8) => "recover",
        Some(name)
            if name == bytes.name
                && matches!(*output.kind(),ty::Ref(_,t,hir::Mutability::Not) if t==ty::Ty::new_slice(tcx,tcx.types.u8)) =>
        {
            "borrow"
        }
        Some(name)
            if name == detail.name && matches!(*output.kind(),ty::Ref(_,t,hir::Mutability::Not) if t==reason) =>
        {
            "reason"
        }
        _ => return None,
    };
    let loc = |d: DefId| Some(location(tcx, tcx.def_ident_span(d)?));
    println!(
        "byte_retained\t{kind}\t{}\t{}\t{}\t{}\t{}\t{}",
        loc(member)?,
        location(tcx, site),
        loc(def.did())?,
        loc(bytes.did)?,
        loc(detail.did)?,
        loc(err.did())?
    );
    Some(())
}
