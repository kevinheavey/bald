//! Public transparent byte slices. Identify the nominal declaration and
//! its uses by resolution, including the impls produced by a macro call.
use super::{
    Callbacks, Compilation, Compiler, DefKind, ExprKind, Res, TyCtxt, hir, intravisit, location, slice_owner, ty,
};
use hir::def_id::DefId;

pub struct Inspect(pub String);

fn path(tcx: TyCtxt<'_>, id: DefId) -> String {
    format!("{}{}", tcx.crate_name(id.krate), tcx.def_path(id).to_string_no_crate_verbose())
}

struct Uses<'tcx> {
    tcx: TyCtxt<'tcx>,
    local: Option<DefId>,
}
impl<'tcx> Uses<'tcx> {
    fn selected(&self, id: DefId) -> bool {
        if let Some(local) = self.local {
            return id == local;
        }
        !id.is_local() && self.tcx.def_kind(id) == DefKind::Struct && slice_owner::original(self.tcx, id)
    }
    fn view(&self, t: ty::Ty<'tcx>) -> Option<DefId> {
        if let ty::Adt(d, _) = t.kind()
            && self.selected(d.did())
        {
            Some(d.did())
        } else {
            None
        }
    }
    fn shared(&self, t: ty::Ty<'tcx>) -> Option<DefId> {
        let ty::Ref(_, inner, hir::Mutability::Not) = *t.kind() else { return None };
        self.view(inner)
    }
    fn cow(&self, t: ty::Ty<'tcx>) -> Option<DefId> {
        let ty::Adt(adt, args) = *t.kind() else { return None };
        if !self.tcx.is_diagnostic_item(rustc_span::sym::Cow, adt.did()) {
            return None;
        }
        self.view(args.types().next()?)
    }
    fn calls(&self) {
        let tcx = self.tcx;
        let mut seen = std::collections::BTreeSet::new();
        for owner in tcx.hir_body_owners() {
            let mut calls = Calls { uses: self, ck: tcx.typeck(owner), seen: &mut seen };
            intravisit::Visitor::visit_body(&mut calls, tcx.hir_body_owned_by(owner));
        }
    }
}
impl<'tcx> intravisit::Visitor<'tcx> for Uses<'tcx> {
    type NestedFilter = rustc_middle::hir::nested_filter::All;
    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.tcx
    }
    fn visit_trait_ref(&mut self, tr: &'tcx hir::TraitRef<'tcx>) {
        if self.local.is_none()
            && !tr.path.span.from_expansion()
            && let Some(id) = tr.trait_def_id()
            && let Some(last) = tr.path.segments.last()
            && let [hir::GenericArg::Type(t)] = last.args().args
            && let hir::TyKind::Path(hir::QPath::Resolved(_, p)) = t.kind
            && let Res::Def(DefKind::Struct, view) = p.res
            && self.selected(view)
        {
            let target = path(self.tcx, id);
            if matches!(
                target.as_str(),
                "core::convert::AsRef" | "core::convert::AsMut" | "core::borrow::Borrow" | "core::borrow::BorrowMut"
            ) {
                println!(
                    "borrow_trait\t{}\t{}\t{}\t{target}",
                    path(self.tcx, view),
                    location(self.tcx, tr.path.span),
                    location(self.tcx, tr.path.span.shrink_to_hi())
                );
            }
        }
        intravisit::walk_trait_ref(self, tr);
    }
    fn visit_ty(&mut self, t: &'tcx hir::Ty<'tcx, hir::AmbigArg>) {
        if let hir::TyKind::Path(hir::QPath::Resolved(None, p)) = t.kind
            && let Res::Def(DefKind::Struct | DefKind::Enum, container) = p.res
            && !t.span.from_expansion()
            && let Some(args) = p.segments.last().and_then(|s| s.args)
            && let Some(hir::GenericArg::Type(target)) = args.args.last()
            && let hir::TyKind::Path(hir::QPath::Resolved(None, inner)) = target.kind
            && let Res::Def(DefKind::Struct, id) = inner.res
            && self.selected(id)
        {
            let kind = match (path(self.tcx, container).as_str(), args.args.len()) {
                ("alloc::boxed::Box", 1) => "owned",
                ("alloc::borrow::Cow", 2) => "cow",
                _ => "unsupported",
            };
            println!(
                "wrapper\t{}\t{}\t{}\t{kind}",
                path(self.tcx, id),
                location(self.tcx, t.span),
                location(self.tcx, t.span.shrink_to_hi())
            );
        }
        if let hir::TyKind::Path(hir::QPath::Resolved(None, p)) = t.kind
            && let Res::Def(DefKind::Struct, id) = p.res
            && self.selected(id)
            && !t.span.from_expansion()
            && !matches!(self.tcx.parent_hir_node(t.hir_id),hir::Node::Expr(e)
               if matches!(e.kind,ExprKind::Path(hir::QPath::TypeRelative(receiver,_)) if receiver.hir_id==t.hir_id))
        {
            println!(
                "nominal\t{}\t{}\t{}",
                path(self.tcx, id),
                location(self.tcx, t.span),
                location(self.tcx, t.span.shrink_to_hi())
            );
        }
        intravisit::walk_ty(self, t);
    }
}

struct Calls<'a, 'tcx> {
    uses: &'a Uses<'tcx>,
    ck: &'tcx ty::TypeckResults<'tcx>,
    seen: &'a mut std::collections::BTreeSet<(u32, u32)>,
}

struct IndexUse {
    family: DefId,
    receiver: hir::HirId,
    mode: &'static str,
    scalar: bool,
}

struct Access {
    family: DefId,
    receiver: hir::HirId,
    mode: &'static str,
    op: &'static str,
}

impl<'tcx> Calls<'_, 'tcx> {
    // A discriminant test needs neither payload. Keep the original
    // pattern and inspect the standard Cow through a shared reference.
    // This applies to the expansion of matches! only when the scrutinee
    // itself comes from the caller. Captures need a different projection.
    fn discriminant(
        &self,
        source: &'tcx hir::Expr<'tcx>,
        pats: impl IntoIterator<Item = &'tcx hir::Pat<'tcx>>,
    ) -> bool {
        use hir::PatKind;
        let tcx = self.uses.tcx;
        if source.span.from_expansion() {
            return false;
        }
        let ty = self.ck.expr_ty(source);
        let Some(id) = self.uses.cow(ty.peel_refs()) else { return false };
        let mut tested = false;
        for pat in pats {
            if matches!(pat.kind, PatKind::Wild) {
                continue;
            }
            let PatKind::TupleStruct(ref q, [payload], _) = pat.kind else { return false };
            let Res::Def(DefKind::Ctor(..), ctor) = self.ck.qpath_res(q, pat.hir_id) else { return false };
            if !matches!(payload.kind, PatKind::Wild)
                || !matches!(
                    path(tcx, ctor).as_str(),
                    "alloc::borrow::Cow::Borrowed::{constructor#0}" | "alloc::borrow::Cow::Owned::{constructor#0}"
                )
            {
                return false;
            }
            tested = true;
        }
        if tested {
            println!(
                "project\t{}\t{}\t{}\tcow_test",
                path(tcx, id),
                location(tcx, source.span),
                location(tcx, source.span.shrink_to_hi())
            );
        }
        tested
    }

    // debug_assert*! delegates to its ordinary counterpart inside a
    // cfg! branch. Both branches are type-checked in Rust. Follow only
    // that exact pair, never an intervening user macro.
    fn macro_origin(&self, e: &hir::Expr<'_>) -> Option<(DefId, rustc_span::Span)> {
        use rustc_span::sym;
        if !e.span.from_expansion() {
            return None;
        }
        let tcx = self.uses.tcx;
        let x = e.span.ctxt().outer_expn_data();
        let id = x.macro_def_id?;
        if !x.call_site.from_expansion() {
            return Some((id, x.call_site));
        }
        let debug = match tcx.get_diagnostic_name(id)? {
            sym::assert_macro => sym::debug_assert_macro,
            sym::assert_eq_macro => sym::debug_assert_eq_macro,
            sym::assert_ne_macro => sym::debug_assert_ne_macro,
            _ => return None,
        };
        let outer = x.call_site.ctxt().outer_expn_data();
        (tcx.is_diagnostic_item(debug, outer.macro_def_id?) && !outer.call_site.from_expansion())
            .then_some((id, outer.call_site))
    }

    // Caller expressions interpolated into a macro still have ordinary
    // source spans. Rewriting them is only sound for known expansions.
    // In particular, assert! stringifies its condition on failure.
    fn macro_site(&mut self, e: &hir::Expr<'_>) {
        let tcx = self.uses.tcx;
        let Some((id, s)) = self.macro_origin(e) else { return };
        let assertion = tcx.is_diagnostic_item(rustc_span::sym::assert_macro, id)
            || tcx.is_diagnostic_item(rustc_span::sym::debug_assert_macro, id);
        if self.seen.insert((s.lo().0, s.hi().0)) {
            let core = Some(id.krate) == tcx.lang_items().index_trait().map(|d| d.krate);
            let alloc = Some(id.krate) == tcx.lang_items().owned_box().map(|d| d.krate);
            let kind = if assertion {
                "assert"
            } else if core
                && matches!(
                    tcx.item_name(id).as_str(),
                    "assert_eq"
                        | "assert_ne"
                        | "debug_assert_eq"
                        | "debug_assert_ne"
                        | "matches"
                        | "write"
                        | "writeln"
                        | "format_args"
                        | "panic"
                )
                || alloc && matches!(tcx.item_name(id).as_str(), "format" | "vec")
                || tcx.get_diagnostic_name(id).is_some_and(|name| {
                    matches!(name.as_str(), "println_macro" | "print_macro" | "eprintln_macro" | "eprint_macro")
                })
            {
                "standard"
            } else {
                "opaque"
            };
            println!("macro_kind\t{kind}\t{}\t{}", location(tcx, s), location(tcx, s.shrink_to_hi()));
        }
        if assertion
            && let ExprKind::Call(_, [arg]) = e.kind
            && let ExprKind::Lit(literal) = arg.kind
            && let rustc_ast::LitKind::Str(text, _) = literal.node
            && text.as_str().starts_with("assertion failed: ")
        {
            println!(
                "macro_text\tassert\t{}\t{}\t{:?}",
                location(tcx, s),
                location(tcx, s.shrink_to_hi()),
                text.as_str()
            );
        }
    }

    fn assertion(&self, e: &hir::Expr<'_>) -> bool {
        let tcx = self.uses.tcx;
        let Some((mac, _)) = self.macro_origin(e) else { return false };
        tcx.is_diagnostic_item(rustc_span::sym::assert_eq_macro, mac)
            || tcx.is_diagnostic_item(rustc_span::sym::assert_ne_macro, mac)
    }

    // Standard equality assertions borrow the two operands once and
    // compare *left_val and *right_val. Follow those exact bindings
    // back to source. The diagnostic's extra borrows are macro internals.
    fn assertion_values(
        &self,
        e: &'tcx hir::Expr<'tcx>,
        a: &'tcx hir::Expr<'tcx>,
        b: &'tcx hir::Expr<'tcx>,
    ) -> Option<(&'tcx hir::Expr<'tcx>, &'tcx hir::Expr<'tcx>)> {
        let locate = |arg: &hir::Expr<'_>, pat: &hir::Pat<'_>, loan: &'tcx hir::Expr<'tcx>| {
            let ExprKind::Unary(hir::UnOp::Deref, base) = arg.kind else { return None };
            let ExprKind::Path(hir::QPath::Resolved(_, p)) = base.kind else { return None };
            let hir::PatKind::Binding(_, binding, _, None) = pat.kind else { return None };
            let ExprKind::AddrOf(hir::BorrowKind::Ref, hir::Mutability::Not, value) = loan.kind else {
                return None;
            };
            (p.res == Res::Local(binding)
                && !value.span.from_expansion()
                && self.ck.expr_ty(value) == self.ck.expr_ty(arg))
            .then_some(value)
        };
        self.uses.tcx.hir_parent_iter(e.hir_id).find_map(|(_, node)| {
            let hir::Node::Expr(m) = node else { return None };
            let ExprKind::Match(pair, [arm], _) = m.kind else { return None };
            if m.span.ctxt() != e.span.ctxt() || arm.guard.is_some() {
                return None;
            }
            let ExprKind::Tup([x, y]) = pair.kind else { return None };
            let hir::PatKind::Tuple([l, r], _) = arm.pat.kind else { return None };
            Some((locate(a, l, x)?, locate(b, r, y)?))
        })
    }

    // Recover the original place when a method or operator implicitly
    // borrowed a bare view. After translation an explicit dereference
    // would otherwise dispatch on [u8], e.g. copying to Vec<u8>.
    fn shared_place(&self, site: &'tcx hir::Expr<'tcx>, id: DefId) -> &'static str {
        let ck = self.ck;
        let ty = ck.expr_ty(site);
        match site.kind {
            ExprKind::Index(..) => "indexed_place",
            ExprKind::Unary(hir::UnOp::Deref, base) if self.uses.shared(ck.expr_ty(base)) == Some(id) => "view_place",
            ExprKind::Unary(hir::UnOp::Deref, base)
                if ck.expr_ty(base) == ty::Ty::new_box(self.uses.tcx, ty)
                    || self.uses.cow(ck.expr_ty(base)) == Some(id)
                    || matches!(*ck.expr_ty(base).kind(),ty::Ref(_,t,hir::Mutability::Mut) if t==ty) =>
            {
                "loan_place"
            }
            _ => "unsupported_view_place",
        }
    }

    // Only a whole String loan that is immediately compared can use
    // the text carrier. A stored &mut str, a custom method or an
    // overloaded receiver may have other observable operations.
    fn text_comparison(&self, e: &'tcx hir::Expr<'tcx>, source: &'tcx hir::Expr<'tcx>) -> Option<String> {
        use hir::BinOpKind::{Eq, Ge, Gt, Le, Lt, Ne};
        let tcx = self.uses.tcx;
        let ck = self.ck;
        super::byte_calls::whole_text(tcx, ck, e, source)?;
        let hir::Node::Expr(parent) = tcx.parent_hir_node(e.hir_id) else { return None };
        let ExprKind::Binary(op, a, b) = parent.kind else { return None };
        let tr = match op.node {
            Eq | Ne => "core::cmp::PartialEq",
            Lt | Le | Gt | Ge => "core::cmp::PartialOrd",
            _ => return None,
        };
        let operator = ck.type_dependent_def_id(parent.hir_id)?;
        if path(tcx, tcx.parent(operator)) != tr {
            return None;
        }
        let other = ck.expr_ty(if e.hir_id == a.hir_id { b } else { a });
        let ty::Ref(_, target, _) = *other.kind() else { return None };
        if let Some(id) = self.uses.view(target) {
            return Some(path(tcx, id));
        }
        let ty::Adt(d, args) = *target.kind() else { return None };
        (!d.did().is_local() && d.repr().transparent() && args.is_empty())
            .then(|| format!("{}|{tr}|str", path(tcx, d.did())))
    }

    // Binary comparison syntax borrows the operands implicitly. An
    // explicit trait call already has those borrows in its parameters.
    // Preserve the original view comparison instead of falling through
    // Deref to an unrelated implementation on the backing slice.
    fn comparisons(&self, e: &'tcx hir::Expr<'tcx>) {
        use hir::BinOpKind::{Eq, Ge, Gt, Le, Lt, Ne};
        let tcx = self.uses.tcx;
        let ck = self.ck;
        let (a, b, binary, receiver, method) = match e.kind {
            ExprKind::Binary(op, a, b) if matches!(op.node, Eq | Ne | Lt | Le | Gt | Ge) => {
                (a, b, true, false, ck.type_dependent_def_id(e.hir_id))
            }
            ExprKind::MethodCall(_, a, [b], _) => (a, b, false, true, ck.type_dependent_def_id(e.hir_id)),
            ExprKind::Call(f, [a, b]) if let ty::FnDef(d, _) = *ck.expr_ty(f).kind() => (a, b, false, false, Some(d)),
            _ => return,
        };
        let Some(method) = method else { return };
        let (a, b) = if binary && self.assertion(e) {
            // Leave an unrecognized shape marked as expanded. If it
            // needs a byte edit, the consumer rejects its source span.
            self.assertion_values(e, a, b).unwrap_or((a, b))
        } else {
            (a, b)
        };
        let operand = |x: &hir::Expr<'tcx>| {
            if binary {
                return Some(ck.expr_ty(x));
            }
            if let ty::Ref(_, t, hir::Mutability::Not) = *ck.expr_ty_adjusted(x).kind() { Some(t) } else { None }
        };
        let (Some(left), Some(right)) = (operand(a), operand(b)) else { return };
        let id = self.uses.view(left).or_else(|| self.uses.view(right));
        let bytes = ty::Ty::new_slice(tcx, tcx.types.u8);
        // The dialect's binary operators can discard the reference on
        // a RHS array during selection. A mutable view has an impl for
        // that reference but not for a bare array. An explicit call to
        // the same trait method keeps both types and auto-borrows.
        if binary
            && !e.span.from_expansion()
            && let ty::Ref(_, target, hir::Mutability::Mut) = *left.kind()
            && let Some(view) = self.uses.view(target)
            && let ty::Ref(_, array, _) = *right.kind()
            && matches!(*array.kind(), ty::Array(element, _) if element == tcx.types.u8)
            && matches!(path(tcx, tcx.parent(method)).as_str(), "core::cmp::PartialEq" | "core::cmp::PartialOrd")
        {
            println!(
                "project\t{}\t{}\t{}\tarray_comparison",
                path(tcx, view),
                location(tcx, e.span),
                location(tcx, e.span.shrink_to_hi())
            );
            return;
        }
        if id.is_none() && !left.is_str() && !right.is_str() && left != bytes && right != bytes {
            return;
        }
        let method = path(tcx, method);
        if !matches!(
            method.rsplit_once("::"),
            Some(
                ("core::cmp::PartialEq", "eq" | "ne")
                    | ("core::cmp::PartialOrd", "partial_cmp" | "lt" | "le" | "gt" | "ge")
                    | ("core::cmp::Ord", "cmp")
            )
        ) {
            return;
        }
        // An owner's comparison with bare str or [u8] need not mention
        // the view at all. Report the exact owner and trait. The consumer
        // requires both checked macro instantiations in the provider.
        for (site, ty) in [(a, left), (b, right)] {
            let view = id.is_some() && self.uses.view(ty) == id;
            if !view && !ty.is_str() && ty != bytes {
                continue;
            }
            let kind = if receiver && site.hir_id == a.hir_id {
                if view {
                    continue;
                }
                if ck.expr_ty(site).is_ref() { "compared_receiver" } else { "compared_place" }
            } else if binary
                && let Some(id) = id
                && view
            {
                self.shared_place(site, id)
            } else {
                "compared_borrow"
            };
            let (record, subject) = if let Some(id) = id {
                ("project", path(tcx, id))
            } else {
                let other = if site.hir_id == a.hir_id { right } else { left };
                let ty::Adt(d, args) = *other.kind() else { continue };
                if d.did().is_local() || !d.repr().transparent() || !args.is_empty() {
                    continue;
                }
                let owner = path(tcx, d.did());
                let trait_name = method.rsplit_once("::").unwrap().0;
                let target = if ty.is_str() { "str" } else { "[u8]" };
                ("vector_cmp", format!("{owner}|{trait_name}|{target}"))
            };
            println!(
                "{record}\t{subject}\t{}\t{}\t{kind}",
                location(tcx, site.span),
                location(tcx, site.span.shrink_to_hi())
            );
        }
    }

    fn mutable_reborrow(&self, local: hir::HirId) -> bool {
        let tcx = self.uses.tcx;
        let hir::Node::Expr(place) = tcx.parent_hir_node(local) else { return false };
        let hir::Node::Expr(borrow) = tcx.parent_hir_node(place.hir_id) else { return false };
        matches!(place.kind, ExprKind::Unary(hir::UnOp::Deref, _))
            && matches!(borrow.kind, ExprKind::AddrOf(hir::BorrowKind::Ref, hir::Mutability::Mut, _))
            && !self.returned(borrow)
    }

    // A terminal &*unique can give the shared view its original lifetime.
    // A local reborrow must leave the unique carrier usable afterwards.
    fn returned(&self, e: &hir::Expr<'_>) -> bool {
        let mut child = e.hir_id;
        for (parent, node) in self.uses.tcx.hir_parent_iter(child) {
            match node {
                hir::Node::Block(block) if block.expr.is_some_and(|v| v.hir_id == child) => {}
                hir::Node::Expr(x) if matches!(x.kind, ExprKind::Block(..)) => {}
                hir::Node::Expr(x) if matches!(x.kind, ExprKind::Ret(_)) => return true,
                _ => return node.associated_body().is_some(),
            }
            child = parent;
        }
        false
    }

    fn returned_range(&self, e: &hir::Expr<'_>) -> bool {
        let hir::Node::Expr(parent) = self.uses.tcx.parent_hir_node(e.hir_id) else { return false };
        matches!(parent.kind, ExprKind::AddrOf(hir::BorrowKind::Ref, _, _)) && self.returned(parent)
    }

    fn projection_mode(&self, e: &hir::Expr<'_>, from: hir::Mutability, to: hir::Mutability) -> Option<&'static str> {
        Some(match (from.is_mut(), to.is_mut(), self.returned(e)) {
            (false, false, _) => "shared",
            (true, false, true) => "freeze",
            (true, true, true) => "transfer",
            (true, true, false) => "unique_loan",
            (true, false, false) => "shared_loan",
            _ => return None,
        })
    }

    // Follow only the standard trait's projection from the unsized
    // nominal type itself. An impl on another pointer can differ.
    fn access(&self, e: &'tcx hir::Expr<'tcx>) -> Option<Access> {
        let ck = self.ck;
        let tcx = self.uses.tcx;
        let ty::Ref(_, result, access) = *ck.expr_ty(e).kind() else { return None };
        let (id, receiver, self_ty) = match e.kind {
            ExprKind::Call(f, [receiver]) if let ty::FnDef(d, args) = *ck.expr_ty(f).kind() => {
                (d, receiver, args.skip_binder().types().next()?)
            }
            ExprKind::MethodCall(_, receiver, [], _) => {
                (ck.type_dependent_def_id(e.hir_id)?, receiver, ck.node_args(e.hir_id).types().next()?)
            }
            _ => return None,
        };
        let family = self.uses.view(self_ty)?;
        let ty::Ref(_, view, borrow) = *ck.expr_ty(receiver).kind() else { return None };
        if view != self_ty || (result != self_ty && result != ty::Ty::new_slice(tcx, tcx.types.u8)) {
            return None;
        }
        let op = match (path(tcx, id).as_str(), result == self_ty) {
            (
                "core::convert::AsRef::as_ref" | "core::borrow::Borrow::borrow" | "core::borrow::BorrowMut::borrow_mut",
                true,
            ) => "identity",
            ("core::convert::AsRef::as_ref", false) => "as_ref",
            ("core::convert::AsMut::as_mut", false) => "as_mut",
            ("core::borrow::Borrow::borrow", false) => "borrow",
            ("core::borrow::BorrowMut::borrow_mut", false) => "borrow_mut",
            ("core::ops::deref::Deref::deref", false) => "deref",
            ("core::ops::deref::DerefMut::deref_mut", false) => "into_bytes",
            _ => return None,
        };
        Some(Access { family, receiver: receiver.hir_id, mode: self.projection_mode(e, borrow, access)?, op })
    }

    // A range returns another view, whereas a scalar subscript returns
    // a reference to the byte itself. Both can outlive the binding that
    // holds the carrier. Require the original standard trait and Self.
    fn index_use(&self, e: &'tcx hir::Expr<'tcx>) -> Option<IndexUse> {
        let tcx = self.uses.tcx;
        let ck = self.ck;
        let ty::Ref(_, result, access) = *ck.expr_ty(e).kind() else { return None };
        let scalar = result == tcx.types.u8;
        let (id, receiver, self_ty) = match e.kind {
            ExprKind::Call(f, [receiver, _]) if let ty::FnDef(d, args) = *ck.expr_ty(f).kind() => {
                (d, receiver, args.skip_binder().types().next()?)
            }
            ExprKind::MethodCall(_, receiver, [_], _) => {
                (ck.type_dependent_def_id(e.hir_id)?, receiver, ck.node_args(e.hir_id).types().next()?)
            }
            ExprKind::AddrOf(hir::BorrowKind::Ref, _, place)
                if scalar
                    && self.returned(e)
                    && let ExprKind::Index(receiver, ..) = place.kind =>
            {
                (ck.type_dependent_def_id(place.hir_id)?, receiver, ck.node_args(place.hir_id).types().next()?)
            }
            _ => return None,
        };
        let family = self.uses.view(self_ty)?;
        let ty::Ref(_, view, borrow) = *ck.expr_ty(receiver).kind() else { return None };
        if view != self_ty || (!scalar && result != self_ty) {
            return None;
        }
        let mutable = access.is_mut();
        let expected = if mutable { "core::ops::index::IndexMut::index_mut" } else { "core::ops::index::Index::index" };
        if path(tcx, id) != expected {
            return None;
        }
        let mode = self.projection_mode(e, borrow, access)?;
        Some(IndexUse { family, receiver: receiver.hir_id, mode, scalar })
    }

    fn transferred(&self, e: &'tcx hir::Expr<'tcx>) -> bool {
        // No fresh mutable binding is needed to move the unique carrier.
        if self.returned(e) {
            return true;
        }
        let hir::Node::Expr(parent) = self.uses.tcx.parent_hir_node(e.hir_id) else { return false };
        if self.projected_argument(parent, e) && self.returned(parent) {
            return true;
        }
        matches!(parent.kind, ExprKind::Index(receiver, ..) if receiver.hir_id == e.hir_id)
            && (self.uses.view(self.ck.expr_ty(parent)).is_some() || self.ck.expr_ty(parent) == self.uses.tcx.types.u8)
            && self.returned_range(parent)
    }

    fn projected_argument(&self, parent: &'tcx hir::Expr<'tcx>, e: &hir::Expr<'_>) -> bool {
        self.index_use(parent).is_some_and(|u| u.receiver == e.hir_id)
            || self.access(parent).is_some_and(|u| u.receiver == e.hir_id)
    }

    // An unchecked shared text method can move to its borrowed Self.
    // Record the original trait identity and adjusted receiver. The
    // provider manifest must separately authorize this exact method.
    fn text_receiver(&self, e: &'tcx hir::Expr<'tcx>) -> Option<()> {
        let tcx = self.uses.tcx;
        let ck = self.ck;
        let (id, arg, method) = match e.kind {
            ExprKind::MethodCall(_, receiver, [], _) => (ck.type_dependent_def_id(e.hir_id)?, receiver, true),
            ExprKind::Call(f, [value]) => {
                let ty::FnDef(id, _) = *ck.expr_ty(f).kind() else { return None };
                (id, value, false)
            }
            _ => return None,
        };
        if id.is_local()
            || tcx.def_kind(id) != DefKind::AssocFn
            || tcx.trait_of_assoc(id).is_none()
            || !matches!(*ck.expr_ty(e).kind(),ty::Ref(_,t,hir::Mutability::Not) if t==tcx.types.str_)
        {
            return None;
        }
        let sig = tcx.fn_sig(id).instantiate_identity().skip_norm_wip().skip_binder();
        if sig.safety().is_safe()
            || !matches!(sig.inputs(),[q] if matches!(*q.kind(),ty::Ref(_,t,hir::Mutability::Not) if matches!(*t.kind(),ty::Param(p) if p.index==0)))
        {
            return None;
        }
        let ty::Ref(_, target, hir::Mutability::Not) = *ck.expr_ty_adjusted(arg).kind() else { return None };
        let input = ck.expr_ty(arg);
        let mode = if e.span.from_expansion() || arg.span.from_expansion() {
            "expanded"
        } else if target == ty::Ty::new_slice(tcx, tcx.types.u8) {
            if method && !matches!(input.kind(), ty::Ref(..)) { "slice_borrow" } else { "slice" }
        } else if matches!(*target.kind(),ty::Array(u,_) if u==tcx.types.u8) {
            match *input.kind() {
                ty::Ref(_, t, hir::Mutability::Not) if t == target => "array",
                ty::Ref(_, t, hir::Mutability::Mut) if t == target => "array_loan",
                _ if input == target && method => "array_borrow",
                _ => "indirect",
            }
        } else {
            "indirect"
        };
        println!(
            "text_receiver\t{}\t{}\t{}\t{mode}\t{}\t{}",
            path(tcx, id),
            location(tcx, e.span),
            location(tcx, e.span.shrink_to_hi()),
            location(tcx, arg.span),
            location(tcx, arg.span.shrink_to_hi())
        );
        Some(())
    }

    // A provider may move a single ?Sized type parameter from behind
    // a reference to the argument itself. Report the original definition,
    // including the impl disambiguator. Only a selected conversion in
    // that provider's report can authorize changing a use.
    fn input_sites(&self, e: &'tcx hir::Expr<'tcx>) {
        let tcx = self.uses.tcx;
        let ck = self.ck;
        if !e.span.from_expansion() {
            if matches!(e.kind, ExprKind::Path(hir::QPath::Resolved(None, p)) if p.segments.len() >= 2)
                || matches!(e.kind, ExprKind::Path(hir::QPath::TypeRelative(..)))
            {
                let target =
                    super::byte_calls::explicit_self(tcx, ck, e).map(|d| path(tcx, d)).unwrap_or_else(|| "-".into());
                println!("input_self\t{target}\t{}\t{}", location(tcx, e.span), location(tcx, e.span.shrink_to_hi()));
            }
            let segment = match e.kind {
                ExprKind::Path(hir::QPath::Resolved(_, p)) => p.segments.last(),
                ExprKind::Path(hir::QPath::TypeRelative(_, s)) | ExprKind::MethodCall(s, ..) => Some(s),
                _ => None,
            };
            if let Some(s) = segment
                && let [hir::GenericArg::Type(t)] = s.args().args
                && !t.span.from_expansion()
            {
                let target = match e.kind {
                    ExprKind::MethodCall(..) => ck.type_dependent_def_id(e.hir_id),
                    _ => match *ck.expr_ty(e).kind() {
                        ty::FnDef(d, _) => Some(d),
                        _ => None,
                    },
                };
                if let Some(d) = target
                    && !d.is_local()
                    && matches!(tcx.def_kind(d), DefKind::Fn | DefKind::AssocFn)
                    && tcx
                        .generics_of(d)
                        .own_params
                        .iter()
                        .filter(|p| matches!(p.kind, ty::GenericParamDefKind::Type { .. }))
                        .count()
                        == 1
                {
                    println!(
                        "input_type\t{}\t{}\t{}",
                        path(tcx, d),
                        location(tcx, t.span),
                        location(tcx, t.span.shrink_to_hi())
                    );
                }
            }
        }
        if matches!(*ck.expr_ty(e).kind(), ty::Ref(_, _, hir::Mutability::Mut))
            && let ty::Ref(_, t, hir::Mutability::Not) = *ck.expr_ty_adjusted(e).kind()
            && self.uses.view(t).is_none()
            && !e.span.from_expansion()
            && let hir::Node::Expr(parent) = tcx.parent_hir_node(e.hir_id)
        {
            let (target, args, offset) = match parent.kind {
                ExprKind::Call(f, args) if let ty::FnDef(d, _) = *ck.expr_ty(f).kind() => (d, args, 0),
                ExprKind::MethodCall(_, _, args, _) if let Some(d) = ck.type_dependent_def_id(parent.hir_id) => {
                    (d, args, 1)
                }
                _ => return,
            };
            if !target.is_local()
                && let Some(i) = args.iter().position(|a| a.hir_id == e.hir_id)
            {
                println!(
                    "input_loan\t{}\t{}\t{}\t{}",
                    path(tcx, target),
                    location(tcx, e.span),
                    location(tcx, e.span.shrink_to_hi()),
                    offset + i
                );
            }
        }
    }

    // These standard operations inspect the *referent*. A transparent
    // dynamically sized struct and its sole byte slice have the same
    // data address, metadata, size and alignment. A reference to the
    // carrier, by contrast, points at a new, sized object.
    fn observation(&self, e: &'tcx hir::Expr<'tcx>) -> Option<()> {
        let tcx = self.uses.tcx;
        let ck = self.ck;
        let ExprKind::Call(f, args) = e.kind else { return None };
        let ExprKind::Path(ref q) = f.kind else { return None };
        let Res::Def(DefKind::Fn, target) = ck.qpath_res(q, f.hir_id) else { return None };
        if target.krate != tcx.get_diagnostic_item(rustc_span::sym::From)?.krate || e.span.from_expansion() {
            return None;
        }
        let ty::FnDef(d, parameters) = *ck.expr_ty(f).kind() else { return None };
        let parameters = parameters.skip_binder();
        let ty = parameters.types().next()?;
        let view = self.uses.view(ty)?;
        let callee = path(tcx, target);
        let (arity, types) = match callee.as_str() {
            "core::mem::size_of_val" | "core::mem::align_of_val" => (1, 1),
            "core::ptr::eq" => (2, 1),
            "core::ptr::addr_eq" => (2, 2),
            _ => return None,
        };
        // In particular, a raw pointer need not even be dereferenceable.
        // Only introduce a slice projection on original references.
        if d != target
            || args.len() != arity
            || parameters.types().count() != types
            || !parameters.types().all(|t| t == ty)
            || !args.iter().all(|a| matches!(*ck.expr_ty(a).kind(),ty::Ref(_, t, _) if t == ty))
        {
            return None;
        }
        println!(
            "observe\t{}\t{}\t{}\t{callee}",
            path(tcx, view),
            location(tcx, e.span),
            location(tcx, e.span.shrink_to_hi())
        );
        Some(())
    }

    // Calls, callbacks and function pointers all refer to a constructor
    // by a path. Follow the resolved item and the substitutions on that
    // path. A test-only import can change either at the same location.
    fn cow_item(&self, e: &'tcx hir::Expr<'tcx>) {
        let ExprKind::Path(ref q) = e.kind else { return };
        let ck = self.ck;
        let tcx = self.uses.tcx;
        let selected = || {
            let ty::FnDef(target, args) = *ck.expr_ty(e).kind() else { return None };
            let Res::Def(kind, item) = ck.qpath_res(q, e.hir_id) else { return None };
            if item != target {
                return None;
            }
            let first = args.skip_binder().types().next()?;
            let callee = path(tcx, target);
            let (family, role) = match kind {
                DefKind::AssocFn if target.krate == tcx.get_diagnostic_item(rustc_span::sym::From)?.krate => {
                    let role = match callee.as_str() {
                        "core::convert::From::from" => "from",
                        "core::default::Default::default" => "default",
                        _ => return None,
                    };
                    (self.uses.cow(first)?, role)
                }
                DefKind::Ctor(..) if tcx.is_diagnostic_item(rustc_span::sym::Cow, tcx.parent(tcx.parent(target))) => {
                    let role = match callee.as_str() {
                        "alloc::borrow::Cow::Borrowed::{constructor#0}" => "borrowed",
                        "alloc::borrow::Cow::Owned::{constructor#0}" => "owned",
                        _ => return None,
                    };
                    (self.uses.view(first)?, role)
                }
                _ => return None,
            };
            Some((path(tcx, family), role))
        };
        // A variant can have any imported name. In another configuration
        // that name can even refer to a local closure or a const pointer.
        let (family, role) = match selected() {
            Some(found) => found,
            None if e.span.from_expansion() => return,
            None => ("-".into(), "ordinary"),
        };
        println!("cow_item\t{family}\t{}\t{}\t{role}", location(tcx, e.span), location(tcx, e.span.shrink_to_hi()));
    }

    fn projections(&self, e: &'tcx hir::Expr<'tcx>) {
        let tcx = self.uses.tcx;
        let ck = self.ck;
        if let Some(index) = self.index_use(e) {
            println!(
                "index_call\t{}\t{}\t{}\t{}\t{}",
                path(tcx, index.family),
                location(tcx, e.span),
                location(tcx, e.span.shrink_to_hi()),
                index.mode,
                index.scalar
            );
        }
        let emit = |id, site: &hir::Expr<'_>, kind: &str| {
            println!(
                "project\t{}\t{}\t{}\t{kind}",
                path(tcx, id),
                location(tcx, site.span),
                location(tcx, site.span.shrink_to_hi())
            );
        };
        match e.kind {
            // A direct box or Cow call clones the owner. Only a call on
            // its unsized target selects the view's copying implementation.
            ExprKind::MethodCall(_, receiver, _, _)
                if let Some(id) = self.uses.view(ck.expr_ty(receiver))
                    && let Some(target) = ck.type_dependent_def_id(e.hir_id)
                    && ck.node_args(e.hir_id).types().next() == Some(ck.expr_ty(receiver))
                    && matches!(
                        path(tcx, target).as_str(),
                        "alloc::borrow::ToOwned::to_owned" | "alloc::borrow::ToOwned::clone_into"
                    ) =>
            {
                emit(id, receiver, self.shared_place(receiver, id));
            }
            // A borrow used as a callback has no call expression to
            // identify its target. Read both Self and the borrowed type
            // from the actual substitutions on the function item.
            ExprKind::Path(ref q)
                if let ty::FnDef(target, args) = *ck.expr_ty(e).kind()
                    && matches!(ck.qpath_res(q, e.hir_id), Res::Def(DefKind::AssocFn, d) if d == target)
                    && let Some(id) = args.skip_binder().types().nth(1).and_then(|t| self.uses.view(t))
                    && args.skip_binder().types().next().is_some_and(|t| self.uses.view(t).is_none())
                    && matches!(
                        path(tcx, target).as_str(),
                        "core::convert::AsRef::as_ref"
                            | "core::convert::AsMut::as_mut"
                            | "core::borrow::Borrow::borrow"
                            | "core::borrow::BorrowMut::borrow_mut"
                    ) =>
            {
                println!(
                    "borrow_fn\t{}\t{}\t{}\t{}",
                    path(tcx, id),
                    location(tcx, e.span),
                    location(tcx, e.span.shrink_to_hi()),
                    path(tcx, target)
                );
            }
            // A function item can be passed to map, stored or called via
            // UFCS. Check Self on the actual item, including when the
            // spelled path only names the trait.
            ExprKind::Path(ref q)
                if let ty::FnDef(target, args) = *ck.expr_ty(e).kind()
                    && matches!(ck.qpath_res(q,e.hir_id), Res::Def(DefKind::AssocFn, d) if d==target)
                    && let Some(id) = args.skip_binder().types().next().and_then(|t| self.uses.view(t))
                    && matches!(
                        path(tcx, target).as_str(),
                        "alloc::borrow::ToOwned::to_owned" | "alloc::borrow::ToOwned::clone_into"
                    ) =>
            {
                emit(id, e, tcx.item_name(target).as_str());
            }
            ExprKind::Match(source, arms, hir::MatchSource::Normal) => {
                if !self.discriminant(source, arms.iter().map(|a| a.pat)) {
                    let input = ck.expr_ty(source);
                    if let Some(id) = self.uses.cow(input) {
                        emit(id, e, "cow_match");
                    } else if let ty::Ref(_, target, access) = *input.kind()
                        && let Some(id) = self.uses.cow(target)
                    {
                        emit(id, e, if access == hir::Mutability::Mut { "cow_mut_match" } else { "cow_ref_match" });
                    }
                }
            }
            ExprKind::Let(test) => {
                self.discriminant(test.init, [test.pat]);
            }
            ExprKind::AddrOf(hir::BorrowKind::Ref, access, place)
                if let ExprKind::Unary(hir::UnOp::Deref, receiver) = place.kind
                    && let Some(id) = self.uses.view(ck.expr_ty(place)) =>
            {
                let r = ck.expr_ty(receiver);
                let mutable = access == hir::Mutability::Mut;
                let reborrow = if mutable { "reborrow_unique" } else { "reborrow_shared" };
                if let ty::Ref(_, t, b) = *r.kind()
                    && self.uses.view(t) == Some(id)
                {
                    let kind = if b == hir::Mutability::Not {
                        "identity"
                    } else if self.returned(e) {
                        if mutable { "identity" } else { "freeze" }
                    } else {
                        reborrow
                    };
                    emit(id, e, kind);
                } else if r == ty::Ty::new_box(tcx, ck.expr_ty(place)) || self.uses.cow(r) == Some(id) {
                    emit(id, e, reborrow);
                }
            }
            _ => {}
        }
        // Match ergonomics can give a binding an extra reference, e.g.
        // when reading a borrowed field from a borrowed enum. Copy the
        // inner shared view only where rustc adjusted through that layer.
        if let ty::Ref(_, inner, _) = *ck.expr_ty(e).kind()
            && let Some(id) = self.uses.shared(inner)
        {
            let adjusted = ck.expr_ty_adjusted(e);
            if self.uses.shared(adjusted) == Some(id) {
                emit(id, e, "copy_inner");
            } else if matches!(*adjusted.kind(),ty::Ref(_, t, hir::Mutability::Not)
                if t == ty::Ty::new_slice(tcx,tcx.types.u8))
            {
                emit(id, e, "copy_bytes");
            }
        }
        // A returned exclusive view can transfer its lifetime to a slice
        // or an immutable view. Borrowing a field of the local carrier
        // here would tie the result to the stack frame.
        if let ty::Ref(_, t, hir::Mutability::Mut) = *ck.expr_ty(e).kind()
            && let Some(id) = self.uses.view(t)
            && let ty::Ref(_, u, access) = *ck.expr_ty_adjusted(e).kind()
            && (matches!(e.kind, ExprKind::Path(_))
                || matches!(e.kind,ExprKind::AddrOf(hir::BorrowKind::Ref,_,place)
                    if matches!(place.kind, ExprKind::Index(..))))
            && self.returned(e)
        {
            if t == u && access == hir::Mutability::Not {
                emit(id, e, "into_shared");
            } else if u == ty::Ty::new_slice(tcx, tcx.types.u8) {
                emit(id, e, if access == hir::Mutability::Mut { "into_unique_bytes" } else { "into_shared_bytes" });
            }
        }
        // A mutable reference passed as an argument can be reborrowed
        // implicitly. Its carrier is linear and needs an explicit reborrow.
        if let ExprKind::Path(_) = e.kind
            && let ty::Ref(_, t, hir::Mutability::Mut) = *ck.expr_ty(e).kind()
            && let Some(id) = self.uses.view(t)
            && let ty::Ref(_, u, mutability) = *ck.expr_ty_adjusted(e).kind()
            && t == u
            && !ck.expr_adjustments(e).is_empty()
            && let hir::Node::Expr(parent) = tcx.parent_hir_node(e.hir_id)
            && let ExprKind::Call(_, args) | ExprKind::MethodCall(_, _, args, _) = parent.kind
            && args.iter().any(|arg| arg.hir_id == e.hir_id)
            && !self.projected_argument(parent, e)
        {
            emit(id, e, if mutability == hir::Mutability::Mut { "unique" } else { "shared" });
        }
    }
}
impl<'tcx> intravisit::Visitor<'tcx> for Calls<'_, 'tcx> {
    fn visit_local(&mut self, local: &'tcx hir::LetStmt<'tcx>) {
        if self.uses.local.is_none()
            && local.els.is_some()
            && local.ty.is_none()
            && let Some(value) = local.init
        {
            self.discriminant(value, [local.pat]);
        }
        intravisit::walk_local(self, local);
    }

    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        let tcx = self.uses.tcx;
        let ck = self.ck;
        if self.uses.local.is_none() && e.span.from_expansion() {
            self.macro_site(e);
            if let Some((value, selection)) = super::byte_calls::text_result(tcx, ck, e) {
                let method = selection.map(|d| path(tcx, d)).unwrap_or_else(|| "-".into());
                let (major, minor, patch) = char::UNICODE_VERSION;
                println!(
                    "debug_result\t{method}\t{}\t{}\t{major}.{minor}.{patch}",
                    location(tcx, value.span),
                    location(tcx, value.span.shrink_to_hi())
                );
            }
        }
        if self.uses.local.is_none() && self.assertion(e) {
            if matches!(e.kind, ExprKind::Binary(..)) {
                self.comparisons(e);
            }
            // Still inspect every caller expression in both operands
            // and in optional arguments to the failure message.
            intravisit::walk_expr(self, e);
            return;
        }
        let as_bytes = matches!(*ck.expr_ty_adjusted(e).kind(),
            ty::Ref(_, t, hir::Mutability::Not) if t == ty::Ty::new_slice(tcx,tcx.types.u8));
        if self.uses.local.is_none() {
            self.text_receiver(e);
            self.input_sites(e);
            if let Some(role) = super::byte_calls::empty_literal(tcx, ck, e, as_bytes) {
                println!("empty_slice\t{role}\t{}\t{}", location(tcx, e.span), location(tcx, e.span.shrink_to_hi()));
            }
            if let ExprKind::MethodCall(m, source, [], _) = e.kind
                && m.ident.name.as_str() == "as_mut_str"
                && !e.span.from_expansion()
            {
                let target = self.text_comparison(e, source).unwrap_or_else(|| "-".into());
                println!("text_cmp\t{target}\t{}\t{}", location(tcx, e.span), location(tcx, e.span.shrink_to_hi()));
            }
            // A cfg-dependent import can resolve the very same source
            // call to an ordinary function in the other configuration.
            // Its argument type need not even mention the byte wrapper.
            if (matches!(e.kind, ExprKind::Call(_, args) if matches!(args.len(), 1 | 2))
                || matches!(e.kind, ExprKind::MethodCall(s,_,[_],_) if matches!(s.ident.name.as_str(), "index" | "index_mut")))
                && !e.span.from_expansion()
                && self.observation(e).is_none()
            {
                let (kind, role) = match super::byte_calls::classify(tcx, ck, e) {
                    Some(role) => ("byte_call", role),
                    None => ("ordinary_call", "-"),
                };
                println!("{kind}\t{role}\t{}\t{}", location(tcx, e.span), location(tcx, e.span.shrink_to_hi()));
            }
            self.cow_item(e);
            self.projections(e);
            self.comparisons(e);
            if as_bytes && let Some(view) = self.uses.shared(ck.expr_ty(e)) {
                // A method call can take the exact same implicit Deref
                // through the projected shared handle. A function
                // argument of type &[u8] still needs an explicit edit.
                let method = matches!(tcx.parent_hir_node(e.hir_id),
                hir::Node::Expr(parent)
                    if matches!(parent.kind, ExprKind::MethodCall(_, receiver, ..) if receiver.hir_id == e.hir_id)
                    && ck.type_dependent_def_id(parent.hir_id).is_some_and(|d| {
                        let name = tcx.item_name(d);
                        !name.as_str().starts_with("__bald_") && !matches!(name.as_str(), "to_owned" | "clone_into")
                    }));
                let role = if method { "method_receiver" } else { "deref" };
                println!(
                    "{role}\t{}\t{}\t{}",
                    path(tcx, view),
                    location(tcx, e.span),
                    location(tcx, e.span.shrink_to_hi())
                );
            }
            let access = self.access(e);
            if let Some(a) = &access {
                println!(
                    "access\t{}\t{}\t{}\t{}\t{}",
                    path(tcx, a.family),
                    location(tcx, e.span),
                    location(tcx, e.span.shrink_to_hi()),
                    a.mode,
                    a.op
                );
            }
            if let ty::Ref(_, inner, hir::Mutability::Mut) = *ck.expr_ty(e).kind()
                && let ty::Adt(view, _) = *inner.kind()
                && self.uses.selected(view.did())
                && let ExprKind::Path(hir::QPath::Resolved(_, p)) = e.kind
                && let Res::Local(binding) = p.res
                && let hir::Node::Pat(pat) = tcx.hir_node(binding)
                && let hir::PatKind::Binding(_, _, name, _) = pat.kind
                && !self.transferred(e)
                && (ck
                    .expr_adjustments(e)
                    .iter()
                    .any(|a| matches!(a.target.kind(), ty::Ref(_, _, hir::Mutability::Mut)))
                    || self.mutable_reborrow(e.hir_id))
            {
                println!(
                    "mutable\t{}\t{}\t{}",
                    path(tcx, view.did()),
                    location(tcx, name.span),
                    location(tcx, name.span.shrink_to_hi())
                );
            }
            if access.is_none()
                && let ty::Ref(_, inner, _) = *ck.expr_ty(e).kind()
                && let ty::Adt(view, _) = *inner.kind()
                && self.uses.selected(view.did())
            {
                let callee = match e.kind {
                    ExprKind::MethodCall(_, receiver, _, _) => {
                        let receiver = ck.expr_ty(receiver);
                        let reference = receiver.is_ref() && self.uses.view(receiver.peel_refs()).is_none();
                        ck.type_dependent_def_id(e.hir_id).map(|d| (d, reference))
                    }
                    _ => None,
                };
                if let Some((id, reference)) = callee {
                    let name = path(tcx, id);
                    if matches!(
                        name.as_str(),
                        "core::borrow::Borrow::borrow"
                            | "core::borrow::BorrowMut::borrow_mut"
                            | "core::convert::AsRef::as_ref"
                            | "core::convert::AsMut::as_mut"
                    ) {
                        println!(
                            "borrow\t{}\t{}\t{}\t{}\t{}",
                            path(tcx, view.did()),
                            location(tcx, e.span),
                            location(tcx, e.span.shrink_to_hi()),
                            name,
                            reference
                        );
                    }
                }
            }
        }
        if let ExprKind::Index(receiver, ..) = e.kind
            && let ty::Adt(d, _) = *ck.expr_ty(e).kind()
            && self.uses.selected(d.did())
        {
            let mut target = ck.type_dependent_def_id(e.hir_id).map(|d| path(tcx, d)).unwrap_or_default();
            if self.uses.local.is_none() {
                if self.uses.shared(ck.expr_ty(receiver)) == Some(d.did()) {
                    target.push_str(if as_bytes { "/slice" } else { "/shared" });
                } else if self.uses.cow(ck.expr_ty(receiver).peel_refs()) == Some(d.did())
                    && ck.node_args(e.hir_id).types().next() == Some(ck.expr_ty(e))
                {
                    // Cow dereferences to this view. Always borrow the
                    // selected bytes, including when the vector is owned.
                    target.push_str(if as_bytes { "/cow_slice" } else { "/cow" });
                } else if let ty::Ref(_, t, hir::Mutability::Mut) = *ck.expr_ty(receiver).kind()
                    && t == ck.expr_ty(e)
                    && matches!(receiver.kind, ExprKind::Path(_))
                    && self.returned_range(e)
                {
                    target.push_str("/returned");
                }
            }
            println!(
                "index\t{}\t{}\t{}\t{}",
                path(tcx, d.did()),
                location(tcx, e.span),
                location(tcx, e.span.shrink_to_hi()),
                target
            );
        }
        if self.uses.local.is_some()
            && let ExprKind::Call(callee, _) = e.kind
            && let ty::Adt(cow, args) = *ck.expr_ty(e).kind()
            && path(tcx, cow.did()) == "alloc::borrow::Cow"
            && let Some(&ty::Adt(d, _)) = args.types().next().map(|t| t.kind())
            && self.uses.selected(d.did())
            && let ty::FnDef(target, _) = *ck.expr_ty(callee).kind()
            && path(tcx, target) == "core::convert::From::from"
        {
            println!(
                "cow_from\t{}\t{}\t{}",
                path(tcx, d.did()),
                location(tcx, callee.span),
                location(tcx, callee.span.shrink_to_hi())
            );
        }
        if let Some(id) = self.uses.shared(ck.expr_ty(e))
            && let hir::Node::Expr(parent) = tcx.parent_hir_node(e.hir_id)
        {
            // A shared carrier becomes a Copy value. Ordinary value parameters
            // still take it by value. A trait receiver passed by UFCS or a
            // borrowed map query needs a fresh borrow of that value.
            let arg = match parent.kind {
                ExprKind::Call(f, args) if args.iter().any(|a| a.hir_id == e.hir_id) => {
                    if let ty::FnDef(d, _) = *ck.expr_ty(f).kind() { Some(d) } else { None }
                }
                ExprKind::MethodCall(_, _, args, _) if args.iter().any(|a| a.hir_id == e.hir_id) => {
                    ck.type_dependent_def_id(parent.hir_id)
                }
                ExprKind::Index(_, index, _) if index.hir_id == e.hir_id && self.uses.local.is_none() => {
                    ck.type_dependent_def_id(parent.hir_id)
                }
                _ => None,
            };
            if let Some(d) = arg {
                let callee = if tcx.def_kind(d) == DefKind::AssocFn
                    && let parent = tcx.parent(d)
                    && matches!(tcx.def_kind(parent), DefKind::Impl { of_trait: false })
                    && let ty::Adt(adt, _) = *tcx.type_of(parent).instantiate_identity().skip_norm_wip().kind()
                {
                    format!("{}::{}", path(tcx, adt.did()), tcx.item_name(d))
                } else {
                    path(tcx, d)
                };
                // The same expression can be the key itself for insert,
                // or the borrowed query for get, indexing and removal.
                let query = match parent.kind {
                    ExprKind::MethodCall(_, receiver, [first, ..], _) if first.hir_id == e.hir_id => Some(receiver),
                    ExprKind::Call(_, [receiver, first, ..]) if first.hir_id == e.hir_id => Some(receiver),
                    ExprKind::Index(receiver, _, _) => Some(receiver),
                    _ => None,
                };
                if self.uses.local.is_none()
                    && tcx.def_kind(d) == DefKind::AssocFn
                    && matches!(
                        tcx.item_name(d).as_str(),
                        "get"
                            | "get_key_value"
                            | "contains"
                            | "contains_key"
                            | "get_mut"
                            | "remove"
                            | "remove_entry"
                            | "take"
                            | "split_off"
                            | "index"
                    )
                    && let Some(receiver) = query
                    && let ty::Adt(container, parameters) = *ck.expr_ty(receiver).peel_refs().kind()
                    && let collection = path(tcx, container.did())
                    && matches!(
                        collection.as_str(),
                        "std::collections::hash::map::HashMap"
                            | "std::collections::hash::set::HashSet"
                            | "alloc::collections::btree::map::BTreeMap"
                            | "alloc::collections::btree::set::BTreeSet"
                    )
                    && (callee == format!("{collection}::{}", tcx.item_name(d))
                        || callee == "core::ops::index::Index::index")
                    && let Some(key) = parameters.types().next()
                    && let ty::Ref(_, view, _) = *ck.expr_ty(e).kind()
                    && let Some(form) = (match *key.kind() {
                        ty::Adt(adt, _) if adt.did().krate == id.krate || key == ty::Ty::new_box(tcx, view) => {
                            Some(path(tcx, adt.did()))
                        }
                        ty::Ref(_, inner, hir::Mutability::Not) if inner == view => Some("shared".into()),
                        _ => None,
                    })
                {
                    println!(
                        "lookup\t{}\t{}\t{}\t{}::{}\t{}",
                        path(tcx, id),
                        location(tcx, e.span),
                        location(tcx, e.span.shrink_to_hi()),
                        collection,
                        tcx.item_name(d),
                        form
                    );
                }
                println!(
                    "argument\t{}\t{}\t{}\t{}\t{}",
                    path(tcx, id),
                    location(tcx, e.span),
                    location(tcx, e.span.shrink_to_hi()),
                    callee,
                    ck.expr_ty_adjusted(e)
                );
            }
        }
        intravisit::walk_expr(self, e);
    }
}

// A byte owner can be embedded alongside small tags and pointer-sized
// fields in a fixed footprint. Report the selected Rust layout, including
// the source order of every field that might run a destructor.
fn byte_owner<'t>(tcx: TyCtxt<'t>, t: ty::Ty<'t>) -> Option<DefId> {
    let ty::Adt(d, args) = *t.kind() else { return None };
    if d.did().is_local() || !args.is_empty() || !d.is_struct() || !d.repr().transparent() || d.has_dtor(tcx) {
        return None;
    }
    let [field] = d.non_enum_variant().fields.raw.as_slice() else { return None };
    let vec = tcx.type_of(field.did).instantiate_identity().skip_norm_wip();
    let ty::Adt(storage, params) = *vec.kind() else { return None };
    if !tcx.is_diagnostic_item(rustc_span::sym::Vec, storage.did())
        || params.type_at(0) != tcx.types.u8
        || !matches!(params.type_at(1).kind(),ty::Adt(a,_) if path(tcx,a.did())=="alloc::alloc::Global")
    {
        return None;
    }
    Some(d.did())
}

fn byte_layout(tcx: TyCtxt<'_>, id: DefId) -> Option<String> {
    if tcx.def_kind(id) != DefKind::Struct
        || tcx.def_kind(tcx.parent(id)) != DefKind::Mod
        || tcx.generics_of(id).count() != 0
    {
        return None;
    }
    let span = tcx.def_ident_span(id)?;
    let def = tcx.adt_def(id);
    if span.from_expansion()
        || def.repr().packed()
        || def.repr().c()
        || def.repr().align.is_some()
        || def.repr().transparent()
        || def.has_dtor(tcx)
    {
        return None;
    }
    let fields = &def.non_enum_variant().fields;
    let ty = |f: &ty::FieldDef| tcx.type_of(f.did).instantiate_identity().skip_norm_wip();
    let owner = fields.iter().find_map(|f| byte_owner(tcx, ty(f)))?;
    let env = ty::TypingEnv::fully_monomorphized();
    let layout = tcx.layout_of(env.as_query_input(tcx.type_of(id).instantiate_identity().skip_norm_wip())).ok()?;
    if !layout.is_sized() {
        return None;
    }
    let mut detail = Vec::new();
    let mut total = 0u64;
    let mut end = 0u64;
    let mut last_drop = None;
    for (n, f) in fields.iter().enumerate() {
        let value = ty(f);
        let shape = tcx.layout_of(env.as_query_input(value)).ok()?;
        let size = shape.size.bytes();
        let align = shape.align.abi.bytes();
        let offset = layout.fields.offset(n).bytes();
        if size == 0 || tcx.def_ident_span(f.did)?.from_expansion() {
            return None;
        }
        let drops = value.needs_drop(tcx, env);
        if drops && last_drop.replace(offset).is_some_and(|last| last >= offset) {
            return None;
        }
        total = total.checked_add(size)?;
        end = end.checked_next_multiple_of(align)?.checked_add(size)?;
        detail.push(format!("{}:{offset}:{size}:{align}:{drops}", f.name));
    }
    if end <= total || total != layout.size.bytes() {
        return None;
    }
    Some(format!(
        "byte_layout\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
        path(tcx, owner),
        location(tcx, span),
        location(tcx, span.shrink_to_hi()),
        tcx.item_name(id),
        total,
        layout.align.abi.bytes(),
        detail.join(",")
    ))
}

// Keep only active calls to core's size query on the exact type. A
// matching spelling inside a macro argument or a disabled const is
// insufficient. The client also requires the enclosing size equality.
struct SizeGuards<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    ck: &'tcx ty::TypeckResults<'tcx>,
    calls: &'a mut std::collections::BTreeMap<u32, Vec<String>>,
}
impl<'tcx> intravisit::Visitor<'tcx> for SizeGuards<'_, 'tcx> {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        let tcx = self.tcx;
        if let ExprKind::Call(f, []) = e.kind
            && let ty::FnDef(d, args) = *self.ck.expr_ty(f).kind()
            && tcx.lang_items().sized_trait().is_some_and(|core| core.krate == d.krate)
            && tcx.def_path(d).to_string_no_crate_verbose() == "::mem::size_of"
            && let ty::Adt(t, _) = *args.skip_binder().type_at(0).kind()
            && let Some(local) = t.did().as_local()
            && !e.span.from_expansion()
        {
            self.calls.entry(local.local_def_index.as_u32()).or_default().push(location(tcx, e.span));
        }
        intravisit::walk_expr(self, e);
    }
}

// Only a standard derive on this concrete definition authorizes
// forwarding that operation through a borrowed view in source order.
fn byte_layouts(tcx: TyCtxt<'_>) {
    let mut records = std::collections::BTreeMap::new();
    for item in tcx.hir_free_items() {
        let id = item.owner_id.to_def_id();
        if let Some(row) = byte_layout(tcx, id) {
            records.insert(id.index.as_u32(), (row, std::collections::BTreeSet::new()));
        }
    }
    if records.is_empty() {
        return;
    }
    let core = tcx.get_diagnostic_item(rustc_span::sym::From).map(|d| d.krate);
    for item in tcx.hir_free_items() {
        let id = item.owner_id.to_def_id();
        if matches!(tcx.def_kind(id), DefKind::Impl { of_trait: true })
            && let tr = tcx.impl_trait_ref(id).skip_binder()
            && let ty::Adt(ty, _) = *tr.self_ty().kind()
            && let Some((_, traits)) = ty.did().as_local().and_then(|id| records.get_mut(&id.local_def_index.as_u32()))
            && tcx.is_automatically_derived(id)
        {
            let mac = tcx.def_span(id).ctxt().outer_expn_data().macro_def_id;
            if Some(tr.def_id.krate) == core && mac.is_some_and(|m| Some(m.krate) == core) {
                traits.insert(tcx.item_name(tr.def_id).to_string());
            }
        }
    }
    let mut calls = std::collections::BTreeMap::new();
    for id in tcx.hir_body_owners() {
        if tcx.def_kind(id) == DefKind::Const && tcx.has_typeck_results(id) {
            let mut v = SizeGuards { tcx, ck: tcx.typeck(id), calls: &mut calls };
            intravisit::Visitor::visit_body(&mut v, tcx.hir_body_owned_by(id));
        }
    }
    for (key, (row, traits)) in records {
        if let Some([guard]) = calls.get(&key).map(Vec::as_slice) {
            println!("{row}\t{}\t{}\t{guard}", tcx.sess.opts.test, traits.into_iter().collect::<Vec<_>>().join(","));
        }
    }
}

// The copy-on-write storage projection can delegate to the standard
// Cow<[u8]> only for a transparent Vec<u8> owner without a destructor.
// Identify its transfer and reborrow routines by signature first. The
// source pass checks each body before using these routines.
fn vector_owner(tcx: TyCtxt<'_>, imp: DefId) -> Option<DefId> {
    let view = tcx.impl_trait_ref(imp).skip_binder().self_ty();
    let item =
        tcx.associated_items(imp).in_definition_order().find(|item| tcx.def_kind(item.def_id) == DefKind::AssocTy)?;
    let owned = tcx.type_of(item.def_id).instantiate_identity().skip_norm_wip();
    let ty::Adt(adt, args) = *owned.kind() else { return None };
    if !adt.did().is_local() || !args.is_empty() || !adt.is_struct() || !adt.repr().transparent() || adt.has_dtor(tcx) {
        return None;
    }
    let [field] = adt.non_enum_variant().fields.raw.as_slice() else { return None };
    let vec = tcx.type_of(field.did).instantiate_identity().skip_norm_wip();
    let ty::Adt(storage, params) = *vec.kind() else { return None };
    if path(tcx, storage.did()) != "alloc::vec::Vec"
        || params.type_at(0) != tcx.types.u8
        || !matches!(params.type_at(1).kind(),ty::Adt(allocator,_) if path(tcx,allocator.did())=="alloc::alloc::Global")
    {
        return None;
    }
    let env = ty::TypingEnv::fully_monomorphized();
    let l = tcx.layout_of(env.as_query_input(owned)).ok()?;
    let v = tcx.layout_of(env.as_query_input(vec)).ok()?;
    if l.size != v.size || l.align != v.align || l.backend_repr != v.backend_repr {
        return None;
    }
    let name = tcx.item_name(adt.did());
    println!(
        "vector_owner\t{}\t{name}\t{}\t{}\t{}\t{}",
        location(tcx, tcx.def_ident_span(adt.did())?),
        field.name,
        l.size.bytes(),
        l.align.abi.bytes(),
        path(tcx, adt.did())
    );
    for &id in tcx.inherent_impls(adt.did()) {
        for method in tcx.associated_items(id).in_definition_order() {
            let d = method.def_id;
            if tcx.def_kind(d) != DefKind::AssocFn {
                continue;
            }
            let sig = tcx.fn_sig(d).instantiate_identity().skip_norm_wip().skip_binder();
            let [arg] = *sig.inputs() else { continue };
            let out = sig.output();
            let role = if arg == vec && out == owned {
                "wrap"
            } else if arg == owned && out == vec {
                "unwrap"
            } else if matches!((arg.kind(),out.kind()),(ty::Ref(a,s,hir::Mutability::Mut),ty::Ref(b,t,hir::Mutability::Mut)) if *s==vec && *t==owned && a==b)
            {
                "mutable"
            } else if matches!((arg.kind(),out.kind()),(ty::Ref(a,s,hir::Mutability::Not),ty::Ref(b,t,hir::Mutability::Not)) if *s==vec && *t==owned && a==b)
            {
                "shared"
            } else if matches!((arg.kind(),out.kind()),(ty::Ref(a,s,hir::Mutability::Not),ty::Ref(b,t,hir::Mutability::Not)) if *s==owned && *t==view && a==b)
            {
                "view"
            } else if matches!((arg.kind(),out.kind()),(ty::Ref(a,s,hir::Mutability::Not),ty::Ref(b,t,hir::Mutability::Not)) if *s==owned && *t==ty::Ty::new_slice(tcx,tcx.types.u8) && a==b)
            {
                "bytes"
            } else {
                continue;
            };
            println!("vector_op\t{role}\t{}\t{}", tcx.item_name(d), location(tcx, tcx.def_ident_span(d)?));
        }
    }
    Some(adt.did())
}

// A slice copy into the byte owner is not a growable buffer operation.
// Record the direct argument of the constructor, including its original
// receiver type. A method selected through another Deref is not evidence.
fn owner_copy(tcx: TyCtxt<'_>, imp: DefId, span: rustc_span::Span, view: DefId, owner: Option<DefId>) -> Option<()> {
    let tr = tcx.impl_trait_ref(imp).skip_binder();
    if !tcx.is_diagnostic_item(rustc_span::sym::From, tr.def_id) || span.from_expansion() {
        return None;
    }
    let bytes = ty::Ty::new_slice(tcx, tcx.types.u8);
    if let Some(owner) = owner {
        let ty::Ref(_, source, hir::Mutability::Not) = *tr.args.types().nth(1)?.kind() else { return None };
        if !matches!(tr.self_ty().kind(), ty::Adt(d, _) if d.did() == owner)
            || source != bytes && !source.is_str() && !matches!(source.kind(), ty::Adt(d, _) if d.did() == view)
        {
            return None;
        }
    }
    let f = tcx.associated_items(imp).in_definition_order().next()?.def_id.as_local()?;
    if tcx.def_kind(f) != DefKind::AssocFn {
        return None;
    }
    let ExprKind::Block(body, None) = tcx.hir_body_owned_by(f).value.kind else { return None };
    let ExprKind::Call(_, [copy]) = body.expr?.kind else { return None };
    let ExprKind::MethodCall(_, receiver, [], _) = copy.kind else { return None };
    let ck = tcx.typeck(f);
    let method = ck.type_dependent_def_id(copy.hir_id)?;
    let inherent = tcx.inherent_impl_of_assoc(method)?;
    if !body.stmts.is_empty()
        || copy.span.from_expansion()
        || receiver.span.from_expansion()
        || copy.span.lo() != receiver.span.lo()
        || method.krate != tcx.get_diagnostic_item(rustc_span::sym::Vec)?.krate
        || !matches!(tcx.type_of(inherent).instantiate_identity().skip_norm_wip().kind(), ty::Slice(_))
        || operand(tcx, view, owner, ck.expr_ty(copy))? != "Vec<u8>"
    {
        return None;
    }
    if owner.is_none() {
        // Recheck the generated from/into_vec pair. Neither a trait
        // method nor a coercion from a custom view can stand in for it.
        let ExprKind::Call(func, [input]) = receiver.kind else { return None };
        let ty::FnDef(from, _) = *ck.expr_ty(func).kind() else { return None };
        let ty::Adt(adt, args) = *ck.expr_ty(receiver).kind() else { return None };
        if tcx.item_name(method).as_str() == "into_vec"
            && adt.is_box()
            && args.type_at(0) == bytes
            && matches!(args.type_at(1).kind(),ty::Adt(d,_) if path(tcx,d.did()) == "alloc::alloc::Global")
            && ck.expr_ty_adjusted(receiver) == ck.expr_ty(receiver)
            && matches!(*ck.expr_ty(input).kind(), ty::Ref(_, t, hir::Mutability::Not) if t == bytes)
            && ck.expr_ty(input) == ck.expr_ty_adjusted(input)
            && path(tcx, from) == "core::convert::From::from"
            && tcx.parent(from) == tr.def_id
        {
            println!("checked_copy\t{}", location(tcx, copy.span));
        }
        return None;
    }
    if tcx.item_name(method).as_str() != "to_vec"
        || !matches!(*ck.expr_ty_adjusted(receiver).kind(), ty::Ref(_, t, hir::Mutability::Not) if t == bytes)
    {
        return None;
    }
    let kind = match *ck.expr_ty(receiver).kind() {
        ty::Ref(_, t, hir::Mutability::Not) if t == bytes => "slice",
        ty::Slice(t) if t == tcx.types.u8 => {
            let ExprKind::Field(base, _) = receiver.kind else { return None };
            let ty::Ref(_, t, hir::Mutability::Not) = *ck.expr_ty(base).kind() else { return None };
            if !matches!(t.kind(), ty::Adt(d, _) if d.did() == view) {
                return None;
            }
            "field"
        }
        _ => return None,
    };
    println!(
        "owner_copy\t{kind}\t{}\t{}\t{}\t{}",
        location(tcx, span),
        location(tcx, copy.span),
        location(tcx, receiver.span.shrink_to_hi()),
        location(tcx, copy.span.shrink_to_hi())
    );
    Some(())
}

// The standard Cow<[u8]> can perform the owner's lazy copy only if
// borrowing and copying use the complete vector, with no other effect.
fn cow_operation(tcx: TyCtxt<'_>, imp: DefId, view: DefId, owner: DefId) -> Option<&'static str> {
    let tr = tcx.impl_trait_ref(imp).skip_binder();
    let ty::Adt(t, args) = *tr.self_ty().kind() else { return None };
    if path(tcx, t.did()) == "alloc::borrow::Cow" && matches!(args.types().next()?.kind(),ty::Adt(d,_) if d.did()==view)
    {
        return Some("required");
    }
    if t.did() != owner {
        return None;
    }
    let other = tr.args.types().nth(1)?;
    match (path(tcx, tr.def_id).as_str(), other.kind()) {
        ("core::convert::From", ty::Ref(_, t, hir::Mutability::Not)) if matches!(t.kind(),ty::Adt(d,_) if d.did()==view) => {
            Some("copy")
        }
        ("core::convert::From", ty::Adt(_, _)) if operand(tcx, view, Some(owner), other)?.as_str() == "Vec<u8>" => {
            Some("from_vec")
        }
        ("core::borrow::Borrow", ty::Adt(d, _)) if d.did() == view => Some("borrow"),
        ("core::borrow::Borrow", ty::Slice(t)) if *t == tcx.types.u8 => Some("key"),
        _ => None,
    }
}

// Reconstruct the short macro operands from the resolved types. In
// particular, a second type with the same spelling as the byte owner
// must never be folded with it.
fn operand<'tcx>(tcx: TyCtxt<'tcx>, view: DefId, owner: Option<DefId>, ty: ty::Ty<'tcx>) -> Option<String> {
    Some(match *ty.kind() {
        ty::Ref(_, t, hir::Mutability::Not) => format!("&'a {}", operand(tcx, view, owner, t)?),
        ty::Slice(t) if t == tcx.types.u8 => "[u8]".into(),
        ty::Array(t, n) if t == tcx.types.u8 => format!("[u8;{n}]"),
        ty::Str => "str".into(),
        ty::Adt(d, _) if d.did() == view || Some(d.did()) == owner => tcx.item_name(d.did()).to_string(),
        ty::Adt(d, args) => match path(tcx, d.did()).as_str() {
            "alloc::vec::Vec"
                if args.type_at(0) == tcx.types.u8
                    && matches!(args.type_at(1).kind(),ty::Adt(a,_) if path(tcx,a.did())=="alloc::alloc::Global") =>
            {
                "Vec<u8>".into()
            }
            "alloc::string::String" => "String".into(),
            "alloc::borrow::Cow" => format!("Cow<'a,{}>", operand(tcx, view, owner, args.types().next()?)?),
            _ => return None,
        },
        _ => return None,
    })
}

fn signature(tcx: TyCtxt<'_>, imp: DefId, view: DefId, owner: Option<DefId>) -> Option<String> {
    let tr = tcx.impl_trait_ref(imp).skip_binder();
    // Rust's blanket implementations forward AsRef / AsMut through
    // references to unsized types too. In the Rust dialect the concrete
    // str and slice cases need their own implementations. Resolve the
    // referent here, including aliases and locally shadowed type names.
    if matches!(path(tcx, tr.def_id).as_str(), "core::convert::AsRef" | "core::convert::AsMut")
        && matches!(tr.args.type_at(1).kind(),ty::Adt(t,_) if t.did()==view)
        && matches!(tr.self_ty().kind(), ty::Str | ty::Slice(_))
    {
        return operand(tcx, view, owner, tr.self_ty());
    }
    let mut types = tr.args.types();
    let left = operand(tcx, view, owner, types.next()?)?;
    let right = operand(tcx, view, owner, types.next()?)?;
    let mac = tcx.def_span(imp).ctxt().outer_expn_data().macro_def_id?;
    if !mac.is_local() || types.next().is_some() {
        return None;
    }
    let decl = location(tcx, tcx.def_ident_span(mac)?);
    Some(format!("{decl}|{left}|{right}"))
}

struct Delegation<'tcx> {
    tcx: TyCtxt<'tcx>,
    ck: &'tcx ty::TypeckResults<'tcx>,
    targets: Vec<String>,
    debug: bool,
}

impl<'tcx> Delegation<'tcx> {
    // Only specialize a standard character escape used directly in
    // write! on the formatter. The EscapeDebug iterator itself must
    // never escape this expression, even under an imported alias.
    fn scalar_write(&self, e: &'tcx hir::Expr<'tcx>, d: DefId) -> Option<()> {
        let tcx = self.tcx;
        let core = tcx.get_diagnostic_item(rustc_span::sym::From)?.krate;
        if d.krate != core
            || tcx.item_name(d).as_str() != "escape_debug"
            || tcx.type_of(tcx.inherent_impl_of_assoc(d)?).instantiate_identity().skip_norm_wip() != tcx.types.char
        {
            return None;
        }
        let ExprKind::MethodCall(_, arg, [], _) = e.kind else { return None };
        let local = |v: &hir::Expr<'_>| {
            !v.span.from_expansion()
                && matches!(v.kind, ExprKind::Path(hir::QPath::Resolved(None,p)) if matches!(p.res,Res::Local(_)))
        };
        let call = tcx.hir_parent_iter(e.hir_id).find_map(|(_, node)| {
            let hir::Node::Expr(expr) = node else { return None };
            matches!(expr.kind, ExprKind::MethodCall(..)).then_some(expr)
        })?;
        let ExprKind::MethodCall(_, writer, [_], _) = call.kind else { return None };
        let method = self.ck.type_dependent_def_id(call.hir_id)?;
        let exp = call.span.ctxt().outer_expn_data();
        let mac = exp.macro_def_id?;
        let span = exp.call_site;
        let ty::Ref(_, dest, hir::Mutability::Mut) = *self.ck.expr_ty(writer).kind() else { return None };
        if !e.span.from_expansion()
            && !span.from_expansion()
            && span.contains(e.span)
            && local(arg)
            && local(writer)
            && self.ck.expr_ty(arg) == tcx.types.char
            && self.ck.expr_ty_adjusted(arg) == tcx.types.char
            && self.ck.expr_ty(writer) == self.ck.expr_ty_adjusted(writer)
            && mac.krate == core
            && tcx.item_name(mac).as_str() == "write"
            && method.krate == core
            && tcx.item_name(method).as_str() == "write_fmt"
            && tcx.inherent_impl_of_assoc(method).is_some()
            && matches!(dest.kind(),ty::Adt(a,_) if a.did().krate == core && path(tcx,a.did())=="core::fmt::Formatter")
        {
            let (major, minor, patch) = char::UNICODE_VERSION;
            println!(
                "debug_scalar\t{major}.{minor}.{patch}\t{}\t{}\t{}\t{}",
                location(tcx, span),
                location(tcx, span.shrink_to_hi()),
                location(tcx, e.span),
                location(tcx, e.span.shrink_to_hi())
            );
        }
        Some(())
    }
}
impl<'tcx> intravisit::Visitor<'tcx> for Delegation<'tcx> {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        let target = match e.kind {
            ExprKind::MethodCall(..) => self.ck.type_dependent_def_id(e.hir_id),
            ExprKind::Call(f, _) => match *self.ck.expr_ty(f).kind() {
                ty::FnDef(d, _) => Some(d),
                _ => None,
            },
            _ => None,
        };
        if let Some(d) = target {
            let tcx = self.tcx;
            if self.debug {
                self.scalar_write(e, d);
            }
            let mut name = path(tcx, d);
            if let ExprKind::Call(_, args) = e.kind
                && matches!(name.as_str(), "core::cmp::PartialEq::eq" | "core::cmp::PartialOrd::partial_cmp")
                && args.len() == 2
                && args.iter().all(|a| {
                    self.ck.expr_ty(a) == self.ck.expr_ty_adjusted(a)
                        && matches!(*self.ck.expr_ty(a).kind(),
                            ty::Ref(_, t, hir::Mutability::Not) if t == ty::Ty::new_slice(tcx,tcx.types.u8))
                })
            {
                name.push_str("<[u8]>");
            }
            if tcx.def_kind(d) == DefKind::AssocFn
                && let parent = tcx.parent(d)
                && matches!(tcx.def_kind(parent), DefKind::Impl { of_trait: false })
                && let ty::Adt(adt, _) = *tcx.type_of(parent).instantiate_identity().skip_norm_wip().kind()
            {
                name = format!("{}::{}", path(tcx, adt.did()), tcx.item_name(d));
            }
            if let ExprKind::MethodCall(_, receiver, [], _) = e.kind
                && let ty::Ref(_, t, hir::Mutability::Mut) = *self.ck.expr_ty_adjusted(receiver).kind()
                && t == ty::Ty::new_slice(tcx, tcx.types.u8)
                && self.ck.expr_ty(e) == self.ck.expr_ty_adjusted(receiver)
            {
                name.push_str("<&mut [u8]>");
            }
            self.targets.push(name);
        }
        intravisit::walk_expr(self, e);
    }
}

// The byte carrier stores Cow<[u8]>. Before lifting an operation on
// Cow<T>, check how this compiler's alloc actually dispatches it. In
// particular, Default and formatting are allowed to observe T::Owned.
fn cow_dispatch<'tcx>(tcx: TyCtxt<'tcx>, tr: DefId) -> Option<()> {
    use rustc_middle::mir::{
        self, Operand, ProjectionElem as P, Rvalue, StatementKind as S, TerminatorKind as K, UnwindAction as U,
    };
    let cow = tcx.get_diagnostic_item(rustc_span::sym::Cow)?;
    let mut impls = tcx.all_impls(tr).filter(|&imp| {
        imp.krate == cow.krate
            && matches!(*tcx.type_of(imp).instantiate_identity().skip_norm_wip().kind(), ty::Adt(d,_) if d.did() == cow)
    });
    let imp = impls.next()?;
    let mut items = tcx.associated_items(imp).in_definition_order();
    let method = items.next()?;
    let id = method.def_id;
    if impls.next().is_some() || items.next().is_some() || !tcx.is_mir_available(id) || !tcx.promoted_mir(id).is_empty()
    {
        return None;
    }
    let ty::Adt(adt, types) = *tcx.type_of(imp).instantiate_identity().skip_norm_wip().kind() else { return None };
    let borrowed = types.types().next()?;
    let mir = tcx.optimized_mir(id);
    let blocks = &mir.basic_blocks;
    let start = &blocks[mir::START_BLOCK];
    let dispatch = |op: &Operand<'tcx>, owned: bool| {
        let (callee, args) = op.const_fn_def()?;
        if method.trait_item_def_id() != Some(callee) || args.len() != 1 {
            return None;
        }
        let subject = args.type_at(0);
        if !owned {
            return (subject == borrowed).then_some(());
        }
        let ty::Alias(_, ty::AliasTy { kind: ty::Projection { def_id }, args, .. }) = *subject.kind() else {
            return None;
        };
        let copy = tcx.get_diagnostic_item(rustc_span::sym::to_owned_method)?;
        (args.len() == 1
            && args.type_at(0) == borrowed
            && tcx.trait_of_assoc(def_id)? == tcx.trait_of_assoc(copy)?
            && tcx.item_name(def_id).as_str() == "Owned")
            .then_some(())
    };
    if tcx.is_diagnostic_item(rustc_span::sym::Default, tr) {
        let [live] = start.statements.as_slice() else { return None };
        let S::StorageLive(tmp) = live.kind else { return None };
        let K::Call { func, args, destination, target: Some(next), unwind: U::Continue, .. } = &start.terminator().kind
        else {
            return None;
        };
        dispatch(func, true)?;
        let end = &blocks[*next];
        let [assign, dead] = end.statements.as_slice() else { return None };
        let S::Assign(pair) = &assign.kind else { return None };
        let Rvalue::Aggregate(kind, fields) = &pair.1 else { return None };
        let mir::AggregateKind::Adt(d, v, _, None, None) = **kind else { return None };
        return (mir.arg_count == 0
            && blocks.len() == 2
            && args.is_empty()
            && destination.as_local() == Some(tmp)
            && pair.0.as_local() == Some(mir::RETURN_PLACE)
            && d == cow
            && adt.variant(v).name.as_str() == "Owned"
            && fields.len() == 1
            && matches!(fields.iter().next()?,Operand::Move(p) if p.as_local()==Some(tmp))
            && matches!(dead.kind,S::StorageDead(l) if l==tmp)
            && matches!(end.terminator().kind, K::Return))
        .then_some(());
    }
    // Formatting switches on the actual discriminant. Each arm passes
    // exactly its own field and the original formatter to the same trait.
    let [read] = start.statements.as_slice() else { return None };
    let S::Assign(discr) = &read.kind else { return None };
    let Rvalue::Discriminant(place) = discr.1 else { return None };
    let K::SwitchInt { discr: Operand::Move(tag), targets } = &start.terminator().kind else { return None };
    if mir.arg_count != 2
        || blocks.len() != 7
        || place.local.as_usize() != 1
        || !matches!(place.projection[..], [P::Deref])
        || *tag != discr.0
        || targets.iter().count() != 2
        || !matches!(blocks[targets.otherwise()].terminator().kind, K::Unreachable)
    {
        return None;
    }
    for (value, target) in targets.iter() {
        let arm = &blocks[target];
        let [live, field] = arm.statements.as_slice() else { return None };
        let S::StorageLive(tmp) = live.kind else { return None };
        let S::Assign(pair) = &field.kind else { return None };
        let (source, owned) = match pair.1 {
            Rvalue::Use(Operand::Copy(p), _) => (p, false),
            Rvalue::Ref(_, mir::BorrowKind::Shared, p) => (p, true),
            _ => return None,
        };
        let [P::Deref, P::Downcast(_, variant), P::Field(index, _)] = source.projection[..] else { return None };
        let K::Call { func, args, destination, target: Some(next), unwind: U::Continue, .. } = &arm.terminator().kind
        else {
            return None;
        };
        dispatch(func, owned)?;
        let [payload, formatter] = args.as_ref() else { return None };
        let finish = &blocks[*next];
        let [dead] = finish.statements.as_slice() else { return None };
        let K::Goto { target: end } = finish.terminator().kind else { return None };
        if pair.0.as_local() != Some(tmp)
            || source.local != place.local
            || index.as_usize() != 0
            || adt.discriminant_for_variant(tcx, variant).val != value
            || adt.variant(variant).name.as_str() != if owned { "Owned" } else { "Borrowed" }
            || !matches!(payload.node,Operand::Move(p) if p.as_local()==Some(tmp))
            || !matches!(formatter.node,Operand::Move(p) if p.as_local()?.as_usize()==2)
            || destination.as_local() != Some(mir::RETURN_PLACE)
            || !matches!(dead.kind,S::StorageDead(l) if l==tmp)
            || !blocks[end].statements.is_empty()
            || !matches!(blocks[end].terminator().kind, K::Return)
        {
            return None;
        }
    }
    Some(())
}

// A Cow stores a reference in its Borrowed arm. It must call the
// *referent's* ToOwned on that arm only. Recover the two arm operations
// from alloc MIR before specializing them to a by-value byte carrier.
// In particular, the materialization in to_mut must precede the drop.
fn cow_materialization<'tcx>(tcx: TyCtxt<'tcx>, name: &str) -> Option<&'static str> {
    use rustc_middle::mir::{
        self, Operand, ProjectionElem as P, Rvalue, StatementKind as S, TerminatorKind as K, UnwindAction as U,
    };
    let mutable = name == "to_mut";
    let cow = tcx.get_diagnostic_item(rustc_span::sym::Cow)?;
    let mut methods = tcx
        .inherent_impls(cow)
        .iter()
        .flat_map(|&imp| tcx.associated_items(imp).in_definition_order())
        .map(|i| i.def_id)
        .filter(|&id| tcx.def_kind(id) == DefKind::AssocFn && tcx.item_name(id).as_str() == name);
    let id = methods.next()?;
    if methods.next().is_some() || !tcx.is_mir_available(id) || !tcx.promoted_mir(id).is_empty() {
        return None;
    }
    let ty::Adt(adt, types) = *tcx.type_of(tcx.parent(id)).instantiate_identity().skip_norm_wip().kind() else {
        return None;
    };
    let mir = tcx.optimized_mir(id);
    let blocks = &mir.basic_blocks;
    if mir.arg_count != 1 || blocks.len() != if mutable { 10 } else { 6 } {
        return None;
    }
    let variant = |name: &str| adt.variants().iter_enumerated().find(|(_, v)| v.name.as_str() == name).map(|(i, _)| i);
    let borrowed = variant("Borrowed")?;
    let owned = variant("Owned")?;
    let arms = |block: mir::BasicBlock, offset: usize| {
        let b = &blocks[block];
        let [read] = b.statements.get(offset..)? else { return None };
        let S::Assign(pair) = &read.kind else { return None };
        let Rvalue::Discriminant(place) = pair.1 else { return None };
        let K::SwitchInt { discr: Operand::Move(tag), targets } = &b.terminator().kind else { return None };
        let unreachable = &blocks[targets.otherwise()];
        if pair.0.as_local().is_none()
            || *tag != pair.0
            || place.local.as_usize() != 1
            || !matches!((mutable, &place.projection[..]), (true, [P::Deref]) | (false, []))
            || targets.iter().count() != 2
            || !unreachable.statements.is_empty()
            || !matches!(unreachable.terminator().kind, K::Unreachable)
        {
            return None;
        }
        let arm = |v| targets.iter().find(|(i, _)| *i == adt.discriminant_for_variant(tcx, v).val).map(|(_, bb)| bb);
        Some((place, arm(borrowed)?, arm(owned)?))
    };
    let (place, copy, moved) = arms(mir::START_BLOCK, 0)?;
    let field = |p: mir::Place<'tcx>, expected| {
        p.local == place.local
            && p.projection.starts_with(place.projection)
            && matches!(p.projection.get(place.projection.len()..),
            Some([P::Downcast(_,v),P::Field(i,_)]) if *v==expected && i.as_usize()==0)
    };
    let output = |s: &mir::Statement<'tcx>| {
        let S::Assign(pair) = &s.kind else { return None };
        let source = match pair.1 {
            Rvalue::Use(Operand::Move(p), _) if !mutable => p,
            Rvalue::Ref(_, mir::BorrowKind::Mut { .. }, p) if mutable => p,
            _ => return None,
        };
        (pair.0.as_local() == Some(mir::RETURN_PLACE) && field(source, owned)).then_some(())
    };
    let [direct] = blocks[moved].statements.as_slice() else { return None };
    output(direct)?;
    let K::Goto { target: end } = blocks[moved].terminator().kind else { return None };
    if !blocks[end].statements.is_empty() || !matches!(blocks[end].terminator().kind, K::Return) {
        return None;
    }
    let b = &blocks[copy];
    let [live, load, rest @ ..] = b.statements.as_slice() else { return None };
    let S::StorageLive(tmp) = live.kind else { return None };
    let S::Assign(pair) = &load.kind else { return None };
    let Rvalue::Use(Operand::Copy(source), _) = pair.1 else { return None };
    let K::Call { func, args, destination, target: Some(next), unwind: U::Continue, .. } = &b.terminator().kind else {
        return None;
    };
    let [arg] = args.as_ref() else { return None };
    let (method, substs) = func.const_fn_def()?;
    if pair.0.as_local() != Some(tmp)
        || !field(source, borrowed)
        || !tcx.is_diagnostic_item(rustc_span::sym::to_owned_method, method)
        || substs.len() != 1
        || substs.type_at(0) != types.types().next()?
        || !matches!(arg.node,Operand::Move(p) if p.as_local()==Some(tmp))
    {
        return None;
    }
    let next = &blocks[*next];
    if !mutable {
        let [dead] = next.statements.as_slice() else { return None };
        return (rest.is_empty()
            && destination.as_local() == Some(mir::RETURN_PLACE)
            && matches!(dead.kind,S::StorageDead(t) if t==tmp)
            && matches!(next.terminator().kind,K::Goto{target} if target==end))
        .then_some("Borrowed:to_owned,Owned:move");
    }
    let [a, b] = rest else { return None };
    let S::StorageLive(replacement) = a.kind else { return None };
    let S::StorageLive(value) = b.kind else { return None };
    let [build, dead] = next.statements.as_slice() else { return None };
    let S::Assign(pair) = &build.kind else { return None };
    let Rvalue::Aggregate(kind, fields) = &pair.1 else { return None };
    let mir::AggregateKind::Adt(d, v, _, None, None) = **kind else { return None };
    let K::Drop { place: old, target, unwind: U::Cleanup(cleanup), .. } = next.terminator().kind else { return None };
    if old != place
        || pair.0.as_local() != Some(replacement)
        || destination.as_local() != Some(value)
        || d != cow
        || v != owned
        || fields.len() != 1
        || !matches!(fields.iter().next()?,Operand::Move(p) if p.as_local()==Some(value))
        || !matches!(dead.kind,S::StorageDead(t) if t==value)
    {
        return None;
    }
    let [store, dead, _] = blocks[target].statements.as_slice() else { return None };
    let [unwind] = blocks[cleanup].statements.as_slice() else { return None };
    for assign in [store, unwind] {
        let S::Assign(pair) = &assign.kind else { return None };
        if pair.0 != place || !matches!(pair.1,Rvalue::Use(Operand::Move(p),_) if p.as_local()==Some(replacement)) {
            return None;
        }
    }
    let (_, _, project) = arms(target, 2)?;
    let [reference, drop] = blocks[project].statements.as_slice() else { return None };
    output(reference)?;
    (matches!(dead.kind,S::StorageDead(t) if t==replacement)
        && matches!(blocks[cleanup].terminator().kind, K::UnwindResume)
        && matches!(drop.kind,S::StorageDead(t) if t==tmp)
        && matches!(blocks[project].terminator().kind,K::Goto{target} if target==end))
    .then_some("Borrowed:replace(to_owned),Owned:mut")
}

// A Copy view would select the blanket ToOwned impl and clone the
// reference. Recover the *actual* default of the original implementation
// before lifting clone_into. Check the matching Clone default in the
// opposite argument order. Both require the same assignment on the
// return and cleanup edges.
fn default_assignment(tcx: TyCtxt<'_>, tr: DefId) -> Option<()> {
    use rustc_middle::mir::{self, Operand, Rvalue, StatementKind as S, TerminatorKind as K, UnwindAction as U};
    let (assignment, copy, source, target_arg) = match path(tcx, tr).as_str() {
        "alloc::borrow::ToOwned" => ("alloc::borrow::ToOwned::clone_into", "alloc::borrow::ToOwned::to_owned", 1, 2),
        "core::clone::Clone" => ("core::clone::Clone::clone_from", "core::clone::Clone::clone", 2, 1),
        _ => return None,
    };
    let id = tcx.associated_items(tr).in_definition_order().map(|a| a.def_id).find(|&m| path(tcx, m) == assignment)?;
    if id.is_local() || !tcx.is_mir_available(id) || !tcx.promoted_mir(id).is_empty() {
        return None;
    }
    let mir = tcx.optimized_mir(id);
    let blocks = &mir.basic_blocks;
    if mir.arg_count != 2 || mir.local_decls.len() != 4 || blocks.len() != 4 {
        return None;
    }
    let start = &blocks[mir::START_BLOCK];
    let [live] = start.statements.as_slice() else { return None };
    let S::StorageLive(temp) = live.kind else { return None };
    let K::Call { func, args, destination, target: Some(next), unwind: U::Continue, .. } = &start.terminator().kind
    else {
        return None;
    };
    let [arg] = args.as_ref() else { return None };
    let (method, types) = func.const_fn_def()?;
    if path(tcx, method) != copy
        || types != ty::GenericArgs::identity_for_item(tcx, method)
        || !matches!(arg.node,Operand::Move(p) if p.as_local()?.as_usize()==source)
        || temp.as_usize() != 3
        || destination.as_local() != Some(temp)
        || next.as_usize() != 1
    {
        return None;
    }
    let drop = &blocks[*next];
    let K::Drop { place, target, unwind: U::Cleanup(cleanup), .. } = drop.terminator().kind else { return None };
    if !drop.statements.is_empty()
        || place.local.as_usize() != target_arg
        || !matches!(place.projection[..], [mir::ProjectionElem::Deref])
        || target.as_usize() != 2
        || cleanup.as_usize() != 3
    {
        return None;
    }
    let ret = &blocks[target];
    let exit = &blocks[cleanup];
    let [store, dead] = ret.statements.as_slice() else { return None };
    let [unwind] = exit.statements.as_slice() else { return None };
    for statement in [store, unwind] {
        let S::Assign(pair) = &statement.kind else { return None };
        if pair.0 != place || !matches!(pair.1,Rvalue::Use(Operand::Move(p),_) if p.as_local()==Some(temp)) {
            return None;
        }
    }
    (matches!(dead.kind,S::StorageDead(v) if v==temp)
        && matches!(ret.terminator().kind, K::Return)
        && exit.is_cleanup
        && matches!(exit.terminator().kind, K::UnwindResume))
    .then_some(())
}

fn delegation(tcx: TyCtxt<'_>, imp: DefId) -> String {
    let mut members = Vec::new();
    let tr = tcx.impl_trait_ref(imp).skip_binder().def_id;
    let debug = path(tcx, tr) == "core::fmt::Debug";
    for item in tcx.associated_items(imp).in_definition_order() {
        let owner = item.def_id.expect_local();
        if tcx.def_kind(owner) == DefKind::AssocFn {
            let mut calls = Delegation { tcx, ck: tcx.typeck(owner), targets: vec![], debug };
            intravisit::Visitor::visit_body(&mut calls, tcx.hir_body_owned_by(owner));
            members.push(calls.targets.join(","));
        }
    }
    if path(tcx, tr) == "alloc::borrow::ToOwned" && default_assignment(tcx, tr).is_some() {
        members.push("*target=self.to_owned()".into());
    }
    members.join("|")
}

impl Callbacks for Inspect {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let root = tcx.hir_free_items().map(|i| i.owner_id.to_def_id()).find(|&id| {
            matches!(tcx.def_kind(id), DefKind::Struct | DefKind::Enum)
                && tcx.def_path(id).to_string_no_crate_verbose() == self.0
        });
        if let Some(id) = root {
            if slice_owner::exported(tcx, id).is_none() {
                return Compilation::Stop;
            }
            if tcx.def_kind(id) == DefKind::Enum {
                for i in tcx.hir_free_items() {
                    let imp = i.owner_id.to_def_id();
                    if matches!(tcx.def_kind(imp), DefKind::Impl { of_trait: true }) {
                        owner_copy(tcx, imp, tcx.hir_item(i).span, id, None);
                    }
                }
                println!("complete");
                return Compilation::Stop;
            }
            println!("public\t{}", path(tcx, id));
            let owner = tcx.hir_free_items().find_map(|i| {
                let imp = i.owner_id.to_def_id();
                if !matches!(tcx.def_kind(imp), DefKind::Impl { of_trait: true }) {
                    return None;
                }
                let tr = tcx.impl_trait_ref(imp).skip_binder();
                if path(tcx, tr.def_id) == "alloc::borrow::ToOwned"
                    && matches!(tr.self_ty().kind(), ty::Adt(t,_) if t.did()==id)
                {
                    let found = vector_owner(tcx, imp);
                    if found.is_none() {
                        println!("unsupported\tunsupported byte vector owner\t{}", location(tcx, tcx.hir_item(i).span));
                    }
                    return found;
                }
                None
            });
            let mut uses_cow = false;
            let mut owner_traits = Vec::new();
            for i in tcx.hir_free_items() {
                let imp = i.owner_id.to_def_id();
                if !matches!(tcx.def_kind(imp), DefKind::Impl { of_trait: true }) {
                    continue;
                }
                let tr = tcx.impl_trait_ref(imp).skip_binder();
                let related = tr.args.types().any(|t| {
                    t.walk().filter_map(|a| a.as_type()).any(|t| matches!(t.kind(),ty::Adt(d,_) if d.did()==id))
                });
                let span = tcx.hir_item(i).span;
                // Cow's formatting dispatches to the active payload.
                // Its default constructs the original owner. Only forward
                // these when the owner implements the actual core trait.
                if let ty::Adt(d, _) = *tr.self_ty().kind()
                    && Some(d.did()) == owner
                    && tcx.get_diagnostic_item(rustc_span::sym::From).is_some_and(|core| core.krate == tr.def_id.krate)
                {
                    let name = path(tcx, tr.def_id);
                    if matches!(name.as_str(), "core::fmt::Debug" | "core::fmt::Display" | "core::default::Default") {
                        owner_traits.push((name, tr.def_id, span));
                    }
                }
                if let Some(role) = owner.and_then(|owner| cow_operation(tcx, imp, id, owner)) {
                    uses_cow |= role == "required";
                    println!("cow_op\t{role}\t{}\t{}", location(tcx, span), delegation(tcx, imp));
                }
                if owner.is_some() {
                    owner_copy(tcx, imp, span, id, owner);
                }
                // Even direct owner comparisons can delegate to a
                // comparison on bare slices without mentioning the view.
                let direct_owner = !span.from_expansion()
                    && matches!(tr.self_ty().kind(), ty::Adt(d, _) if Some(d.did()) == owner)
                    && matches!(path(tcx, tr.def_id).as_str(), "core::cmp::PartialEq" | "core::cmp::PartialOrd");
                if related || direct_owner || (span.from_expansion() && !tcx.is_automatically_derived(imp)) {
                    println!(
                        "trait\t{}\t{}\t{}\t{}\t{}\t{}",
                        location(tcx, span.source_callsite()),
                        path(tcx, tr.def_id),
                        related,
                        span.from_expansion(),
                        signature(tcx, imp, id, owner).unwrap_or_default(),
                        delegation(tcx, imp)
                    );
                }
            }
            if uses_cow {
                if super::byte_clone::inspect(tcx).is_some()
                    && tcx.lang_items().clone_trait().and_then(|tr| default_assignment(tcx, tr)).is_some()
                {
                    println!("cow_materialization\tclone\tBorrowed:copy,Owned:borrow.to_owned");
                    println!(
                        "cow_materialization\tclone_from\tOwned+Owned:borrow.clone_into,other:replace(clone),default:replace(clone)"
                    );
                }
                for name in ["to_mut", "into_owned"] {
                    if let Some(arms) = cow_materialization(tcx, name) {
                        println!("cow_materialization\t{name}\t{arms}");
                    }
                }
                for (name, tr, span) in owner_traits {
                    if cow_dispatch(tcx, tr).is_some() {
                        println!("owner_trait\t{name}");
                    } else {
                        println!("unsupported\tunverified Cow dispatch for {name}\t{}", location(tcx, span));
                    }
                }
            }
        } else if self.0 != "client" {
            return Compilation::Stop;
        }
        if root.is_none() {
            byte_layouts(tcx);
        }
        let mut uses = Uses { tcx, local: root };
        tcx.hir_walk_toplevel_module(&mut uses);
        uses.calls();
        println!("complete");
        Compilation::Stop
    }
}
