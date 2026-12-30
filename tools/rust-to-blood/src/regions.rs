//! What lifetimes and types say about where a reference can go.
use crate::exprs::{Cx, Var, atom};
use crate::order::root;
use crate::tr::{FnOut, R, Tr, no};
use rustc_hir::{HirId, Node};
use rustc_middle::mir::BorrowKind;
use rustc_middle::thir::visit::{Visitor, walk_expr};
use rustc_middle::thir::{Expr, ExprId, ExprKind, Pat, PatKind, Thir};
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;
use rustc_span::def_id::DefId;
use std::collections::BTreeSet;

fn is_text(t: Ty<'_>) -> bool {
    t.is_ref() && t.peel_refs().is_str()
}

impl<'tcx> Tr<'tcx> {
    /// What the closure that a function takes as parameter `i` returns, in the function's own
    /// generics. `None` if it can refer to the closure's arguments.
    pub fn closure_gives(&self, def: DefId, i: usize) -> Option<Ty<'tcx>> {
        let sig = self.tcx.fn_sig(def).skip_binder().skip_binder();
        let of = sig.inputs().get(i)?.peel_refs();
        let mut clauses = self.tcx.param_env(def).caller_bounds();
        let found = clauses.find_map(|clause| {
            let bound = clause.as_projection_clause()?;
            let inner = bound.skip_binder();
            (inner.projection_term.self_ty() == of).then(|| bound.map_bound(|b| b.term))
        })?;
        found.no_bound_vars()?.as_type()
    }

    /// Whether a method gives a reference that a `Copy` struct has in it. Without a word on that,
    /// Blood ties the result to the struct where that is a variable of an arm.
    fn gives_part(&self, def: DefId, sig: &ty::FnSig<'tcx>) -> bool {
        let [of] = sig.inputs() else { return false };
        let own = self.tcx.fn_sig(def).skip_binder().skip_binder();
        let (Some(whole), Some(given)) = (own.inputs()[0].builtin_deref(true), own.output().builtin_deref(true)) else {
            return false;
        };
        let region = |t: Ty<'tcx>| match t.kind() {
            ty::Ref(region, ..) => Some(*region),
            _ => None,
        };
        let lent = region(own.output());
        // One that a method changes is needed after that, when Blood must not see it as lent.
        let changed = || {
            let ty::Adt(of, _) = whole.kind() else { return true };
            let methods = self.tcx.inherent_impls(of.did()).iter().flat_map(|&of| self.tcx.associated_item_def_ids(of));
            methods.filter(|&&def| self.tcx.def_kind(def) == rustc_hir::def::DefKind::AssocFn).any(|&def| {
                let sig = self.tcx.fn_sig(def).skip_binder().skip_binder();
                sig.inputs().first().is_some_and(|t| t.ref_mutability() == Some(ty::Mutability::Mut))
            })
        };
        given.is_slice()
            && !changed()
            && of.ref_mutability() == Some(ty::Mutability::Not)
            && self.is_copy(of.peel_refs())
            && lent != region(own.inputs()[0])
            && whole.walk().any(|part| part.as_region() == lent)
    }

    /// The `&mut` parameters that the views in an `Option` or `Result` of a function can't come from, by its
    /// lifetimes. Blood takes them for views of these, whatever `from` says.
    pub fn untied(&self, def: DefId, sig: &ty::FnSig<'tcx>) -> Vec<usize> {
        let output = sig.output();
        if !["Option", "Result"].iter().any(|n| self.adt_is(output, n))
            || !self.holds_view(output)
            || !matches!(self.tcx.def_kind(def), rustc_hir::def::DefKind::Fn | rustc_hir::def::DefKind::AssocFn)
        {
            return Vec::new();
        }
        let own = self.tcx.fn_sig(def).skip_binder().skip_binder();
        let wanted = parts(own.output());
        (0..sig.inputs().len())
            .filter(|&i| {
                sig.inputs()[i].ref_mutability() == Some(ty::Mutability::Mut)
                    && !parts(own.inputs()[i]).iter().any(|part| wanted.contains(part))
            })
            .collect()
    }

    /// The parameters that the views in a function's result can come from, by its lifetimes. Only for a function
    /// that takes a closure and is lent something to change that they can't come from: Blood takes them for views of it.
    pub fn sources(&self, def: DefId, sig: &ty::FnSig<'tcx>) -> Option<Vec<usize>> {
        let closure = |t: &Ty<'tcx>| matches!(t.peel_refs().kind(), ty::Closure(..) | ty::FnDef(..));
        if self.gives_part(def, sig) {
            return Some(vec![0]);
        }
        if !matches!(self.tcx.def_kind(def), rustc_hir::def::DefKind::Fn | rustc_hir::def::DefKind::AssocFn)
            || !self.refers(sig.output())
            || !sig.inputs().iter().any(closure)
        {
            return None;
        }
        let own = self.tcx.fn_sig(def).skip_binder().skip_binder();
        let wanted = parts(own.output());
        let gives = |t: Ty<'tcx>| parts(t).iter().any(|part| wanted.contains(part));
        let mut from = Vec::new();
        let mut apart = false;
        for (i, t) in sig.inputs().iter().enumerate() {
            let given = if closure(t) { gives(self.closure_gives(def, i)?) } else { gives(own.inputs()[i]) };
            if given {
                from.push(i);
            }
            apart |= !given && t.ref_mutability() == Some(ty::Mutability::Mut) && !closure(t);
        }
        apart.then_some(from)
    }

    /// Whether all references that a function returns are to what lives for ever, and no argument may have some:
    /// Blood takes the result for a view of the arguments if nothing is said.
    pub fn gives_static(&self, def: DefId) -> bool {
        if !matches!(self.tcx.def_kind(def), rustc_hir::def::DefKind::Fn | rustc_hir::def::DefKind::AssocFn) {
            return false;
        }
        let sig = self.tcx.fn_sig(def).skip_binder().skip_binder();
        let fixed = |part: ty::GenericArg<'tcx>| match part.kind() {
            ty::GenericArgKind::Lifetime(region) => region.is_static(),
            ty::GenericArgKind::Type(t) => !matches!(t.kind(), ty::Param(_) | ty::Alias(..)),
            _ => true,
        };
        let plain = |t: Ty<'tcx>| {
            let of = if t.ref_mutability() == Some(ty::Mutability::Mut) { t.peel_refs() } else { t };
            let known = |part: ty::GenericArg<'tcx>| {
                part.as_type().is_none_or(|t| {
                    !matches!(
                        t.kind(),
                        ty::Param(_) | ty::Alias(..) | ty::Closure(..) | ty::FnPtr(..) | ty::Dynamic(..)
                    )
                })
            };
            of.walk().all(known) && !self.refers(of)
        };
        !sig.inputs().is_empty()
            && sig.output().walk().all(fixed)
            && sig.inputs().iter().all(|&t| plain(t))
            && self.refers(sig.output())
    }

    /// Whether the references in what a function returns live for ever, whatever it is given.
    pub fn lasts(&self, def: DefId) -> bool {
        let output = self.tcx.fn_sig(def).skip_binder().skip_binder().output();
        let fixed = |part: ty::GenericArg<'tcx>| match part.kind() {
            ty::GenericArgKind::Lifetime(region) => region.is_static(),
            ty::GenericArgKind::Type(t) => !matches!(t.kind(), ty::Param(_) | ty::Alias(..)),
            _ => true,
        };
        output.walk().all(fixed) && self.refers(output)
    }

    /// Whether a function can neither store nor return its `i`th argument, a reference: its lifetime
    /// is in no other part of the signature. One to a constant may be stored as a copy.
    pub fn only_looked_at(&self, def: DefId, i: usize) -> bool {
        let sig = self.tcx.fn_sig(def).instantiate_identity().skip_norm_wip().skip_binder();
        let Some(&ty::Ref(region, ..)) = sig.inputs().get(i).map(|t| t.kind()) else { return false };
        let named = |t: Ty<'tcx>| t.walk().filter(|part| part.as_region() == Some(region)).count();
        if region.is_static() {
            let returned = sig.output().walk().any(|part| part.as_region() == Some(region));
            return !returned && !sig.inputs().iter().any(|&t| self.lists_static(t, &mut Vec::new()));
        }
        matches!(region.kind(), ty::ReBound(..)) && sig.inputs_and_output.iter().map(named).sum::<usize>() == 1
    }

    /// Whether the result can't refer to the `i`th argument itself: a `&mut` whose lifetime isn't in it.
    fn apart_from_result(&self, def: DefId, i: usize) -> bool {
        let sig = self.tcx.fn_sig(def).instantiate_identity().skip_norm_wip().skip_binder();
        let Some(&ty::Ref(region, ..)) = sig.inputs().get(i).map(|t| t.kind()) else { return false };
        !sig.output().walk().any(|part| part.as_region() == Some(region))
    }

    /// Whether something in a `&mut` keeps `&'static str`s as views.
    fn lists_static(&self, t: Ty<'tcx>, seen: &mut Vec<DefId>) -> bool {
        let text = |t: Ty<'tcx>| matches!(t.kind(), ty::Ref(r, of, _) if r.is_static() && of.is_str());
        t.walk().filter_map(|part| part.as_type()).any(|t| {
            let ty::Adt(def, _) = t.kind() else { return false };
            if !def.did().is_local() || seen.contains(&def.did()) {
                return false;
            }
            seen.push(def.did());
            def.all_fields().any(|f| {
                let t = self.tcx.type_of(f.did).instantiate_identity().skip_norm_wip();
                !self.owned_text(*def, f) && t.walk().any(|part| part.as_type().is_some_and(text))
                    || self.lists_static(t, seen)
            })
        })
    }

    /// Whether a closure takes references and changes a variable that can hold some. Blood takes it
    /// that the variable then holds what the closure was given.
    pub fn stores_given(&self, sig: &ty::FnSig<'tcx>) -> bool {
        sig.inputs().iter().any(|t| {
            let ty::Closure(_, args) = t.peel_refs().kind() else { return false };
            let args = args.as_closure();
            let given = args.sig().skip_binder().inputs()[0];
            let ty::Tuple(given) = given.kind() else { return false };
            given.iter().any(|t| t.is_ref() && !t.peel_refs().is_scalar() || self.holds_view(t))
                && args.upvar_tys().iter().any(|t| {
                    let of = t.builtin_deref(true).unwrap_or(t);
                    t.ref_mutability().is_none_or(|m| m.is_mut()) && (of.is_ref() || self.holds_view(of))
                })
        })
    }

    /// Whether the `i`th parameter is a `&'static str`.
    pub fn is_static_text(&self, def: DefId, i: usize) -> bool {
        let sig = self.tcx.fn_sig(def).instantiate_identity().skip_norm_wip().skip_binder();
        matches!(sig.inputs().get(i).map(|t| t.kind()), Some(ty::Ref(r, of, _)) if r.is_static() && of.is_str())
            && self.only_looked_at(def, i)
    }

    /// Whether a pointer to a function takes a parameter by `move` that the function itself is lent.
    /// Blood takes it that an unknown function stores what it is lent in what it changes.
    pub fn pointer_moves(&self, inputs: &[Ty<'tcx>], t: Ty<'tcx>) -> bool {
        self.stores_views(inputs) && !t.is_ref() && !t.is_scalar() && self.is_copy(t)
    }

    /// Whether such a pointer is given a copy of its `i`th argument, a text that the function can't store.
    pub fn pointer_looks(&self, pointer: Ty<'tcx>, i: usize) -> bool {
        let sig = pointer.fn_sig(self.tcx);
        let erased = self.tcx.instantiate_bound_regions_with_erased(sig);
        let sig = sig.skip_binder();
        let Some(&ty::Ref(region, of, ty::Mutability::Not)) = sig.inputs().get(i).map(|t| t.kind()) else {
            return false;
        };
        let named = |t: Ty<'tcx>| t.walk().filter(|part| part.as_region() == Some(region)).count();
        of.is_str()
            && matches!(region.kind(), ty::ReBound(..))
            && sig.inputs_and_output.iter().map(named).sum::<usize>() == 1
            && self.stores_views(erased.inputs())
    }

    /// What the lists in a value of this type have in them: those that it looks at, or those of its own.
    pub fn items(&self, t: Ty<'tcx>, looked_at: bool, seen: &mut Vec<Ty<'tcx>>, found: &mut Vec<Ty<'tcx>>) {
        if seen.contains(&t) {
            return;
        }
        seen.push(t);
        match t.kind() {
            ty::Ref(_, of, _) if looked_at => found.extend(of.builtin_index()),
            ty::Ref(..) => {}
            ty::Tuple(ts) => ts.iter().for_each(|t| self.items(t, looked_at, seen, found)),
            ty::Array(of, _) | ty::Slice(of) => self.items(*of, looked_at, seen, found),
            ty::Adt(def, args) if def.did().is_local() => {
                for f in def.all_fields() {
                    let field = self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
                    self.items(field, looked_at, seen, found);
                }
            }
            ty::Adt(_, args) => {
                if !looked_at && self.adt_is(t, "Vec") {
                    found.push(args.type_at(0));
                }
                args.types().for_each(|t| self.items(t, looked_at, seen, found));
            }
            _ => {}
        }
    }

    /// Whether an array of one of these is in a value itself.
    fn has_array_of(&self, t: Ty<'tcx>, items: &[Ty<'tcx>]) -> bool {
        match t.kind() {
            ty::Array(of, _) => items.contains(of) || self.has_array_of(*of, items),
            // Blood has the array itself.
            ty::Ref(_, of, _) if of.is_array() => self.has_array_of(*of, items),
            ty::Tuple(ts) => ts.iter().any(|t| self.has_array_of(t, items)),
            ty::Adt(def, args) if def.did().is_local() => self.kept_fields(*def).any(|f| {
                let field = self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
                self.has_array_of(field, items)
            }),
            _ => false,
        }
    }

    /// Whether a value of this type can hold a function.
    fn keeps_function(&self, t: Ty<'tcx>, seen: &mut Vec<Ty<'tcx>>) -> bool {
        if seen.contains(&t) {
            return false;
        }
        seen.push(t);
        match t.kind() {
            ty::FnPtr(..) | ty::Closure(..) => true,
            ty::Ref(_, of, _) | ty::Slice(of) | ty::Array(of, _) => self.keeps_function(*of, seen),
            ty::Tuple(ts) => ts.iter().any(|t| self.keeps_function(t, seen)),
            ty::Adt(def, args) if def.did().is_local() => self.kept_fields(*def).any(|f| {
                let field = self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
                self.keeps_function(field, seen)
            }),
            ty::Adt(_, args) => args.types().any(|t| self.keeps_function(t, seen)),
            _ => false,
        }
    }
}

/// Looks for a call whose argument is of a type that `is` finds.
struct Given<'a, 'tcx, F> {
    thir: &'a Thir<'tcx>,
    is: F,
    found: bool,
}

impl<'a, 'tcx, F: Fn(Ty<'tcx>) -> bool> Visitor<'a, 'tcx> for Given<'a, 'tcx, F> {
    fn thir(&self) -> &'a Thir<'tcx> {
        self.thir
    }
    fn visit_expr(&mut self, e: &'a Expr<'tcx>) {
        if let ExprKind::Call { args, .. } = &e.kind {
            self.found |= args.iter().any(|&a| (self.is)(self.thir[a].ty));
        }
        walk_expr(self, e);
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// The function `name`, with the parameters that a pointer to it has.
    pub fn as_pointer(
        &mut self,
        name: String,
        def: DefId,
        pointer: Ty<'tcx>,
        inputs: &[Ty<'tcx>],
        output: Ty<'tcx>,
        span: Span,
    ) -> R<String> {
        // What the function takes as `str`, the pointer may take as `view str`.
        let own = |cx: &Self, i| cx.tr.stores_views(inputs) && cx.tr.only_looked_at(def, i) && is_text(inputs[i]);
        let looks = |cx: &Self, i| cx.tr.pointer_looks(pointer, i);
        let texts = |cx: &Self, i| own(cx, i) && !looks(cx, i);
        let moved = |cx: &Self, t| cx.tr.pointer_moves(inputs, t);
        if !(0..inputs.len()).any(|i| moved(self, inputs[i]) || own(self, i) || looks(self, i)) {
            return Ok(name);
        }
        if inputs.iter().any(|&t| self.tr.carries(t)) {
            return no(span, "a pointer to a function that takes a struct with a `&mut` field");
        }
        let (mut params, mut args) = (Vec::new(), Vec::new());
        for (i, &t) in inputs.iter().enumerate() {
            let (mode, mut shown) = self.param(t, span)?;
            if looks(self, i) {
                shown = "str".into();
            }
            let given = self.tr.holds_view(t) || self.tr.gives_back(t, output);
            let mode = if moved(self, t) || looks(self, i) { "move " } else { mode };
            params.push(format!("{mode}a{i}: {shown}"));
            args.push(match mode {
                "move " if self.tr.is_copy(t) && !given => format!("a{i}"),
                _ if looks(self, i) => format!("a{i}"),
                _ if texts(self, i) => format!("rs.own_text(a{i})"),
                _ => format!("{mode}a{i}"),
            });
        }
        let result = if output.is_unit() { String::new() } else { format!(" -> {}", self.tr.ty(output, span)?) };
        let shown = format!("{name}_pointer");
        self.tr.helper(shown.clone(), shown, |_, shown| {
            Ok(FnOut {
                name: shown.to_owned(),
                head: format!("pub fn {shown}({})", params.join(", ")),
                result,
                body: format!("{{\n{name}({})\n}}", args.join(", ")),
                calls: BTreeSet::from([name]),
                needs: BTreeSet::new(),
            })
        })
    }

    /// Whether code at `after` can't run once code at `before` has: that is in a `return`, or they are
    /// in different branches and no loop runs both.
    pub fn apart(&self, before: Span, after: Span) -> bool {
        let both = |at: Span| at.contains(before) && at.contains(after);
        let split = |a: Span, b: Span| a.contains(before) && b.contains(after);
        let exprs = &self.thir.exprs;
        let looped = exprs.iter().any(|e| matches!(e.kind, ExprKind::Loop { .. }) && both(e.span));
        exprs.iter().any(|e| match &e.kind {
            // The `return` of a `?` holds what it is asked on, and runs only if that fails.
            ExprKind::Return { value: Some(value) } if e.span.desugaring_kind().is_none() => {
                self.thir[*value].span.contains(before) && !self.thir[*value].span.contains(after)
            }
            ExprKind::If { then, else_opt: Some(other), .. } => {
                !looped && split(self.thir[*then].span, self.thir[*other].span)
            }
            ExprKind::Match { arms, .. } if !looped => {
                let body = |a: &rustc_middle::thir::ArmId| self.thir[self.thir[*a].body].span;
                arms.iter().enumerate().any(|(i, a)| arms[i + 1..].iter().any(|b| split(body(a), body(b))))
            }
            _ => false,
        })
    }

    /// Whether a guard gives a call something with a function in it, which Blood takes for an effect.
    pub fn gives_function(&self, guard: ExprId) -> bool {
        let is = |t: Ty<'tcx>| self.tr.keeps_function(self.mono(t), &mut Vec::new());
        let mut given = Given { thir: &self.thir, is, found: false };
        given.visit_expr(&self.thir[guard]);
        given.found
    }

    /// The variable that a place is in, or that a function finds it in.
    pub fn lender(&self, e: ExprId) -> Option<HirId> {
        let e = self.peel(e);
        match &self.thir[e].kind {
            ExprKind::Field { lhs: of, .. }
            | ExprKind::Index { lhs: of, .. }
            | ExprKind::Deref { arg: of }
            | ExprKind::Borrow { arg: of, .. } => self.lender(*of),
            ExprKind::Call { args, .. } if self.thir[e].ty.is_ref() => self.lender(*args.first()?),
            _ => root(&self.thir, e),
        }
    }

    /// Whether the value at this place is what a `return` gives, so that no code comes after it.
    pub fn is_returned(&self, span: Span) -> bool {
        self.thir
            .exprs
            .iter()
            .any(|e| matches!(&e.kind, ExprKind::Return { value: Some(value) } if self.span(self.peel(*value)) == span))
    }

    /// Whether the code after `end` changes the variable that the place `of` is in.
    pub fn changed_after(&self, of: ExprId, end: ExprId) -> bool {
        let Some(var) = self.lender(of) else { return false };
        let after = self.span(end).hi();
        self.thir.exprs.iter().any(|e| {
            let place = match &e.kind {
                ExprKind::Borrow { borrow_kind: BorrowKind::Mut { .. }, arg } => arg,
                ExprKind::Assign { lhs, .. } | ExprKind::AssignOp { lhs, .. } => lhs,
                _ => return false,
            };
            e.span.source_callsite().hi() > after && root(&self.thir, *place) == Some(var)
        })
    }

    /// The place `text` that patterns look into, or a copy of what is there: Blood
    /// takes a `&'static str` in it for a view of the place, which is changed later.
    pub fn static_parts<'p>(
        &self,
        text: String,
        scrutinee: ExprId,
        pats: impl IntoIterator<Item = &'p Pat<'tcx>>,
    ) -> String
    where
        'tcx: 'p,
    {
        let t = self.et(scrutinee);
        if t.is_ref() || !self.tr.is_copy(t) || !self.is_place(self.peel(scrutinee)) || text.ends_with(".clone()") {
            return text;
        }
        let mut kept = false;
        for pat in pats {
            pat.walk_always(|p| {
                let PatKind::Variant { adt_def, variant_index, subpatterns, .. } = &p.kind else { return };
                let fields = &adt_def.variant(*variant_index).fields;
                kept |= subpatterns
                    .iter()
                    .any(|sub| self.tr.owned_text(*adt_def, &fields[sub.field]) && crate::pats::binds(&sub.pattern));
            });
        }
        if kept && self.changed_after(scrutinee, scrutinee) { format!("{}.clone()", atom(&text)) } else { text }
    }
}

/// Whether a pattern looks for a variant in a variant.
pub fn tests_inside(pat: &Pat<'_>) -> bool {
    let mut depth = 0;
    let mut at = pat;
    loop {
        at = match &at.kind {
            PatKind::Deref { subpattern, .. } => subpattern,
            PatKind::Variant { subpatterns, .. } if depth == 0 => {
                depth = 1;
                match &subpatterns[..] {
                    [one] => &one.pattern,
                    _ => return false,
                }
            }
            PatKind::Variant { .. } => return true,
            _ => return false,
        };
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// Whether a call lends something that is changed later, and Blood takes a slice in the result
    /// for one of it, as it goes by types. Rust's lifetimes show that it is of something else.
    pub fn seems_lent(&self, def: DefId, sig: &ty::FnSig<'tcx>, args: &[ExprId], span: Span) -> bool {
        if sig.output().is_ref() || !self.tr.holds_view(sig.output()) {
            return false;
        }
        let mut viewed = Vec::new();
        self.tr.items(sig.output(), true, &mut Vec::new(), &mut viewed);
        // Blood takes the result for a part of an array that is given away with a value.
        let given = |(&arg, &t): (&ExprId, &Ty<'tcx>)| {
            !t.is_ref() && self.tr.has_array_of(t, &viewed) && self.ends_with_turn(arg, span, &viewed)
        };
        if args.iter().zip(sig.inputs()).any(given) {
            return true;
        }
        args.iter().zip(sig.inputs()).enumerate().any(|(i, (&arg, t))| {
            let mut owned = Vec::new();
            self.tr.items(t.peel_refs(), false, &mut Vec::new(), &mut owned);
            t.ref_mutability() == Some(ty::Mutability::Not)
                && owned.iter().any(|t| viewed.contains(t))
                && if self.tr.only_looked_at(def, i) {
                    self.lent_later(arg, span) || self.ends_with_turn(arg, span, &viewed)
                } else {
                    // What an arm finds is a variable of the arm in Blood, and its parts end there.
                    self.output.is_some_and(|t| self.tr.refers(t)) && self.found_by_arm(arg)
                }
        })
    }

    /// Whether what is lent is made in the turn of a loop that has a variable from before it for
    /// such views.
    fn ends_with_turn(&self, arg: ExprId, span: Span, viewed: &[Ty<'tcx>]) -> bool {
        let Some(var) = self.lender(arg) else { return false };
        let made = |var: HirId| self.tr.tcx.hir_span(var).source_callsite();
        let turns = self.thir.exprs.iter().filter(|e| matches!(e.kind, ExprKind::Loop { .. }));
        let turns: Vec<_> = turns.map(|e| e.span.source_callsite()).filter(|l| l.contains(span)).collect();
        turns.iter().any(|turn| {
            turn.contains(made(var))
                && self.thir.exprs.iter().any(|e| {
                    let ExprKind::VarRef { id } = e.kind else { return false };
                    let mut held = Vec::new();
                    self.tr.items(self.mono(e.ty), true, &mut Vec::new(), &mut held);
                    turn.contains(e.span.source_callsite())
                        && !turn.contains(made(id.0))
                        && self.is_mutable(id.0)
                        && held.iter().any(|t| viewed.contains(t))
                })
        })
    }

    fn found_by_arm(&self, arg: ExprId) -> bool {
        let Some(var) = self.lender(arg) else { return false };
        let tcx = self.tr.tcx;
        let mut nodes = tcx.hir_parent_iter(var).map(|(_, node)| node);
        let inside = |node: &Node<'_>| matches!(node, Node::Pat(_) | Node::PatField(_));
        matches!(tcx.hir_node(var), Node::Pat(_)) && matches!(nodes.find(|n| !inside(n)), Some(Node::Arm(_)))
    }

    /// Whether a call changes a reader that is made here, and gives a part of what that reads, which
    /// the result of this function may hold. Blood takes the part for a view of the reader, which ends here.
    pub fn reads_for_result(&self, def: DefId, sig: &ty::FnSig<'tcx>, args: &[ExprId]) -> bool {
        let given = |t: Ty<'tcx>| t.is_ref() || self.tr.holds_view(t);
        if !given(sig.output()) || !self.output.is_some_and(given) {
            return false;
        }
        args.iter().zip(sig.inputs()).enumerate().any(|(i, (&arg, t))| {
            t.ref_mutability() == Some(ty::Mutability::Mut)
                && self.tr.holds_view(t.peel_refs())
                && self.tr.apart_from_result(def, i)
                && self.lender(arg).is_some_and(|var| {
                    matches!(self.vars.get(&var), Some(Var::Text(name)) if !self.params.iter().any(|(given, _)| given == name))
                })
        })
    }

    /// Whether what is lent here is lent once more after this, to be changed.
    fn lent_later(&self, arg: ExprId, span: Span) -> bool {
        let Some(var) = self.lender(arg) else { return false };
        // What comes after a closure isn't in its body.
        let captured = |e: &Expr<'tcx>| matches!(e.kind, ExprKind::UpvarRef { var_hir_id, .. } if var_hir_id.0 == var);
        if self.is_mutable(var) && self.thir.exprs.iter().any(captured) {
            return true;
        }
        self.thir.exprs.iter().any(|e| {
            matches!(e.kind, ExprKind::Borrow { borrow_kind: BorrowKind::Mut { .. }, arg } if root(&self.thir, arg) == Some(var))
                && e.span.source_callsite().lo() >= span.hi()
        })
    }

    /// Whether a variable is made from a list that its struct owns only in Blood, and is needed
    /// after the struct changed. In Rust it looks at what the struct refers to, not into it.
    pub fn outlasts_owner(&self, var: HirId, init: ExprId) -> bool {
        let init = self.referent(init);
        let Some(owner) = self.lender(init).filter(|_| self.is_owned_list(init)) else { return false };
        let after = self.span(init).hi();
        self.thir.exprs.iter().any(|e| {
            let place = match &e.kind {
                ExprKind::Borrow { borrow_kind: BorrowKind::Mut { .. }, arg } => arg,
                ExprKind::Assign { lhs, .. } | ExprKind::AssignOp { lhs, .. } => lhs,
                _ => return false,
            };
            let span = e.span.source_callsite();
            span.lo() >= after && root(&self.thir, *place) == Some(owner) && self.is_used_after(var, span)
        })
    }

    /// Whether a place is a part of what a function is lent, and there are views in that.
    pub fn beside_views(&self, place: &str) -> bool {
        let Some((root, _)) = place.split_once('.').filter(|_| !place.contains('[')) else { return false };
        self.params.iter().any(|(name, t)| {
            name == root && t.ref_mutability() == Some(ty::Mutability::Mut) && self.tr.holds_view(t.peel_refs())
        })
    }

    /// Whether a name is that of a parameter which the function only reads.
    /// Whether a place is in something that a caller lends to be changed.
    pub fn in_param(&self, place: &str) -> bool {
        let root = place.split(['.', '[']).next().unwrap();
        self.params.iter().any(|(given, t)| given == root && t.ref_mutability() == Some(ty::Mutability::Mut))
    }

    pub fn is_param(&self, name: &str) -> bool {
        self.params.iter().any(|(given, t)| given == name && t.ref_mutability() == Some(ty::Mutability::Not))
    }

    /// A place in a variable that owns it, read through a view of the variable. Blood lets the view that
    /// `Box.view` gives leave an arm only so.
    pub fn seen_whole(&mut self, place: ExprId, text: String, span: Span) -> R<String> {
        let Some((root, rest)) = text.split_once('.') else { return Ok(text) };
        let Some(var) = crate::order::root(&self.thir, place) else { return Ok(text) };
        if self.var_text(var).as_deref() != Some(root) || self.is_view(root) || self.is_param(root) {
            return Ok(text);
        }
        let mut e = place;
        while let ExprKind::Field { lhs, .. } | ExprKind::Deref { arg: lhs } | ExprKind::Borrow { arg: lhs, .. } =
            self.thir[self.peel(e)].kind
        {
            e = lhs;
        }
        let t = self.et(e);
        if t.is_ref() {
            return Ok(text);
        }
        let shown = self.tr.ty(t, span)?;
        Ok(format!("{}.{rest}", self.temp("whole", &format!("view {shown}"), root)))
    }

    /// Refuse to take views out of there.
    pub fn takes_views(&self, item: Ty<'tcx>, span: Span) -> R<()> {
        if self.tr.refers(item) {
            return no(span, format!("a `&mut` to a `{item}` in an `Option` beside what the function was given"));
        }
        Ok(())
    }

    /// Blood takes what a function views in a field for a view of the whole variable, which
    /// another argument may change: this lends a copy.
    pub fn lent_beside(&mut self, texts: &mut [String]) {
        let of = |t: &str| t.split(['.', '[']).next().unwrap().to_owned();
        let changed: Vec<String> = texts.iter().filter_map(|t| t.strip_prefix("mut ")).map(of).collect();
        for text in texts {
            let Some((view, place)) = text.strip_suffix(')').and_then(|t| t.split_once('(')) else { continue };
            let lends = matches!(view, "rs.PathBuf.lent" | "rs.text_view" | "rs.list_view");
            if lends && self.is_path(place) && changed.contains(&of(place)) {
                let kept = self.fresh("kept");
                self.push(format!("let {kept} = {place}.clone()"));
                *text = format!("{view}({kept})");
            }
        }
    }

    /// The value of a function that is written out here may start with a branch that gives a bare
    /// `.None`. Blood asks for its type where it takes the whole apart.
    pub fn named_none(&mut self, text: String, t: Ty<'tcx>, span: Span) -> R<String> {
        let first = text.strip_prefix("if ").and_then(|rest| rest.split_once("{\n"));
        if first.is_none_or(|(cond, rest)| cond.contains('\n') || !rest.starts_with(".None\n}")) {
            return Ok(text);
        }
        let shown = self.tr.ty(t, span)?;
        Ok(self.temp("found", &shown, &text))
    }

    /// If such a pattern is in another arm, Blood takes a tuple that is bound whole for a view of
    /// what its struct was lent beside. So the pattern takes it apart, and the arm puts it together.
    pub fn in_parts(&mut self, tested: &mut crate::pats::Tested<'tcx>, span: Span) -> R<Vec<String>> {
        let mut lines = Vec::new();
        for (_, name, t, mutable) in &tested.binds {
            let ty::Tuple(ts) = t.kind() else { continue };
            let lent = |t: Ty<'tcx>| t.ty_adt_def().is_some_and(|d| self.tr.lent_to_pointers().contains(&d.did()));
            if *mutable || self.tr.is_copy(*t) || !ts.iter().any(lent) {
                continue;
            }
            let word = |c: char| c.is_alphanumeric() || c == '_';
            let Some((at, _)) = tested.text.match_indices(name.as_str()).find(|(at, _)| {
                !tested.text[..*at].ends_with(word) && !tested.text[at + name.len()..].starts_with(word)
            }) else {
                continue;
            };
            let parts: Vec<_> = ts.iter().map(|_| self.fresh("part")).collect();
            let given: Vec<_> = parts.iter().zip(*ts).map(|(x, t)| self.passed(x, t)).collect();
            tested.text.replace_range(at..at + name.len(), &format!("({})", parts.join(", ")));
            lines.push(format!("let {name}: {} = ({})", self.tr.ty(*t, span)?, given.join(", ")));
        }
        Ok(lines)
    }
}

/// The lifetimes and type parameters in a type.
fn parts<'tcx>(t: Ty<'tcx>) -> Vec<ty::GenericArg<'tcx>> {
    t.walk()
        .filter(|part| match part.kind() {
            ty::GenericArgKind::Lifetime(region) => !region.is_static(),
            ty::GenericArgKind::Type(t) => matches!(t.kind(), ty::Param(_) | ty::Alias(..)),
            _ => false,
        })
        .collect()
}
