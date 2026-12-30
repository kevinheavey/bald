//! Views that are kept after the variable that they were found through. Blood ties a view to that
//! variable, so these are written with the place itself.
use crate::exprs::{Cx, Var};
use crate::tr::R;
use rustc_hir::HirId;
use rustc_middle::thir::{ExprId, ExprKind, Pat, PatKind};
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;
use rustc_span::def_id::DefId;

impl<'tcx> Cx<'_, 'tcx> {
    /// Whether a loop over a list of `of` may keep views of the parts of its items: they own something,
    /// and the function returns references, or makes a list or map of them.
    pub fn keeps_parts(&self, of: Ty<'tcx>) -> bool {
        let owned: Vec<Ty<'tcx>> = match of.kind() {
            ty::Tuple(ts) => ts.to_vec(),
            ty::Adt(def, args) if def.did().is_local() => {
                let field = |f: &ty::FieldDef| f.ty(self.tr.tcx, args);
                def.all_fields().map(|f| self.tr.tcx.normalize_erasing_regions(self.tr.env(), field(f))).collect()
            }
            ty::Adt(..) if self.tr.cow_of(of).is_some() => Vec::new(),
            _ => return false,
        };
        if self.tr.is_copy(of) {
            return false;
        }
        let mut held: Vec<Ty<'tcx>> = self.output().into_iter().filter(|t| !t.is_ref()).collect();
        held.extend(self.thir.exprs.iter().filter_map(|e| {
            let t = self.mono(e.ty).peel_refs();
            let list = ["Vec", "HashMap", "HashSet"].iter().any(|name| self.tr.adt_is(t, name));
            (list && matches!(e.kind, ExprKind::Call { .. } | ExprKind::Borrow { .. })).then_some(t)
        }));
        held.retain(|&t| self.tr.refers(t));
        let refers_to = |wanted: Ty<'tcx>| {
            let part = |t: Ty<'tcx>| t.is_ref() && t.peel_refs() == wanted;
            held.iter().any(|t| t.walk().any(|a| a.as_type().is_some_and(part)))
        };
        // A text that the item has itself lasts in Blood only if it is found through the variable.
        let texts = owned.iter().any(|&t| self.tr.adt_is(t, "String")) && refers_to(self.tr.tcx.types.str_);
        !held.is_empty() && (!texts || refers_to(of))
    }

    /// A `match` whose arms are `.Some(x)` and the like. Blood takes their type from a variable.
    pub fn typed_arms(&mut self, text: &str, t: Ty<'tcx>, span: Span) -> R<String> {
        let bare = [".Some(", ".None", ".Ok(", ".Err("];
        let arm = |l: &str| bare.iter().any(|v| l.trim_start().rsplit(" => ").next().unwrap().starts_with(v));
        if !text.starts_with("match ") || !text.lines().any(arm) {
            return Ok(text.to_owned());
        }
        let shown = self.tr.ty(t.peel_refs(), span)?;
        Ok(self.temp("found", &shown, text))
    }

    /// `let name = &list[i].name`, an array of which a part may leave the function.
    pub fn bind_array_part(&mut self, pat: &Pat<'tcx>, init: ExprId) -> R<bool> {
        let PatKind::Binding { mode, var, subpattern: None, .. } = &pat.kind else { return Ok(false) };
        let t = self.et(init);
        let array = t.is_ref() && t.peel_refs().is_array() && self.tr.by_value(t.peel_refs());
        if !array
            || mode.0 != rustc_ast::ByRef::No
            || mode.1.is_mut()
            || !self.output().is_some_and(|t| self.tr.refers(t))
        {
            return Ok(false);
        }
        let part = self.referent(init);
        let ExprKind::Field { lhs, name, .. } = self.thir[part].kind else { return Ok(false) };
        let whole = self.et(lhs);
        if !self.is_place(lhs) || !whole.is_adt() || self.lender(lhs).is_none() {
            return Ok(false);
        }
        let text = self.view(lhs)?;
        let span = self.span(init);
        let steady = !self.changes_later(lhs, &text);
        let base = if self.is_path(&text) && !text.contains('[') && steady {
            text
        } else if let Some((list, i)) = text.strip_suffix(']').and_then(|l| l.rsplit_once(")["))
            && self.is_path(i)
        {
            // Blood ties what an item has to a variable for the item, but not to one for the list.
            let shown = self.tr.ty(whole, span)?;
            let list = self.temp("list", &format!("[{}]", shown.trim_start_matches("view ")), &format!("{list})"));
            format!("{list}[{i}]")
        } else {
            let shown = self.tr.ty(whole, span)?;
            self.temp("of", &format!("view {}", shown.trim_start_matches("view ")), &text)
        };
        let (field, _) = self.field(whole, name.as_usize(), span)?;
        self.vars.insert(var.0, Var::Text(format!("{base}.{field}")));
        Ok(true)
    }

    /// Whether a tuple owns a list of references. Blood ties what a list that was popped had to the list
    /// that it came from, but not what a copy has.
    pub fn has_listed_views(&self, t: Ty<'tcx>) -> bool {
        let views = |t: Ty<'tcx>| self.tr.adt_is(t, "Vec") && crate::models::generic_first(t).is_ref();
        self.tr.dropped(t) == crate::host::Dropped::Never
            && !self.tr.holds_cell(t, &mut Default::default())
            && matches!(t.kind(), ty::Tuple(ts) if ts.iter().any(views))
    }

    /// Whether a function only puts two or more references that it is given into a struct, which the result
    /// of this one may hold. Blood takes the struct for a view of the arguments.
    pub fn only_builds(&self, def: DefId, sig: &ty::FnSig<'tcx>) -> bool {
        let views = |t: Ty<'tcx>| t.is_ref() || self.tr.holds_view(t);
        let struct_ = |t: Ty<'tcx>| !t.is_ref() && crate::arm_parts::is_local(t) && t.ty_adt_def().unwrap().is_struct();
        let made = sig.output();
        if !struct_(made)
            || !self.tr.holds_view(made)
            || sig.inputs().iter().filter(|&&t| views(t)).count() < 2
            || !self.output().is_some_and(|t| !t.is_ref() && self.tr.holds_view(t))
        {
            return false;
        }
        let Some((thir, body)) = def.as_local().and_then(|def| self.tr.tcx.thir_body(def).ok()) else { return false };
        let thir = thir.borrow();
        let ExprKind::Adt(adt) = &thir[crate::collections::bare(&thir, body)].kind else { return false };
        matches!(adt.base, rustc_middle::thir::AdtExprBase::None)
            && adt.fields.iter().all(|f| match &thir[crate::collections::bare(&thir, f.expr)].kind {
                ExprKind::VarRef { .. } | ExprKind::Literal { .. } => true,
                ExprKind::Adt(of) => of.fields.is_empty(),
                _ => false,
            })
    }

    /// Whether a call is lent a value of this function, and gives a `&'static str` in an `Option` or
    /// `Result` that this function may pass on. Blood takes the text for a view of the value.
    pub fn passes_static_text(&self, def: DefId, sig: &ty::FnSig<'tcx>, args: &[ExprId]) -> bool {
        let tcx = self.tr.tcx;
        let text = |t: Ty<'tcx>| !t.is_ref() && t.is_adt() && self.tr.refers(t);
        if !text(sig.output()) || !self.output().is_some_and(text) {
            return false;
        }
        let output = tcx.fn_sig(def).skip_binder().skip_binder().output();
        let owns = |var: HirId| {
            let t = tcx.typeck(var.owner.def_id).node_type_opt(var);
            t.is_some_and(|t| !self.tr.refers(t) && !self.tr.is_copy(t))
        };
        output.walk().all(|part| part.as_region().is_none_or(|region| region.is_static()))
            && args.iter().zip(sig.inputs()).any(|(&arg, t)| {
                t.ref_mutability() == Some(ty::Mutability::Not)
                    && (self.passes_text || self.lender(arg).is_some_and(owns))
            })
    }

    /// Whether a call changes something that owns a list, beside a struct with views that the code after it
    /// changes. Blood takes it that the list may have those views then, though its type has none.
    pub fn seems_stored(&self, inputs: &[Ty<'tcx>], args: &[ExprId]) -> bool {
        let owns = |t: Ty<'tcx>| {
            t.ref_mutability() == Some(ty::Mutability::Mut) && !self.tr.refers(t.peel_refs()) && self.has_list(t)
        };
        let Some(&last) = args.last() else { return false };
        inputs.iter().any(|&t| owns(t))
            && args.iter().zip(inputs).any(|(&arg, &t)| {
                let again = !self.loops.is_empty() && t.ref_mutability() == Some(ty::Mutability::Mut);
                t.is_ref()
                    && t.peel_refs().is_adt()
                    && self.tr.holds_view(t.peel_refs())
                    && (again || self.changed_after(arg, last))
            })
    }

    /// Whether a call is lent a small variable that its result refers to nothing of, while this
    /// function returns views. Blood takes the result for a view of the variable, but not of a copy.
    pub fn passes_by(&self, def: DefId, arg: ExprId, i: usize) -> bool {
        let sig = self.tr.tcx.fn_sig(def).skip_binder().skip_binder();
        let of = self.et(arg);
        let regions = |t: Ty<'tcx>| t.walk().filter_map(|part| part.as_region()).collect::<Vec<_>>();
        let (given, lent) = (regions(sig.output()), regions(sig.inputs()[i]));
        of.ref_mutability() == Some(ty::Mutability::Not)
            && of.peel_refs().is_adt()
            && self.tr.is_copy(of.peel_refs())
            && !self.tr.holds_view(of.peel_refs())
            && matches!(self.thir[self.lent_from(arg)].kind, ExprKind::VarRef { .. } | ExprKind::UpvarRef { .. })
            && !self.et(self.lent_from(arg)).is_ref()
            && !given.is_empty()
            && !lent.iter().any(|r| given.contains(r))
            && self.output().is_some_and(|t| self.tr.refers(t))
    }

    /// A cell in what a call returns, as an argument: Blood lends it only from a variable.
    pub fn lent_cell(&mut self, e: ExprId, text: String, t: Ty<'tcx>) -> R<String> {
        if !t.is_ref() || !text.contains('(') || !self.tr.holds_cell(t.peel_refs(), &mut Default::default()) {
            return Ok(text);
        }
        let ExprKind::Field { lhs, .. } = self.thir[self.lent_from(e)].kind else { return Ok(text) };
        let Some((whole, field)) = text.rsplit_once(").") else { return Ok(text) };
        if !crate::exprs::is_name(field) {
            return Ok(text);
        }
        let shown = self.tr.ty(self.et(lhs), self.span(e))?;
        let name = self.temp("within", &format!("view {shown}"), &format!("{whole})"));
        Ok(format!("{name}.{field}"))
    }

    fn has_list(&self, t: Ty<'tcx>) -> bool {
        let of = t.peel_refs();
        match of.kind() {
            ty::Adt(def, args) if def.did().is_local() => def.all_fields().any(|f| {
                let field = self.tr.tcx.normalize_erasing_regions(self.tr.env(), f.ty(self.tr.tcx, args));
                self.tr.adt_is(field, "Vec")
            }),
            _ => self.tr.adt_is(of, "Vec"),
        }
    }
}
