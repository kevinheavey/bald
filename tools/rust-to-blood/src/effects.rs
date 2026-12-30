//! Which values change something when they are evaluated, so that their order matters.

use std::collections::HashSet;

use rustc_hir::def_id::DefId;
use rustc_middle::thir::{ExprId, ExprKind};
use rustc_middle::ty::{self, Ty};

use rustc_span::Span;

use crate::exprs::{Cx, Var, acts, is_literal};
use crate::iters::{Pipe, Src, Stage};
use crate::tr::{R, no};

impl<'a, 'tcx> Cx<'a, 'tcx> {
    /// Whether evaluating an expression with this text can change what another one reads: by a `mut` that
    /// the text shows, by a call that is lent something to change, which a method of Blood's doesn't show,
    /// or by something shared that can change.
    pub fn acts_in(&self, e: ExprId, text: &str) -> bool {
        acts(text) || text.contains('(') && (self.gives_mut(e) || self.changes_shared(e))
    }

    /// Blood sorts and searches with other comparisons than Rust, and another number of them.
    pub fn only_compares(&self, clo: ExprId) -> R<()> {
        let t = self.et(clo).peel_refs();
        let changes = match t.kind() {
            ty::Closure(def, args) if self.reaches_cell(t, &mut HashSet::new()) => {
                let lent = |t: Ty<'tcx>| t.ref_mutability() == Some(ty::Mutability::Mut) && !self.lent_function(t);
                args.as_closure().upvar_tys().iter().any(lent) || self.writes_shared(*def, &mut HashSet::new())
            }
            _ => false,
        };
        if changes { no(self.span(clo), "a comparison that could change something") } else { Ok(()) }
    }

    /// Whether a function changes something shared, apart from what is filled only once.
    fn writes_shared(&self, def: DefId, seen: &mut HashSet<DefId>) -> bool {
        if !seen.insert(def) {
            return false;
        }
        let Some((thir, _)) = def.as_local().and_then(|def| self.tr.tcx.thir_body(def).ok()) else { return true };
        let thir = thir.borrow();
        thir.exprs.iter().any(|x| {
            let ExprKind::Call { fun, args, .. } = &x.kind else { return false };
            let ty::FnDef(def, _) = thir[*fun].ty.kind() else { return true };
            let path = self.tr.tcx.def_path_str(*def);
            let method = path.rsplit("::").next().unwrap_or_default().to_owned();
            if ["core", "std", "alloc"].contains(&self.tr.tcx.crate_name(def.krate).as_str()) {
                if path.contains("Once") {
                    return !matches!(method.as_str(), "get" | "get_or_init" | "new");
                }
                let shared = ["Cell", "Atomic", "atomic", "Mutex", "RwLock"].iter().any(|n| path.contains(n));
                return shared && !matches!(method.as_str(), "get" | "load" | "borrow" | "new" | "read")
                    || args.iter().any(|&a| {
                        matches!(thir[a].ty.peel_refs().kind(), ty::Closure(def, _) if self.writes_shared(*def, seen))
                    });
            }
            args.iter().any(|&a| self.reaches_cell(thir[a].ty, &mut HashSet::new())) && self.writes_shared(*def, seen)
        })
    }

    /// Whether a call in an expression is given a `&mut`.
    fn gives_mut(&self, e: ExprId) -> bool {
        let there = self.thir[e].span.source_callsite();
        self.thir.exprs.iter().any(|x| {
            let ExprKind::Call { args, .. } = &x.kind else { return false };
            args.iter().any(|&a| self.thir[a].ty.ref_mutability() == Some(ty::Mutability::Mut))
                && there.contains(x.span.source_callsite())
        })
    }

    /// Whether an expression has a cast of an integer that can lose something, which Blood takes in no guard.
    pub fn narrows(&self, e: ExprId) -> bool {
        let there = self.thir[e].span.source_callsite();
        let size = |t: Ty<'tcx>| match t.kind() {
            ty::Int(i) => Some((i.bit_width().unwrap_or(64), true)),
            ty::Uint(u) => Some((u.bit_width().unwrap_or(64), false)),
            _ => None,
        };
        self.thir.exprs.iter().any(|x| {
            let ExprKind::Cast { source } = x.kind else { return false };
            let (Some((from, signed)), Some((to, into))) = (size(self.et(source)), size(self.mono(x.ty))) else {
                return false;
            };
            let fits = if signed == into { from <= to } else { !signed && from < to };
            !fits && there.contains(x.span.source_callsite())
        })
    }

    /// Whether the calls in an expression are a `deref` of this crate's that gives a field, which can
    /// be read later: it stays lent while the index is evaluated.
    fn only_derefs(&self, e: ExprId) -> bool {
        match &self.thir[self.peel(e)].kind {
            ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } => self.only_derefs(*arg),
            ExprKind::Field { lhs, .. } => self.only_derefs(*lhs),
            ExprKind::VarRef { .. } | ExprKind::UpvarRef { .. } => true,
            ExprKind::Call { fun, args, .. } => {
                let ty::FnDef(def, generic) = *self.et(*fun).kind() else { return false };
                let Some(generic) = generic.no_bound_vars() else { return false };
                let method = self.tr.tcx.item_name(def);
                let found = self.resolve(def, generic, self.span(e)).ok();
                let Some((thir, _)) =
                    found.and_then(|(def, _)| def.as_local()).and_then(|def| self.tr.tcx.thir_body(def).ok())
                else {
                    return false;
                };
                let field = thir.borrow().exprs.iter().all(|x| {
                    matches!(
                        x.kind,
                        ExprKind::Scope { .. }
                            | ExprKind::Block { .. }
                            | ExprKind::Borrow { .. }
                            | ExprKind::Deref { .. }
                            | ExprKind::Field { .. }
                            | ExprKind::VarRef { .. }
                    )
                });
                method.as_str() == "deref" && field && self.only_derefs(args[0])
            }
            _ => false,
        }
    }

    /// Indices of a place, evaluated here if that acts: a place can be read more than once.
    pub fn once(&mut self, base: &str, list: ExprId, index: ExprId, texts: [String; 2]) -> R<[String; 2]> {
        if !texts.iter().any(|text| self.acts_in(index, text)) {
            return Ok(texts);
        }
        if calls(base) && !self.only_derefs(list) {
            return no(self.span(index), "an index that changes something, into what a call gives");
        }
        Ok(texts.map(|text| {
            if text.is_empty() || is_literal(&text) || self.fixed.contains(&text) {
                return text;
            }
            let at = self.temp("at", "u64", &text);
            self.fixed.insert(at.clone());
            at
        }))
    }

    /// Name what an iterator is made of if evaluating `next` can change it.
    pub fn pin_before(&mut self, pipe: &mut Pipe<'tcx>, next: ExprId, span: Span) -> R<()> {
        let there = self.thir[next].span;
        if self.changes_shared(next) || !self.changed(Some(there)).is_empty() {
            self.pin(pipe, Some(there), span)?;
        }
        Ok(())
    }

    /// Whether an expression calls something that can change what is shared, such as a `Cell`.
    fn changes_shared(&self, e: ExprId) -> bool {
        let there = self.thir[e].span.source_callsite();
        self.thir.exprs.iter().any(|x| {
            let ExprKind::Call { fun, args, .. } = &x.kind else { return false };
            if !there.contains(x.span.source_callsite()) {
                return false;
            }
            let ty::FnDef(def, _) = self.et(*fun).kind() else { return true };
            let path = self.tr.tcx.def_path_str(*def);
            let own = ["core", "std", "alloc"].contains(&self.tr.tcx.crate_name(def.krate).as_str());
            if own && !path.contains("Fn") && !path.contains("::call") {
                let shared = ["Cell", "Atomic", "atomic", "Mutex", "Once"].iter().any(|n| path.contains(n));
                let reads = ["get", "load", "borrow", "new", "into_inner", "as_ptr"];
                if shared && !path.rsplit("::").next().is_some_and(|name| reads.contains(&name)) {
                    return true;
                }
                // What takes a closure may call it.
                return args.iter().any(|&a| matches!(self.et(a).peel_refs().kind(), ty::Closure(..)))
                    && args.iter().any(|&a| self.reaches_cell(self.et(a), &mut HashSet::new()));
            }
            args.iter().any(|&a| self.reaches_cell(self.et(a), &mut HashSet::new()))
        })
    }

    /// Whether this is a `&mut` to a closure or function, which only says that it may change something.
    fn lent_function(&self, t: Ty<'tcx>) -> bool {
        t.ref_mutability() == Some(ty::Mutability::Mut)
            && matches!(t.peel_refs().kind(), ty::Closure(..) | ty::FnDef(..))
    }

    /// Whether something that can change while it is shared can be reached from a value.
    fn reaches_cell(&self, t: Ty<'tcx>, seen: &mut HashSet<Ty<'tcx>>) -> bool {
        if !seen.insert(t) {
            return false;
        }
        match t.kind() {
            ty::Ref(_, t, _) | ty::Slice(t) | ty::Array(t, _) => self.reaches_cell(*t, seen),
            ty::Tuple(ts) => ts.iter().any(|t| self.reaches_cell(t, seen)),
            // One that changes a variable is lent as a whole.
            ty::Closure(_, args) => args.as_closure().upvar_tys().iter().any(|t| {
                t.ref_mutability() == Some(ty::Mutability::Mut) && !self.lent_function(t) || self.reaches_cell(t, seen)
            }),
            ty::Adt(def, _) if def.is_unsafe_cell() => true,
            ty::Adt(def, args) => {
                ["Cell", "RefCell", "OnceCell", "OnceLock", "Atomic", "Mutex", "RwLock"]
                    .iter()
                    .any(|n| self.tr.adt_is(t, n))
                    || args.types().any(|t| self.reaches_cell(t, seen))
                    || def.did().is_local()
                        && def.all_fields().any(|f| {
                            let field = self.tr.tcx.normalize_erasing_regions(self.tr.env(), f.ty(self.tr.tcx, args));
                            self.reaches_cell(field, seen)
                        })
            }
            _ => false,
        }
    }

    /// Name what an iterator is made of where it changes within `there`, or anywhere: Rust has read it by then.
    pub fn pin(&mut self, pipe: &mut Pipe<'tcx>, there: Option<Span>, span: Span) -> R<()> {
        let changed = self.changed(there);
        self.pin_all(pipe, &changed, span)
    }

    fn pin_all(&mut self, pipe: &mut Pipe<'tcx>, changed: &[(String, Ty<'tcx>)], span: Span) -> R<()> {
        let number = |cx: &mut Self, text: &mut String, t: &str| {
            if !text.is_empty() && !is_literal(text) && reads(text, changed) {
                *text = cx.temp("fixed", t, text);
            }
        };
        for stage in &mut pipe.stages {
            if let Stage::Skip(n) | Stage::Take(n) | Stage::Together(n) | Stage::StepBy(n, _) = stage {
                number(self, n, "u64");
            }
        }
        let from = pipe.from;
        // What has its position elsewhere is lent as a whole.
        if pipe.live && matches!(pipe.src, Src::Slice { .. } | Src::Range { .. }) {
            return Ok(());
        }
        match &mut pipe.src {
            Src::Slice { base, lo, hi, .. } => {
                if hi.is_empty() && !lo.is_empty() && self.reassigned(base, changed) {
                    *hi = format!("{base}.len()");
                }
                number(self, lo, "u64");
                number(self, hi, "u64");
                let of = from.builtin_deref(true).unwrap_or(from);
                self.pin_base(base, Some(of), changed, span)?;
            }
            Src::Pieces { base, size, .. } => {
                number(self, size, "u64");
                let of = from.peel_refs().builtin_index();
                self.pin_base(base, of, changed, span)?;
            }
            Src::Chars { base, lo, hi, .. } => {
                number(self, lo, "u64");
                number(self, hi, "u64");
                self.pin_base(base, None, changed, span)?;
            }
            Src::Range { lo, hi, t, .. } => {
                let t = t.clone();
                number(self, lo, &t);
                number(self, hi, &t);
            }
            Src::From { lo, t } => {
                let t = t.clone();
                number(self, lo, &t);
            }
            Src::Repeat { value, left } => {
                if let Some(n) = left {
                    number(self, n, "u64");
                }
                if self.tr.is_copy(from) && !is_literal(value) && reads(value, changed) {
                    let shown = self.tr.ty(from, span)?;
                    *value = self.temp("fixed", &shown, value);
                }
            }
            Src::Zip(a, b) | Src::Chain(a, b) => {
                self.pin_all(a, changed, span)?;
                self.pin_all(b, changed, span)?;
            }
            Src::Flat(outer, _) => self.pin_all(outer, changed, span)?,
            Src::Peek { inner, .. } => self.pin_all(inner, changed, span)?,
            _ => {}
        }
        Ok(())
    }

    /// Evaluate what an iterator is made of, which Rust does even if no item is ever asked for.
    pub fn found_now(&mut self, pipe: &mut Pipe<'tcx>, span: Span) -> R<()> {
        if pipe.live {
            return Ok(());
        }
        let from = pipe.from;
        let number = |cx: &mut Self, text: &mut String, t: &str| {
            if can_fail(text) {
                *text = cx.temp("fixed", t, text);
            }
        };
        let list = |cx: &mut Self, base: &mut String, item: Option<Ty<'tcx>>| -> R<()> {
            if !can_fail(base) {
                return Ok(());
            }
            if item.is_none_or(|t| t.ref_mutability() == Some(ty::Mutability::Mut)) {
                cx.temp("looked", "u64", &format!("{base}.len()"));
                return Ok(());
            }
            let shown = cx.tr.ty(item.unwrap().peel_refs(), span)?;
            let whole = if base.ends_with("]") && base.contains("..") { base.clone() } else { format!("{base}[..]") };
            *base = cx.temp("items", &format!("[{shown}]"), &whole);
            Ok(())
        };
        match &mut pipe.src {
            Src::Slice { base, lo, hi, .. } => {
                number(self, lo, "u64");
                number(self, hi, "u64");
                list(self, base, Some(from))?;
            }
            Src::Pieces { base, size, .. } => {
                number(self, size, "u64");
                list(self, base, None)?;
            }
            Src::Chars { base, lo, hi, .. } => {
                number(self, lo, "u64");
                number(self, hi, "u64");
                list(self, base, None)?;
            }
            Src::Range { lo, hi, t, .. } => {
                let t = t.clone();
                number(self, lo, &t);
                number(self, hi, &t);
            }
            Src::From { lo, t } => {
                let t = t.clone();
                number(self, lo, &t);
            }
            Src::Maybe { value } => {
                let shown = format!("Option<{}>", self.tr.ty(from, span)?);
                number(self, value, &shown);
            }
            Src::Repeat { value, .. } => {
                let shown = self.tr.ty(from, span)?;
                number(self, value, &shown);
            }
            Src::Zip(a, b) | Src::Chain(a, b) => {
                self.found_now(a, span)?;
                self.found_now(b, span)?;
            }
            Src::Flat(outer, _) => self.found_now(outer, span)?,
            _ => {}
        }
        Ok(())
    }

    /// The list or text that an iterator goes over: `item` is `None` for a text.
    fn pin_base(
        &mut self,
        base: &mut String,
        item: Option<Ty<'tcx>>,
        changed: &[(String, Ty<'tcx>)],
        span: Span,
    ) -> R<()> {
        if self.reassigned(base, changed) {
            let shown = match item {
                Some(t) => format!("[{}]", self.tr.ty(t, span)?),
                None => "view str".into(),
            };
            *base = self.temp("items", &shown, base);
        } else if base.contains('[') && !base.starts_with('[') && reads(base.split_once('[').unwrap().1, changed) {
            *base = self.settled_place(base)?;
        }
        Ok(())
    }

    /// Whether a place is found by a reference that changes.
    fn reassigned(&self, base: &str, changed: &[(String, Ty<'tcx>)]) -> bool {
        let refers = |t: Ty<'tcx>| t.is_ref() || t.is_adt() && !self.tr.adt_is(t, "Vec") && self.tr.holds_view(t);
        let place = paths(base).next().unwrap_or_default().to_owned();
        self.is_path(&place) && changed.iter().any(|(path, t)| refers(*t) && within(&place, path))
    }

    /// The places that code can change, with their types: what is assigned to and what is lent as a `&mut`.
    fn changed(&mut self, there: Option<Span>) -> Vec<(String, Ty<'tcx>)> {
        let thir = self.thir.clone();
        let there = there.map(Span::source_callsite);
        let mut found = Vec::new();
        for e in &thir.exprs {
            if there.is_some_and(|there| !there.contains(e.span.source_callsite())) {
                continue;
            }
            let place = match &e.kind {
                ExprKind::Assign { lhs, .. } | ExprKind::AssignOp { lhs, .. } => *lhs,
                ExprKind::Borrow { borrow_kind, arg } if borrow_kind.mutability().is_mut() => *arg,
                _ => continue,
            };
            if let Some(path) = self.path_of(place) {
                found.push((path, self.et(place)));
            }
        }
        found
    }

    /// The text of a variable or of a field of one.
    pub fn path_of(&mut self, e: ExprId) -> Option<String> {
        match self.thir.clone()[self.peel(e)].kind {
            ExprKind::VarRef { id } => self.path_of_var(id.0),
            ExprKind::UpvarRef { var_hir_id, .. } => self.path_of_var(var_hir_id.0),
            ExprKind::Field { lhs, name, .. } => {
                let owner = self.path_of(lhs)?;
                let (name, _) = self.field(self.et(lhs), name.as_usize(), self.span(e)).ok()?;
                Some(format!("{owner}.{name}"))
            }
            // A change of what a shared reference is to is no change of the variable.
            ExprKind::Deref { arg } if self.et(arg).ref_mutability() == Some(ty::Mutability::Mut) => self.path_of(arg),
            _ => None,
        }
    }

    fn path_of_var(&self, var: rustc_hir::HirId) -> Option<String> {
        match self.vars.get(&var) {
            Some(Var::Text(text)) if self.is_path(text) => Some(text.trim_start_matches("mut ").to_owned()),
            _ => None,
        }
    }
}

/// Whether a text calls something other than `len`, which can give another value the next time.
pub fn calls(text: &str) -> bool {
    text.match_indices('(')
        .any(|(at, _)| text[..at].ends_with(|c: char| c.is_alphanumeric()) && !text[..at].ends_with(".len"))
}

/// The variables in a text, with their fields.
pub fn paths(text: &str) -> impl Iterator<Item = &str> {
    text.split(|c: char| !c.is_alphanumeric() && c != '_' && c != '.')
        .flat_map(|p| p.split(".."))
        .filter(|p| !p.is_empty())
}

/// Whether one of these places is the other one or a part of it.
pub fn within(a: &str, b: &str) -> bool {
    let part = |a: &str, b: &str| a.strip_prefix(b).is_some_and(|rest| rest.is_empty() || rest.starts_with(['.', '[']));
    part(a, b) || part(b, a)
}

fn reads(text: &str, changed: &[(String, Ty<'_>)]) -> bool {
    calls(text) || paths(text).any(|p| changed.iter().any(|(path, _)| within(p, path)))
}

/// Whether evaluating a text could panic: it looks for an item or a part, divides, or calls a function.
fn can_fail(text: &str) -> bool {
    let safe =
        |name: &str| name.is_empty() || name == ".len" || name.starts_with(".to_") || name.starts_with(".wrapping_");
    let mut before = text;
    while let Some((head, _)) = before.rsplit_once('(') {
        let start = head.rfind(|c: char| !(c.is_alphanumeric() || c == '_' || c == '.')).map_or(0, |i| i + 1);
        let start = head[start..].rfind('.').map_or(start, |dot| start + dot);
        if !safe(&head[start..]) {
            return true;
        }
        before = head;
    }
    text.trim_start_matches('[').contains('[') || text.contains(" / ") || text.contains(" % ")
}
