//! An `Option<&mut T>` from a function that looks inside an enum.
//!
//! What it refers to has no place in Blood while the enum is whole. A `Copy`
//! value is read into a variable, and the same lookup puts it back at every
//! exit. For another value, the payload that it is in is taken out of the enum.
use crate::exprs::{Cx, Target, braces, is_literal, thir_of};
use crate::lent::Sought;
use crate::models::generic_first;
use crate::pats::{deref, is_mut_ref};
use crate::tr::{R, no};
use rustc_ast::ByRef;
use rustc_hir::HirId;
use rustc_hir::def_id::DefId;
use rustc_middle::thir::visit::{Visitor, walk_expr};
use rustc_middle::thir::{Expr, ExprId, ExprKind, Pat, PatKind, StmtId, StmtKind, Thir};
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;
use std::collections::HashSet;

/// What a lookup does where it finds something.
#[derive(Clone, Default, PartialEq)]
pub enum How {
    /// Keep the indices of the place.
    #[default]
    Place,
    /// Only say so.
    Ask,
    /// Copy the value into this variable.
    Read(String),
    /// Change it to the value of this variable.
    Write(String),
}

/// Functions of the standard library that look something up and change nothing.
const LOOKS: &[&str] = &[
    "slice::get",
    "slice::get_mut",
    "slice::first",
    "slice::first_mut",
    "slice::last",
    "slice::last_mut",
    "slice::len",
    "slice::is_empty",
    "Vec::len",
    "Vec::is_empty",
    "Option::as_ref",
    "Option::as_mut",
    "Option::filter",
    "Option::is_some",
    "Option::is_none",
];

/// A pattern for a place that is already behind its reference.
pub fn behind<'a, 'tcx>(mut pat: &'a Pat<'tcx>, t: Ty<'tcx>) -> (&'a Pat<'tcx>, Ty<'tcx>) {
    while let (PatKind::Deref { subpattern, .. }, false) = (&pat.kind, t.is_ref()) {
        pat = subpattern;
    }
    deref(pat, t)
}

/// Whether a value of this type can hold a reference.
fn keeps(t: Ty<'_>) -> bool {
    t.walk()
        .any(|a| a.as_region().is_some() || a.as_type().is_some_and(|t| t.is_ref() || t.is_closure() || t.is_trait()))
}

/// What a `let` took out and will put back.
pub struct Loan {
    /// The number of refills before.
    open: usize,
    /// The variables that can refer to it.
    vars: HashSet<HirId>,
}

/// Looks for the use of some variables.
struct Mentions<'a, 'tcx> {
    thir: &'a Thir<'tcx>,
    vars: &'a HashSet<HirId>,
    found: bool,
}

impl<'a, 'tcx> Visitor<'a, 'tcx> for Mentions<'a, 'tcx> {
    fn thir(&self) -> &'a Thir<'tcx> {
        self.thir
    }
    fn visit_expr(&mut self, e: &'a Expr<'tcx>) {
        match &e.kind {
            ExprKind::VarRef { id } | ExprKind::UpvarRef { var_hir_id: id, .. } => {
                self.found |= self.vars.contains(&id.0);
            }
            ExprKind::Closure(clo) => clo.upvars.iter().for_each(|&e| self.visit_expr(&self.thir[e])),
            _ => walk_expr(self, e),
        }
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// Whether a function changes nothing and gives the same each time, so that it can run again.
    fn only_looks(&mut self, def: DefId, seen: &mut HashSet<DefId>) -> R<bool> {
        if !seen.insert(def) {
            return Ok(true);
        }
        let Some(local) = def.as_local() else { return Ok(false) };
        let (thir, _) = thir_of(self.tr, local)?;
        let tcx = self.tr.tcx;
        for e in thir.exprs.iter() {
            match &e.kind {
                ExprKind::Assign { .. }
                | ExprKind::AssignOp { .. }
                | ExprKind::InlineAsm(_)
                | ExprKind::StaticRef { .. }
                | ExprKind::Loop { .. } => return Ok(false),
                ExprKind::Closure(clo) if !self.only_looks(clo.closure_id.to_def_id(), seen)? => return Ok(false),
                ExprKind::Call { fun, .. } => {
                    let ty::FnDef(def, generic) = *thir[*fun].ty.kind() else { return Ok(false) };
                    let parent = tcx.opt_parent(def).filter(|p| tcx.is_trait(*p));
                    let items = tcx.lang_items();
                    let traits = [
                        items.deref_trait(),
                        items.deref_mut_trait(),
                        items.index_trait(),
                        items.index_mut_trait(),
                        items.branch_fn().and_then(|f| tcx.opt_parent(f)),
                        items.from_residual_fn().and_then(|f| tcx.opt_parent(f)),
                    ];
                    let named = parent.is_some_and(|p| traits.contains(&Some(p)));
                    // An index of a type of the crate runs a function of the crate.
                    let of = generic.skip_binder().types().next().map(|t| t.peel_refs());
                    if let (true, Some(ty::Adt(of, _))) = (named, of.map(|t| t.kind()))
                        && of.did().is_local()
                    {
                        for own in self.own_methods(parent.unwrap(), of.did()) {
                            if !self.only_looks(own, seen)? {
                                return Ok(false);
                            }
                        }
                        continue;
                    }
                    let known = named
                        || tcx.is_constructor(def)
                        || LOOKS.contains(&self.std_name(def).as_str())
                        || self.std_name(def).starts_with("int::");
                    if !known && !self.only_looks(def, seen)? {
                        return Ok(false);
                    }
                }
                _ => {}
            }
        }
        Ok(true)
    }

    /// The functions of the implementations of a trait for a type of the crate.
    fn own_methods(&self, of_trait: DefId, of: DefId) -> Vec<DefId> {
        let tcx = self.tr.tcx;
        let is_of = |i: &DefId| matches!(tcx.type_of(*i).instantiate_identity().skip_norm_wip().kind(), ty::Adt(d, _) if d.did() == of);
        let methods = |i| tcx.associated_items(i).in_definition_order().filter(|i| i.is_fn()).map(|i| i.def_id);
        tcx.all_impls(of_trait).filter(is_of).flat_map(methods).collect()
    }

    /// Run the body of a lookup in a place where `?` and `return None` only leave it.
    pub fn looking<T>(&mut self, body: ExprId, f: impl FnOnce(&mut Self, ExprId) -> R<T>) -> R<T> {
        self.made += 1;
        let id = self.made;
        let returns = crate::exprs::has_return(&self.thir);
        let saved = self.returns.replace(id);
        let closure = std::mem::replace(&mut self.in_closure, true);
        let old = self.output.replace(self.tr.tcx.types.unit);
        let mut made = None;
        let done = if returns {
            self.with_ahead(vec![Target::Return(id)], None, |cx| {
                made = Some(f(cx, body)?);
                cx.push("break");
                Ok(None)
            })
            .map(|_| ())
        } else {
            f(self, body).map(|v| made = Some(v))
        };
        self.returns = saved;
        self.in_closure = closure;
        self.output = old;
        done.map(|()| made.unwrap())
    }

    /// The lookup in `body`, whose value is copied and put back.
    pub fn found_value(&mut self, def: DefId, body: ExprId, span: Span) -> R<(String, String)> {
        let of = generic_first(self.et(body)).builtin_deref(true).unwrap();
        if !self.tr.is_copy(of) || !self.only_looks(def, &mut HashSet::new())? {
            return no(span, "an `Option<&mut T>` to a part of an enum");
        }
        let params: Vec<_> = self.thir.params.iter().filter_map(|p| p.pat.clone()).collect();
        let mut bases = Vec::new();
        for pat in &params {
            let t = self.mono(pat.ty);
            let mut texts = Vec::new();
            pat.walk_always(|p| {
                if let PatKind::Binding { var, .. } = &p.kind {
                    texts.push(self.var_text(var.0));
                }
            });
            if !is_mut_ref(t) {
                if t.walk().any(|a| a.as_type().is_some_and(|t| t.is_ref())) {
                    return no(span, "a lookup inside an enum with a borrowed key");
                }
                continue;
            }
            for text in texts {
                let steady = |text: &str| {
                    text.split('[')
                        .skip(1)
                        .all(|p| p.split(']').next().is_some_and(|i| is_literal(i) || self.fixed.contains(i)))
                };
                match text {
                    Some(text) if self.is_path(&text) || steady(&text) && text.contains('[') => bases.push(text),
                    _ => return no(span, "a lookup inside this value"),
                }
            }
        }
        let shown = self.tr.ty(of, span)?;
        let zero = self.zero(of, span)?;
        let value = self.temp("part", &shown, &zero);
        let found = self.look(body, How::Read(value.clone()))?;
        self.found_back(body, &found, value, bases).map(|value| (found, value))
    }

    fn found_back(&mut self, body: ExprId, found: &str, value: String, bases: Vec<String>) -> R<String> {
        if self.reading {
            // A lookup in another one, which writes in its own turn.
            return Ok(value);
        }
        let vars = self.vars.clone();
        let (lines, _) = self.buffer(|cx| {
            let mut sought = Sought { how: How::Write(value.clone()), ..Sought::default() };
            cx.looking(body, |cx, body| cx.seek(body, &mut sought))
        })?;
        self.vars = vars;
        let back = format!("if {found} {}", braces(&lines));
        self.found_in.insert(back.clone(), bases);
        self.refills.push((self.loops.len(), back));
        Ok(value)
    }

    /// Whether a lookup finds something, in a variable.
    pub fn look(&mut self, body: ExprId, how: How) -> R<String> {
        let vars = self.vars.clone();
        let mut sought = Sought { how, found: self.fresh("found"), ..Sought::default() };
        self.push(format!("let {} = false", sought.found));
        let outer = std::mem::replace(&mut self.reading, true);
        let done = self.looking(body, |cx, body| cx.seek(body, &mut sought));
        self.reading = outer;
        self.vars = vars;
        done.map(|()| sought.found)
    }

    /// What a lookup does with the place that it found.
    pub fn found_here(&mut self, place: &str, sought: &Sought) -> bool {
        match &sought.how {
            How::Place => return false,
            How::Ask => {}
            How::Read(name) => self.push(format!("{name} = {place}")),
            How::Write(name) => {
                let place = self.flat(place.to_owned());
                self.push(format!("{place} = {name}"));
                return true;
            }
        }
        self.push(format!("{} = true", sought.found));
        true
    }

    /// `match self { A(x) => x.get_mut(i), B(x) => … }` in a lookup.
    pub fn seek_match(&mut self, e: ExprId, sought: &mut Sought) -> R<()> {
        let span = self.span(e);
        let thir = self.thir.clone();
        let ExprKind::Match { scrutinee, arms, .. } = &thir[self.peel(e)].kind else { unreachable!() };
        if sought.how == How::Place {
            return no(span, "an `Option<&mut T>` to a part of an enum");
        }
        let mutable = arms.iter().any(|&a| self.subject_is_mut(&thir[a].pattern, *scrutinee));
        let (place, t) = self.mut_subject(*scrutinee)?;
        let mut texts = Vec::new();
        for &a in arms {
            let arm = &thir[a];
            if arm.guard.is_some() {
                return no(arm.span, "a guard in a lookup");
            }
            let vars = self.vars.clone();
            let (text, conds, lines) = if mutable {
                let (text, conds, back, lets, changed) = self.taking(&arm.pattern, &place, t)?;
                let lines = self.taken_arm(back, lets, changed, false, None, |cx| {
                    cx.buffer(|cx| cx.seek(arm.body, sought)).map(|b| b.0)
                })?;
                (text, conds, lines)
            } else {
                let (pat, t) = behind(&arm.pattern, t);
                let tested = self.pattern(pat, t)?;
                let mut lines = self.changeable(&tested.binds, arm.span)?;
                lines.extend(self.buffer(|cx| cx.seek(arm.body, sought))?.0);
                (tested.text, tested.conds, lines)
            };
            self.vars = vars;
            let shown = if conds.is_empty() { text } else { format!("{text} if {}", conds.join(" && ")) };
            texts.push(crate::pats::arm(&shown, lines, false));
        }
        let head = if mutable { self.taken_whole(&place, t, span)? } else { place };
        self.push(format!("match {head} {{\n{}\n}}", texts.join("\n")));
        Ok(())
    }

    /// The value of a place that a `match` puts back. Blood does not move out of an element of a list,
    /// so a variant that holds nothing takes its place there.
    pub fn taken_whole(&mut self, place: &str, t: Ty<'tcx>, span: Span) -> R<String> {
        if self.tr.is_copy(t) {
            return Ok(place.to_owned());
        }
        if !place.contains('[') {
            return Ok(format!("move {place}"));
        }
        let empty = match t.kind() {
            ty::Adt(def, _) if def.is_enum() => def.variants().iter_enumerated().find(|v| v.1.fields.is_empty()),
            _ => None,
        };
        let filler = match empty {
            Some((empty, _)) => self.tr.construct(t, empty, Vec::new(), span)?,
            None => self.empty_variant(t, span)?,
        };
        let shown = self.tr.ty(t, span)?;
        let whole = self.temp("whole", &shown, &format!("std.mem.replace(mut {place}, {filler})"));
        Ok(format!("move {whole}"))
    }

    /// `lookup.filter(f)` in a lookup.
    pub fn seek_filter(&mut self, args: &[ExprId], sought: &mut Sought, span: Span) -> R<()> {
        let by_mut = generic_first(self.et(args[0]));
        let Some((cond, place)) = self.mut_lookup(args[0])? else { return no(span, "`filter` on this lookup") };
        let clo = self.closure_of(args[1])?;
        let (lines, ()) = self.buffer(|cx| {
            let good = cx.apply(&clo, vec![(place.clone(), by_mut)], span)?;
            let (lines, ()) = cx.buffer(|cx| cx.sought(&place, sought, span))?;
            cx.push(format!("if {good} {}", braces(&lines)));
            Ok(())
        })?;
        self.push(format!("if {cond} {}", braces(&lines)));
        Ok(())
    }

    /// Whether `lookup.is_some()` can be told without a place for what is found.
    pub fn is_found(&mut self, e: ExprId) -> R<Option<String>> {
        let open = self.refills.len();
        let direct = |cx: &mut Cx<'_, 'tcx>| cx.mut_lookup(e).map(|_| cx.refills.len() == open);
        if !self.is_local_lookup(e) || self.trial(direct).unwrap_or(false) {
            return Ok(None);
        }
        self.in_lookup(e, |cx, def, body, span| {
            if !cx.only_looks(def, &mut HashSet::new())? {
                return no(span, "an `Option<&mut T>` to a part of an enum");
            }
            cx.look(body, How::Ask)
        })
        .map(Some)
    }

    fn in_lookup<T>(&mut self, e: ExprId, f: impl FnOnce(&mut Self, DefId, ExprId, Span) -> R<T>) -> R<T> {
        let span = self.span(e);
        let inner = self.peel(e);
        let ExprKind::Call { fun, args, .. } = &self.thir.clone()[inner].kind else { unreachable!() };
        let ty::FnDef(def, generic) = *self.et(*fun).kind() else { unreachable!() };
        let (def, generic) = self.resolve(def, generic.no_bound_vars().unwrap(), span)?;
        self.expand_call(def, generic, args, span, |cx, body| f(cx, def, body, span))
    }

    /// Put back what was taken out since there were `open` refills.
    pub fn put_back(&mut self, open: usize) {
        while self.refills.len() > open {
            let (_, line) = self.refills.pop().unwrap();
            if !line.is_empty() {
                self.push(line);
            }
        }
    }

    /// Put back what a `let` took out, if it doesn't keep a reference.
    pub fn end_lent(&mut self, pat: &Pat<'tcx>, open: usize) {
        let mut kept = keeps(self.mono(pat.ty));
        pat.walk_always(|p| {
            if let PatKind::Binding { mode, ty, .. } = &p.kind {
                kept |= !matches!(mode.0, ByRef::No) || keeps(self.mono(*ty));
            }
        });
        if !kept {
            self.put_back_lent(open);
        }
    }

    fn put_back_lent(&mut self, open: usize) {
        if self.refills.len() <= open {
            return;
        }
        let left = self.out.last().and_then(|l| l.lines().last()).unwrap_or("");
        let left = ["return", "break", "continue"].iter().any(|k| left.starts_with(k));
        let outliving = self.outliving(open, false, left);
        let mut lent = Vec::new();
        for refill in self.refills.split_off(open) {
            if crate::host::is_drop(&refill.1) { self.refills.push(refill) } else { lent.push(refill.1) }
        }
        let last = self.out.last().and_then(|l| l.lines().last()).unwrap_or("");
        if !["return", "break", "continue"].iter().any(|k| last.starts_with(k)) {
            for line in lent.into_iter().rev() {
                self.push(line);
            }
        }
        self.refills.extend(outliving);
    }

    /// Note which variables a `let` leaves with a reference into something.
    pub fn note_loan(&self, loans: &mut Vec<Loan>, pat: &Pat<'tcx>, open: usize) {
        let (mut all, mut refs) = (HashSet::new(), HashSet::new());
        pat.walk_always(|p| {
            if let PatKind::Binding { var, mode, ty, .. } = &p.kind {
                all.insert(var.0);
                if !matches!(mode.0, ByRef::No) || keeps(self.mono(*ty)) {
                    refs.insert(var.0);
                }
            }
        });
        for loan in loans.iter_mut() {
            loan.vars.extend(&refs);
        }
        if self.refills.len() > open {
            loans.push(Loan { open, vars: all });
        }
    }

    /// Put back what nothing in the rest of a block can refer to.
    pub fn end_loans(&mut self, loans: &mut Vec<Loan>, after: &[StmtId], tail: Option<ExprId>) {
        while let Some(loan) = loans.last() {
            let thir = self.thir.clone();
            let mut later = Mentions { thir: &thir, vars: &loan.vars, found: false };
            for stmt in after {
                later.visit_stmt(&thir[*stmt]);
            }
            if let Some(e) = tail {
                later.visit_expr(&thir[e]);
            }
            if later.found {
                return;
            }
            self.put_back_lent(loan.open);
            loans.pop();
        }
    }

    /// The place that `lookup.unwrap()` refers to, for a lookup of the form `match x { A(y) => y.get_mut(i), _ => None }`.
    /// `y` is taken out of `x`. `none` runs where there is nothing, in place of a value of the type it is given.
    pub fn found_payload(&mut self, e: ExprId, none: &dyn Fn(&mut Self, &str) -> R<Vec<String>>) -> R<Option<String>> {
        if !self.is_local_lookup(e) || self.trial(|cx| cx.mut_lookup(e)).is_ok() {
            return Ok(None);
        }
        self.in_lookup(e, |cx, _, body, span| {
            let thir = cx.thir.clone();
            let mut inner = cx.peel(body);
            while let ExprKind::Block { block } = &thir[inner].kind
                && let (true, Some(last)) = (thir[*block].stmts.is_empty(), thir[*block].expr)
            {
                inner = cx.peel(last);
            }
            let ExprKind::Match { scrutinee, arms, .. } = &thir[inner].kind else { return Ok(None) };
            let empty =
                |cx: &Self, e: ExprId| matches!(&thir[cx.peel(e)].kind, ExprKind::Adt(a) if a.fields.is_empty());
            let some: Vec<_> = arms.iter().copied().filter(|&a| !empty(cx, thir[a].body)).collect();
            let [some] = some[..] else { return Ok(None) };
            let arm = &thir[some];
            if crate::exprs::has_return(&thir) || arms.iter().any(|&a| thir[a].guard.is_some()) {
                return Ok(None);
            }
            let (place, t) = cx.mut_subject(*scrutinee)?;
            let place = cx.settled_place(&place)?;
            let (pat, t) = behind(&arm.pattern, t);
            let PatKind::Variant { variant_index, subpatterns, .. } = &pat.kind else { return Ok(None) };
            let [sub] = &subpatterns[..] else { return Ok(None) };
            let ty::Adt(def, args) = *t.kind() else { return Ok(None) };
            if def.variant(*variant_index).fields.len() != 1 || cx.tr.is_copy(t) || place.contains('[') {
                return Ok(None);
            }
            let field = &def.variant(*variant_index).fields[sub.field];
            let of = cx.tr.tcx.normalize_erasing_regions(cx.tr.env(), field.ty(cx.tr.tcx, args));
            let shown = cx.tr.ty(of, span)?;
            let (part, rest) = (cx.fresh("v"), cx.fresh("rest"));
            let mut lines = vec![format!("{place} = move {rest}")];
            lines.extend(none(cx, &shown)?);
            let name = crate::tr::variant_name(def.variant(*variant_index));
            let field = match def.variant(*variant_index).ctor_kind() {
                None => format!("{{ {}: {part} }}", crate::tr::field_name(field)),
                _ => format!("({part})"),
            };
            let given = cx.passed(&part, of);
            let taken = cx.temp(
                "lent",
                &shown,
                &format!("match move {place} {{\n.{name}{field} => {given}\n{rest} => {}\n}}", braces(&lines)),
            );
            let back = cx.tr.construct(t, *variant_index, vec![(sub.field.as_usize(), cx.passed(&taken, of))], span)?;
            cx.refills.push((cx.loops.len(), format!("{place} = {back}")));
            cx.bind(&sub.pattern, &taken, of)?;
            if let Some((cond, found)) = cx.mut_lookup(arm.body)? {
                let lines = none(cx, "()")?;
                cx.push(format!("if !({cond}) {}", braces(&lines)));
                return Ok(Some(found));
            }
            cx.some_place(arm.body).map(Some)
        })
    }

    /// Whether all that is done with a variable is to lend it.
    pub fn only_lent(&self, var: HirId) -> bool {
        let is_var = |e: ExprId| matches!(&self.thir[e].kind, ExprKind::VarRef { id } if id.0 == var);
        let shared = |e: &rustc_middle::thir::Expr<'tcx>| matches!(e.kind, ExprKind::Borrow { borrow_kind: rustc_middle::mir::BorrowKind::Shared, arg } if is_var(self.peel(arg)));
        let uses = self.thir.exprs.indices().filter(|&e| is_var(e)).count();
        uses == self.thir.exprs.iter().filter(|e| shared(e)).count()
    }

    /// Whether all that is done with a `&mut` binding is to read through it.
    pub fn only_read(&self, var: HirId) -> bool {
        let is_var = |e: ExprId| matches!(&self.thir[e].kind, ExprKind::VarRef { id } if id.0 == var);
        // Whether a place is a part of what the variable refers to.
        let inside = |e: ExprId| {
            let mut at = self.peel(e);
            loop {
                at = match &self.thir[at].kind {
                    ExprKind::Deref { arg } => self.peel(*arg),
                    ExprKind::Field { lhs, .. } | ExprKind::Index { lhs, .. } => self.peel(*lhs),
                    ExprKind::Borrow { arg, .. } => self.peel(*arg),
                    _ => break is_var(at),
                };
            }
        };
        let (mut all, mut read) = (0, 0);
        for e in self.thir.exprs.indices() {
            all += usize::from(is_var(e));
            match &self.thir[e].kind {
                ExprKind::Deref { arg } => read += usize::from(is_var(self.peel(*arg))),
                ExprKind::Borrow { borrow_kind: rustc_middle::mir::BorrowKind::Shared, .. } => {}
                ExprKind::Borrow { arg, .. } | ExprKind::RawBorrow { arg, .. } if inside(*arg) => return false,
                ExprKind::Assign { lhs, .. } | ExprKind::AssignOp { lhs, .. } if inside(*lhs) => return false,
                // The pattern may take a `&mut` from it.
                ExprKind::Match { scrutinee: from, .. } | ExprKind::Let { expr: from, .. }
                    if inside(*from) && !self.tr.is_copy(self.et(*from)) =>
                {
                    return false;
                }
                _ => {}
            }
        }
        let bound = self.thir.stmts.iter().any(|s| match &s.kind {
            StmtKind::Let { initializer: Some(from), .. } => inside(*from) && !self.tr.is_copy(self.et(*from)),
            _ => false,
        });
        all == read && !bound
    }

    /// Whether a pattern takes parts of a `&mut` value, all of which are only read.
    pub fn reads_parts(&self, pat: &Pat<'tcx>) -> bool {
        crate::pats::binds(pat) && !self.lends_mut(pat)
    }

    /// Whether a pattern lends a part that something can change.
    pub fn lends_mut(&self, pat: &Pat<'tcx>) -> bool {
        let mut found = false;
        pat.walk_always(|p| {
            if let PatKind::Binding { mode, ty, var, .. } = &p.kind {
                let by_mut = matches!(mode.0, ByRef::Yes(_, ty::Mutability::Mut)) || is_mut_ref(self.mono(*ty));
                found |= by_mut && !self.reading && !self.only_read(var.0);
            }
        });
        found
    }
}
