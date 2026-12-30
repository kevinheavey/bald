//! Values with a `Drop` implementation, and enums, options and lists of what must be dropped.
//!
//! An `Option` or a list has an empty value to leave behind when it is moved, as a
//! file has. Other values have none, so their drop is left out after a move, which
//! only works where every way to that point moves them, or none does.
use crate::exprs::Cx;
use crate::host::Dropped;
use crate::tr::{FnOut, R, Tr, field_name, no, variant_name};
use rustc_hir::def::CtorKind;
use rustc_middle::thir::visit::{self, Visitor};
use rustc_middle::thir::{self, ExprId, ExprKind, Thir};
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;
use std::collections::{BTreeSet, HashMap, HashSet};

/// What drops a value, or a part of one.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum How<'tcx> {
    /// A type of the runtime, which has an empty state.
    Host(&'static str),
    /// A lock, which Blood asks to use up.
    Lock,
    /// `Drop::drop` of the crate. The fields are parts of their own.
    Guard(Ty<'tcx>),
    /// An `Option` or a `Vec` that Blood can replace by an empty one.
    Emptied(Ty<'tcx>),
    /// Any other of them, or another enum.
    Variants(Ty<'tcx>),
}

impl How<'_> {
    /// Whether an empty value can take its place.
    pub fn is_emptied(self) -> bool {
        matches!(self, How::Host(_) | How::Emptied(_))
    }
}

/// The functions and services that some statements ask for.
pub type Asks = (BTreeSet<String>, BTreeSet<&'static str>);

/// The mark, among a function's calls, of a value with a `Drop` implementation.
pub const GUARD: &str = "a value with a `Drop` implementation";

impl<'tcx> Tr<'tcx> {
    /// The statements that drop what `place` holds, in Rust's order.
    pub fn drop_lines(&mut self, place: &str, t: Ty<'tcx>, asks: &mut Asks, span: Span) -> R<Vec<String>> {
        let parts = match self.dropped(t) {
            Dropped::Never => return Ok(Vec::new()),
            Dropped::Fields(parts) => parts,
            Dropped::Inside => return no(span, format!("dropping a `{t}`")),
        };
        let mut lines = Vec::new();
        for (at, how) in parts {
            lines.push(match how {
                How::Host(kind) => {
                    asks.1.insert("std.sys.Fs");
                    if kind == "rs.BufWriter" {
                        asks.1.insert("std.os.Libc");
                    }
                    format!("{kind}.drop(mut {place}{at})")
                }
                How::Lock => crate::locks::end(&format!("{place}{at}")),
                How::Guard(t) => {
                    if self.carries(t) {
                        return no(span, format!("dropping a `{t}`, which has a `&mut` field"));
                    }
                    let ty::Adt(def, args) = t.kind() else { unreachable!() };
                    let method = self.tcx.adt_destructor(def.did()).unwrap().did;
                    let name = self.instance(method, args);
                    asks.0.insert(name.clone());
                    asks.0.insert(GUARD.into());
                    format!("{name}(mut {place}{at})")
                }
                How::Emptied(t) | How::Variants(t) => {
                    let name = self.drop_helper(t, how.is_emptied(), span)?;
                    asks.0.insert(name.clone());
                    format!("{name}({} {place}{at})", if how.is_emptied() { "mut" } else { "move" })
                }
            });
        }
        Ok(lines)
    }

    /// The function that drops an option, a list or an enum.
    fn drop_helper(&mut self, t: Ty<'tcx>, emptied: bool, span: Span) -> R<String> {
        let shown = self.ty(t, span)?;
        let short = self.short(t);
        self.helper(format!("drop {shown}"), format!("drop_{short}"), |tr, name| {
            let mut asks = Asks::default();
            let ty::Adt(def, args) = t.kind() else { return no(span, format!("dropping a `{t}`")) };
            let held = |tr: &mut Self, from: &str, of: Ty<'tcx>, asks: &mut Asks| -> R<String> {
                let shown = tr.ty(of, span)?;
                let lines = tr.drop_lines("held", of, asks, span)?;
                Ok(format!("let held: {shown} = {from}\n{}\n", lines.join("\n")))
            };
            let body = if tr.adt_is(t, "Vec") {
                let inner = held(tr, "item", args.type_at(0), &mut asks)?;
                let from = if emptied { "std.mem.replace(mut x, [])" } else { "move x" };
                format!("{{\nfor item in {from} {{\n{inner}}}\n}}")
            } else if tr.adt_is(t, "Option") {
                let inner = held(tr, "item", args.type_at(0), &mut asks)?;
                let from = if emptied { "std.mem.replace(mut x, .None)" } else { "move x" };
                format!("{{\nmatch {from} {{\n.Some(item) => {{\n{inner}}}\n.None => {{}}\n}}\n}}")
            } else {
                let mut arms = String::new();
                for variant in def.variants() {
                    let (mut names, mut inner) = (Vec::new(), String::new());
                    for (i, field) in variant.fields.iter().enumerate() {
                        let of = tr.tcx.normalize_erasing_regions(tr.env(), field.ty(tr.tcx, args));
                        let item = format!("item{i}");
                        let used = tr.dropped(of) != Dropped::Never;
                        if used {
                            // Each `held` is in a block of its own, for the name.
                            let one = held(tr, &item, of, &mut asks)?;
                            inner.push_str(&if variant.fields.len() == 1 { one } else { format!("{{\n{one}}}\n") });
                        }
                        names.push((field_name(field), if used { item } else { "_".to_owned() }));
                    }
                    let shown = match variant.ctor_kind() {
                        Some(CtorKind::Const) => String::new(),
                        Some(CtorKind::Fn) => {
                            format!("({})", names.into_iter().map(|n| n.1).collect::<Vec<_>>().join(", "))
                        }
                        None => {
                            let all = names.len();
                            let mut list: Vec<_> = (names.into_iter().filter(|n| n.1 != "_"))
                                .map(|(field, item)| format!("{field}: {item}"))
                                .collect();
                            if list.len() < all {
                                list.push("..".into());
                            }
                            format!(" {{ {} }}", list.join(", "))
                        }
                    };
                    let inner = if inner.is_empty() { "{}".to_owned() } else { format!("{{\n{inner}}}") };
                    arms.push_str(&format!(".{}{shown} => {inner}\n", variant_name(variant)));
                }
                format!("{{\nmatch move x {{\n{arms}}}\n}}")
            };
            Ok(FnOut {
                name: name.to_owned(),
                head: format!("fn {name}({} x: {shown})", if emptied { "mut" } else { "move" }),
                result: String::new(),
                body,
                calls: asks.0,
                needs: asks.1,
            })
        })
    }
}

/// When a use of a variable that moves out of it is reached, seen from its declaration.
#[derive(Clone, Debug, PartialEq)]
pub enum Reached {
    Always,
    /// In an arm of each of these, which are the last thing before the variable goes,
    /// and in this expression, which is only left by a jump beyond the variable.
    Within(Vec<ExprId>, Option<ExprId>),
    Sometimes,
}

/// The uses of a body's variables, by the expression.
#[derive(Clone, Default)]
pub struct Uses {
    reached: HashMap<ExprId, Reached>,
    /// The variables that some arms of an `if` or a `match` move.
    split: HashMap<ExprId, Vec<thir::LocalVarId>>,
    exits: HashSet<ExprId>,
}

/// An `if` or a `match` whose arms drop what goes after it.
#[derive(Clone)]
pub struct Split {
    /// The refills from here on.
    from: usize,
    /// The arms that are not written yet.
    arms: Vec<ExprId>,
    /// The `then` of an `if` without an `else`.
    pub absent: Option<ExprId>,
}

#[derive(Clone, Copy, PartialEq)]
enum Frame {
    /// Not every way runs it. The `if` or `match`, and since which variable it comes last.
    Choice(Option<(ExprId, usize)>),
    /// A jump may lead to its end.
    Target,
    /// It ends in a jump. Whether that must be a `return`.
    Leaves(ExprId, bool),
}

struct Walk<'a, 'tcx> {
    thir: &'a Thir<'tcx>,
    ids: HashMap<*const thir::Expr<'tcx>, ExprId>,
    frames: Vec<Frame>,
    /// The frames around each variable, and its number.
    declared: HashMap<thir::LocalVarId, (usize, usize)>,
    /// Nothing comes after this expression in the blocks of the variables from this number on.
    last_since: usize,
    uses: Uses,
}

impl<'a, 'tcx> Walk<'a, 'tcx> {
    fn within(&mut self, frame: Frame, f: impl FnOnce(&mut Self)) {
        self.frames.push(frame);
        f(self);
        self.frames.pop();
    }

    /// Declare again, here, what the condition of an `if` binds.
    fn redeclare(&mut self, cond: ExprId) {
        match &self.thir[cond].kind {
            ExprKind::Scope { value: e, .. } => self.redeclare(*e),
            ExprKind::LogicalOp { lhs, rhs, .. } => {
                self.redeclare(*lhs);
                self.redeclare(*rhs);
            }
            ExprKind::Let { pat, .. } => self.visit_pat(pat),
            _ => {}
        }
    }

    fn reached(&self, var: thir::LocalVarId) -> Reached {
        let (from, number) = self.declared.get(&var).copied().unwrap_or((0, 0));
        let inside = &self.frames[from.min(self.frames.len())..];
        let mut arms = Vec::new();
        for frame in inside.iter().rev() {
            match *frame {
                Frame::Leaves(e, returns) if returns || !inside.contains(&Frame::Target) => {
                    return Reached::Within(arms, Some(e));
                }
                Frame::Choice(Some((e, since))) if since <= number => arms.push(e),
                _ => return Reached::Sometimes,
            }
        }
        if arms.is_empty() { Reached::Always } else { Reached::Within(arms, None) }
    }

    /// Visit something after which more is done.
    fn before_more(&mut self, f: impl FnOnce(&mut Self)) {
        let since = std::mem::replace(&mut self.last_since, self.declared.len() + 1);
        f(self);
        self.last_since = since;
    }
}

/// Finds a `break` or `continue`.
struct Jumps<'a, 'tcx>(&'a Thir<'tcx>, bool);

impl<'a, 'tcx> Visitor<'a, 'tcx> for Jumps<'a, 'tcx> {
    fn thir(&self) -> &'a Thir<'tcx> {
        self.0
    }

    fn visit_expr(&mut self, expr: &'a thir::Expr<'tcx>) {
        self.1 |= matches!(expr.kind, ExprKind::Break { .. } | ExprKind::Continue { .. });
        visit::walk_expr(self, expr);
    }
}

impl<'a, 'tcx> Visitor<'a, 'tcx> for Walk<'a, 'tcx> {
    fn thir(&self) -> &'a Thir<'tcx> {
        self.thir
    }

    fn visit_pat(&mut self, pat: &'a thir::Pat<'tcx>) {
        if let thir::PatKind::Binding { var, .. } = &pat.kind {
            let number = self.declared.len() + 1;
            self.declared.insert(*var, (self.frames.len(), number));
        }
        visit::walk_pat(self, pat);
    }

    fn visit_block(&mut self, block: &'a thir::Block) {
        let inner = |walk: &mut Self| {
            for (i, &stmt) in block.stmts.iter().enumerate() {
                match &walk.thir[stmt].kind {
                    thir::StmtKind::Expr { expr, .. } if block.expr.is_none() && i + 1 == block.stmts.len() => {
                        walk.visit_expr(&walk.thir[*expr]);
                    }
                    thir::StmtKind::Expr { expr, .. } => {
                        walk.before_more(|walk| walk.visit_expr(&walk.thir[*expr]));
                    }
                    thir::StmtKind::Let { pattern, initializer, else_block, .. } => {
                        walk.before_more(|walk| {
                            if let Some(e) = initializer {
                                walk.visit_expr(&walk.thir[*e]);
                            }
                            if let Some(b) = else_block {
                                walk.within(Frame::Choice(None), |walk| walk.visit_block(&walk.thir[*b]));
                            }
                        });
                        walk.visit_pat(pattern);
                    }
                }
            }
            if let Some(e) = block.expr {
                walk.visit_expr(&walk.thir[e]);
            }
        };
        if block.targeted_by_break { self.within(Frame::Target, inner) } else { inner(self) }
    }

    fn visit_expr(&mut self, expr: &'a thir::Expr<'tcx>) {
        let id = self.ids[&std::ptr::from_ref(expr)];
        let thir = self.thir;
        let leaves = match &expr.kind {
            ExprKind::Return { .. } => Some(true),
            ExprKind::Break { .. } | ExprKind::Continue { .. } => Some(false),
            ExprKind::Block { .. } | ExprKind::Call { .. } if expr.ty.is_never() => {
                let mut jumps = Jumps(thir, false);
                visit::walk_expr(&mut jumps, expr);
                Some(!jumps.1)
            }
            _ => None,
        };
        if let Some(returns) = leaves {
            return self.within(Frame::Leaves(id, returns), |walk| match &expr.kind {
                ExprKind::Return { value: Some(e) } => walk.visit_expr(&thir[*e]),
                ExprKind::Block { block } => walk.visit_block(&thir[*block]),
                _ => walk.before_more(|walk| visit::walk_expr(walk, expr)),
            });
        }
        let since = self.last_since;
        match &expr.kind {
            ExprKind::Scope { value, .. } => self.visit_expr(&thir[*value]),
            ExprKind::Block { block } => self.visit_block(&thir[*block]),
            ExprKind::VarRef { id: var } | ExprKind::UpvarRef { var_hir_id: var, .. } => {
                let reached = self.reached(*var);
                if let Reached::Within(arms, exit) = &reached {
                    for &e in arms {
                        self.uses.split.entry(e).or_default().push(*var);
                    }
                    self.uses.exits.extend(exit);
                }
                self.uses.reached.insert(id, reached);
            }
            ExprKind::If { cond, then, else_opt, .. } => {
                self.before_more(|walk| walk.visit_expr(&thir[*cond]));
                let choice = Frame::Choice(else_opt.map(|_| (id, since)));
                self.within(choice, |walk| {
                    walk.redeclare(*cond);
                    walk.visit_expr(&thir[*then]);
                });
                if let Some(e) = else_opt {
                    self.within(choice, |walk| walk.visit_expr(&thir[*e]));
                }
            }
            ExprKind::LogicalOp { lhs, rhs, .. } => {
                self.before_more(|walk| {
                    walk.visit_expr(&thir[*lhs]);
                    walk.within(Frame::Choice(None), |walk| walk.visit_expr(&thir[*rhs]));
                });
            }
            ExprKind::Match { scrutinee, arms, .. } => {
                self.before_more(|walk| walk.visit_expr(&thir[*scrutinee]));
                for &arm in arms {
                    let arm = &thir[arm];
                    let inner = |walk: &mut Self| {
                        walk.visit_pat(&arm.pattern);
                        if let Some(guard) = arm.guard {
                            walk.before_more(|walk| {
                                walk.within(Frame::Choice(None), |walk| walk.visit_expr(&thir[guard]));
                            });
                        }
                        walk.visit_expr(&thir[arm.body]);
                    };
                    if arms.len() > 1 { self.within(Frame::Choice(Some((id, since))), inner) } else { inner(self) }
                }
            }
            ExprKind::Loop { .. } => {
                self.within(Frame::Target, |walk| walk.before_more(|walk| visit::walk_expr(walk, expr)));
            }
            ExprKind::Closure(_) => {}
            _ => self.before_more(|walk| visit::walk_expr(walk, expr)),
        }
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// Find when each use of a variable of this body is reached.
    pub fn note_uses(&mut self) {
        let thir = self.thir.clone();
        let mut walk = Walk {
            thir: &thir,
            ids: thir.exprs.iter_enumerated().map(|(id, e)| (std::ptr::from_ref(e), id)).collect(),
            frames: Vec::new(),
            declared: HashMap::new(),
            last_since: 0,
            uses: Uses::default(),
        };
        // The body is the last expression.
        if let Some(body) = thir.exprs.last_index() {
            walk.visit_expr(&thir[body]);
        }
        self.uses = walk.uses;
    }

    /// Whether what an expression moves needs care at its end, and it is not yet begun.
    pub fn begins_exit(&self, e: ExprId) -> bool {
        self.drops
            && !self.exits.contains(&e)
            && (self.uses.exits.contains(&e) || self.uses.split.contains_key(&e) && !self.split_from(e).is_empty())
    }

    /// The refills of the variables that some arms move.
    fn split_from(&self, e: ExprId) -> Vec<usize> {
        let mut found = Vec::new();
        for var in self.uses.split.get(&e).into_iter().flatten() {
            let Some(crate::exprs::Var::Text(name)) = self.vars.get(&var.0) else { continue };
            for (i, (_, line)) in self.refills.iter().enumerate() {
                let of = line.split_once("(mut ").or(line.split_once("(move ")).map_or("", |r| r.1);
                if crate::host::is_drop(line) && of.trim_end_matches(')').split('.').next() == Some(name) {
                    found.push(i);
                }
            }
        }
        found
    }

    /// Translate an expression that is left by a jump, so that what it moves is still
    /// there after it, or one whose arms move different values, so that each arm ends
    /// with the drops that would come next.
    pub fn in_exit<T>(&mut self, e: ExprId, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        if let Some(from) = self.split_from(e).into_iter().min() {
            return self.with_split(e, from, f);
        }
        self.exits.push(e);
        let before = self.refills.clone();
        let done = f(self);
        self.exits.pop();
        for (now, before) in self.refills.iter_mut().zip(before) {
            *now = before;
        }
        done
    }

    /// Translate an `if` or `match` whose branches each end with the refills since `from`.
    pub fn with_split<T>(&mut self, e: ExprId, from: usize, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.exits.push(e);
        let arms = match &self.thir[e].kind {
            ExprKind::If { then, else_opt, .. } => [Some(*then), *else_opt].into_iter().flatten().collect(),
            ExprKind::Match { arms, .. } => arms.iter().map(|&a| self.thir[a].body).collect(),
            _ => Vec::new(),
        };
        let absent = match &self.thir[e].kind {
            ExprKind::If { then, else_opt: None, .. } => Some(*then),
            _ => None,
        };
        self.splits.push(Split { from, arms, absent });
        let done = f(self);
        let split = self.splits.pop().unwrap();
        self.exits.pop();
        let done = done?;
        if !split.arms.is_empty() || split.absent.is_some() {
            return no(self.span(e), "branches that end with different values");
        }
        self.refills.iter_mut().skip(split.from).for_each(|r| r.1.clear());
        Ok(done)
    }

    /// The refills that the end of this arm of a `match` or an `if` writes out.
    pub fn arm_end(&mut self, e: ExprId) -> Option<usize> {
        let split = self.splits.iter_mut().rev().find(|s| s.arms.contains(&e))?;
        split.arms.retain(|a| *a != e);
        Some(split.from)
    }

    /// The `else` that an `if` with this `then` lacks: its end writes the refills out too.
    pub fn absent_end(&mut self, then: ExprId) -> R<Vec<String>> {
        let Some(split) = self.splits.iter_mut().rev().find(|s| s.absent == Some(then)) else {
            return Ok(Vec::new());
        };
        split.absent = None;
        let (from, held, before) = (split.from, self.held.len(), self.refills.clone());
        let lines = self.buffer(|cx| cx.close(from, held, None).map(|_| ()))?.0;
        self.refills = before;
        Ok(lines)
    }

    /// Whether a move by this use of a variable can be followed to every way out.
    fn is_reached(&self, e: Option<ExprId>) -> bool {
        let mut root = e;
        while let Some(at) = root
            && let ExprKind::Field { lhs, .. } = &self.thir[self.peel(at)].kind
        {
            root = Some(*lhs);
        }
        let reached = match root.map(|e| self.peel(e)) {
            None => Reached::Always,
            // A part of a value in a variable of its own.
            Some(e) if !matches!(self.thir[e].kind, ExprKind::VarRef { .. } | ExprKind::UpvarRef { .. }) => {
                Reached::Always
            }
            Some(e) => self.uses.reached.get(&e).cloned().unwrap_or(Reached::Sometimes),
        };
        match reached {
            Reached::Always => true,
            Reached::Within(arms, exit) => arms.iter().chain(&exit).all(|e| self.exits.contains(e)),
            Reached::Sometimes => false,
        }
    }

    /// Bind the parts of a variable that a pattern takes. The rest stays there.
    pub fn take_parts(&mut self, pat: &thir::Pat<'tcx>, init: ExprId) -> R<()> {
        let (t, span) = (self.et(init), pat.span.source_callsite());
        if self.takes_dropped(pat) && !self.is_reached(Some(init)) {
            return no(span, format!("moving a part of a `{t}`, which must be dropped, on some ways only"));
        }
        let place = self.place(init)?;
        if !self.is_path(&place) {
            return no(span, format!("a part of a `{t}`, which must be dropped, here"));
        }
        let before = std::mem::replace(&mut self.in_place, true);
        let done = self.bind(pat, &place, t);
        self.in_place = before;
        done
    }

    /// Leave out the drops of a value that is moved. `e` is the use of its variable, if it has one.
    pub fn moved_for_good(&mut self, place: &str, t: Ty<'tcx>, e: Option<ExprId>, span: Span) -> R<()> {
        if !self.is_reached(e) {
            return no(span, format!("moving a `{t}`, which must be dropped, on some ways only"));
        }
        for line in self.drops(place, t, span)? {
            let Some(refill) = self.refills.iter_mut().rev().find(|r| r.1 == line) else {
                return no(span, format!("moving a `{t}`, which must be dropped, out of here"));
            };
            refill.1.clear();
        }
        Ok(())
    }

    /// Whether `place` is a variable, or a part of one, that is dropped at the end of its block.
    pub fn is_dropped_later(&mut self, place: &str, t: Ty<'tcx>, span: Span) -> R<bool> {
        let lines = self.drops(place, t, span)?;
        Ok(lines.iter().all(|line| self.refills.iter().any(|r| r.1 == *line)))
    }

    /// The borrowed values in the initializer of a `let` that live as long as its block.
    pub fn extended(&self, e: ExprId, out: &mut HashSet<ExprId>) {
        let e = self.peel(e);
        match &self.thir[e].kind {
            ExprKind::Borrow { arg, .. } => {
                out.insert(e);
                self.extended(*arg, out);
            }
            ExprKind::Scope { value: e, .. }
            | ExprKind::PointerCoercion { source: e, .. }
            | ExprKind::Reborrow { source: e, .. }
            | ExprKind::Cast { source: e }
            | ExprKind::Deref { arg: e }
            | ExprKind::Field { lhs: e, .. }
            | ExprKind::Index { lhs: e, .. } => self.extended(*e, out),
            ExprKind::Array { fields } | ExprKind::Tuple { fields } => {
                fields.iter().for_each(|&f| self.extended(f, out))
            }
            ExprKind::Adt(adt) => adt.fields.iter().for_each(|f| self.extended(f.expr, out)),
            ExprKind::Block { block } => self.thir[*block].expr.iter().for_each(|&e| self.extended(e, out)),
            ExprKind::If { then, else_opt, .. } => {
                [Some(*then), *else_opt].into_iter().flatten().for_each(|e| self.extended(e, out));
            }
            ExprKind::Match { arms, .. } => arms.iter().for_each(|&a| self.extended(self.thir[a].body, out)),
            _ => {}
        }
    }

    /// A value that is lent before it has a place, in a variable that is dropped with the statement.
    pub fn lent_value(&mut self, e: ExprId) -> R<Option<String>> {
        let (t, span) = (self.et(e), self.span(e));
        if !self.drops || self.tr.dropped(t) == Dropped::Never || self.is_place(self.peel(e)) {
            return Ok(None);
        }
        let value = self.val(e)?;
        self.temporary(&value, t, span).map(Some)
    }

    /// A variable for a value whose parts are taken. The rest is dropped with the `let`.
    pub fn temporary(&mut self, text: &str, t: Ty<'tcx>, span: Span) -> R<String> {
        let shown = self.tr.ty(t, span)?;
        let name = self.temp("whole", &shown, text);
        self.drop_later(&name, t, span)?;
        self.temporaries.insert(name.clone());
        Ok(name)
    }

    /// `mem::replace` of a value that must be dropped and has a reference in it, which Blood's does not take.
    pub fn swapped(&mut self, place: &str, new: &str, t: Ty<'tcx>, span: Span) -> R<Option<String>> {
        if self.tr.dropped(t) == Dropped::Never || !self.tr.refers(t) || !self.is_path(place) || place.contains('[') {
            return Ok(None);
        }
        let shown = self.tr.ty(t, span)?;
        let new = self.temp("new", &shown, new);
        let old = self.temp("old", &shown, &format!("move {place}"));
        self.push(format!("{place} = move {new}"));
        Ok(Some(format!("move {old}")))
    }

    /// `place = value`, which drops what was there.
    pub fn replace_dropped(&mut self, lhs: ExprId, place: &str, more: Vec<String>, value: &str, span: Span) -> R<()> {
        let t = self.et(lhs);
        let shown = self.tr.ty(t, span)?;
        let next = self.temp("next", &shown, value);
        self.out.extend(more);
        if !self.is_path(place) {
            return no(span, "assigning to a value that must be dropped");
        }
        let emptied = matches!(self.tr.dropped(t), Dropped::Fields(p) if p.iter().all(|p| p.1.is_emptied()));
        // It may have been moved, unless it is behind a `&mut`.
        let lent = self.root_type(lhs).is_some_and(|t| t.is_ref());
        if !emptied && !lent && !self.is_dropped_later(place, t, span)? {
            return no(span, "assigning to a value that must be dropped");
        }
        for line in self.drops(place, t, span)? {
            self.push(line);
        }
        self.push(format!("{place} = move {next}"));
        Ok(())
    }

    /// Whether a pattern takes every part that must be dropped of what it matches.
    pub fn takes_all(&self, pat: &thir::Pat<'tcx>) -> bool {
        let t = self.mono(pat.ty);
        if self.tr.dropped(t) == Dropped::Never {
            return true;
        }
        let fields = |subs: &[thir::FieldPat<'tcx>], fields: Vec<Ty<'tcx>>| {
            fields.into_iter().enumerate().all(|(i, t)| match subs.iter().find(|s| s.field.as_usize() == i) {
                Some(sub) => self.takes_all(&sub.pattern),
                None => self.tr.dropped(t) == Dropped::Never,
            })
        };
        let of = |variant: &ty::VariantDef, args| -> Vec<Ty<'tcx>> {
            let tr = &self.tr;
            variant.fields.iter().map(|f| tr.tcx.normalize_erasing_regions(tr.env(), f.ty(tr.tcx, args))).collect()
        };
        match &pat.kind {
            thir::PatKind::Binding { mode, subpattern: None, .. } => mode.0 == rustc_ast::ByRef::No,
            thir::PatKind::Leaf { subpatterns } => match t.kind() {
                ty::Tuple(ts) => fields(subpatterns, ts.to_vec()),
                ty::Adt(def, args) => fields(subpatterns, of(def.non_enum_variant(), *args)),
                _ => false,
            },
            thir::PatKind::Variant { adt_def, args, variant_index, subpatterns } => {
                fields(subpatterns, of(adt_def.variant(*variant_index), self.mono(*args)))
            }
            thir::PatKind::Or { pats } => pats.iter().all(|p| self.takes_all(p)),
            _ => false,
        }
    }

    /// Whether what a pattern does not match has nothing to drop.
    pub fn leaves_none(&self, pat: &thir::Pat<'tcx>) -> bool {
        let t = self.mono(pat.ty);
        if self.tr.dropped(t) == Dropped::Never || crate::pats::irrefutable(pat) {
            return true;
        }
        let thir::PatKind::Variant { adt_def, args, variant_index, subpatterns } = &pat.kind else { return false };
        let args = self.mono(*args);
        let tr = &self.tr;
        subpatterns.iter().all(|s| self.leaves_none(&s.pattern) && crate::pats::irrefutable(&s.pattern))
            && adt_def.variants().iter_enumerated().all(|(i, variant)| {
                i == *variant_index
                    || variant.fields.iter().all(|f| {
                        let of = tr.tcx.normalize_erasing_regions(tr.env(), f.ty(tr.tcx, args));
                        tr.dropped(of) == Dropped::Never
                    })
            })
    }

    /// A parameter that is taken apart: what its pattern leaves goes after what it takes.
    pub fn given_parts(&mut self, pat: &thir::Pat<'tcx>, place: &str, t: Ty<'tcx>) -> R<()> {
        let (mut taken, mut left) = (Vec::new(), Vec::new());
        self.parted(pat, place, t, &mut taken, &mut left)?;
        self.given.extend(left.into_iter().rev().chain(taken));
        Ok(())
    }

    fn parted(
        &mut self,
        pat: &thir::Pat<'tcx>,
        place: &str,
        t: Ty<'tcx>,
        taken: &mut Vec<(String, Ty<'tcx>)>,
        left: &mut Vec<(String, Ty<'tcx>)>,
    ) -> R<()> {
        let span = pat.span.source_callsite();
        match &pat.kind {
            thir::PatKind::Wild => left.push((place.to_owned(), t)),
            thir::PatKind::Binding { name, var, mode, subpattern: None, .. } if mode.0 == rustc_ast::ByRef::No => {
                let shown = self.tr.ty(t, span)?;
                let value = self.passed(place, t);
                let name = self.temp(name.as_str(), &shown, &value);
                taken.push((name.clone(), t));
                self.vars.insert(var.0, crate::exprs::Var::Text(name));
            }
            thir::PatKind::Leaf { subpatterns } => {
                let count = match t.kind() {
                    ty::Tuple(ts) => ts.len(),
                    ty::Adt(def, _) => def.non_enum_variant().fields.len(),
                    _ => return no(span, "this pattern for a parameter that must be dropped"),
                };
                for i in 0..count {
                    let (field, of) = self.field(t, i, span)?;
                    let place = format!("{place}.{field}");
                    match subpatterns.iter().find(|s| s.field.as_usize() == i) {
                        Some(sub) => self.parted(&sub.pattern, &place, of, taken, left)?,
                        None => left.push((place, of)),
                    }
                }
            }
            _ => return no(span, "this pattern for a parameter that must be dropped"),
        }
        Ok(())
    }

    /// Whether a pattern takes a value that must be dropped.
    pub fn takes_dropped(&self, pat: &thir::Pat<'tcx>) -> bool {
        let mut found = false;
        pat.walk(|p| {
            if let thir::PatKind::Binding { mode, ty, .. } = &p.kind {
                found |= mode.0 == rustc_ast::ByRef::No && self.tr.dropped(self.mono(*ty)) != Dropped::Never;
            }
            true
        });
        found
    }

    /// Drop, at the end of the block, what a `let` with an `else` takes.
    pub fn drop_found(&mut self, binds: &[(rustc_hir::HirId, String, Ty<'tcx>, bool)], span: Span) -> R<()> {
        let before = std::mem::take(&mut self.given);
        self.given_found(binds);
        for (name, t) in std::mem::replace(&mut self.given, before) {
            self.drop_later(&name, t, span)?;
        }
        Ok(())
    }

    /// Drop, at the end of an arm's body, the parts that its pattern takes.
    pub fn given_found(&mut self, binds: &[(rustc_hir::HirId, String, Ty<'tcx>, bool)]) {
        for (var, name, t, _) in binds {
            if !t.is_ref() && self.tr.dropped(*t) != Dropped::Never {
                let name = match self.vars.get(var) {
                    Some(crate::exprs::Var::Text(name)) => name.clone(),
                    _ => name.clone(),
                };
                self.given.push((name, *t));
            }
        }
    }
}
