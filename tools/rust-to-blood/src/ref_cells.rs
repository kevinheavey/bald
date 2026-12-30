//! `RefCell`s that change through a shared reference.
//!
//! One that only its owner changes is its value. Another is a `rs.RefCell`,
//! the number of a `std.hot` box, which the clones of an `Rc` share. `borrow` and
//! `borrow_mut` take the value out of the box, and it goes back where Rust ends the borrow. Taking
//! it twice ends the program, as a second `borrow_mut` does in Rust. Two `borrow`s at once are
//! allowed there, so code that could do that is refused, as for `OnceCell`: see `once.rs`.
use crate::exprs::{Cx, Var};
use crate::host::Dropped;
use crate::tr::{R, Tr, no};
use rustc_hir::def::DefKind;
use rustc_middle::thir::visit::{self, Visitor};
use rustc_middle::thir::{BlockId, Expr, ExprId, ExprKind, PatKind, StmtId, StmtKind, Thir};
use rustc_middle::ty::{self, Ty, TypeVisitableExt};
use rustc_span::Span;
use std::collections::HashSet;

/// How the statements that end a borrow start.
const BACK: &str = "rs.Held.put(mut ";
const PUT: &str = "rs.RefCell.put<";

pub fn is_back(line: &str) -> bool {
    line.starts_with(BACK) || line.starts_with(PUT)
}

/// The variable that such a statement puts back, for a `borrow`.
pub fn lent_name(line: &str) -> Option<&str> {
    line.strip_prefix(BACK).map(|rest| rest.trim_end_matches(')'))
}

pub fn back(name: &str) -> String {
    format!("{BACK}{name})")
}

/// Looks for code that could look into a cell.
struct Looks<'a, 'b, 'tcx> {
    tr: &'a Tr<'tcx>,
    thir: &'b Thir<'tcx>,
    found: bool,
}

impl<'b, 'tcx> Visitor<'b, 'tcx> for Looks<'_, 'b, 'tcx> {
    fn thir(&self) -> &'b Thir<'tcx> {
        self.thir
    }

    fn visit_expr(&mut self, e: &'b Expr<'tcx>) {
        if let ExprKind::Call { ty, .. } = &e.kind {
            self.found |= match ty.kind() {
                ty::FnDef(def, _) => {
                    let constructor = matches!(self.tr.tcx.def_kind(*def), DefKind::Ctor(..));
                    def.is_local() && !constructor || self.tr.path(*def).starts_with("std::cell::RefCell")
                }
                _ => true,
            };
        }
        self.found |= matches!(e.kind, ExprKind::Closure(_));
        visit::walk_expr(self, e);
    }
}

impl<'tcx> Tr<'tcx> {
    /// Whether this is a `Cell` of what can't be copied, which Blood's own doesn't take.
    pub fn owning_cell(&self, t: Ty<'tcx>) -> bool {
        matches!(t.peel_refs().kind(), ty::Adt(def, args) if self.path(def.did()) == "std::cell::Cell"
            && !self.is_copy(args.type_at(0))
            && !self.refers(args.type_at(0)))
    }

    fn cell_inner(&self, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
        let ty::Adt(def, args) = t.kind() else { return None };
        (self.path(def.did()) == "std::cell::RefCell").then(|| args.type_at(0))
    }

    /// `T` of a `RefCell<T>` that is a cell in Blood too.
    pub fn ref_cell(&self, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
        let inner = self.cell_inner(t)?;
        let cells = self.ref_cells.get_or_init(|| self.changed_cells());
        cells.contains(&self.tcx.erase_and_anonymize_regions(inner)).then_some(inner)
    }

    /// `T` of an `Rc<RefCell<T>>`, whose clones are the same cell.
    pub fn shared_cell(&self, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
        let ty::Adt(_, args) = t.kind() else { return None };
        self.adt_is(t, "Rc").then(|| self.ref_cell(args.type_at(0))).flatten()
    }

    /// What the cells hold that an `Rc` shares, or that something behind a reference changes.
    fn changed_cells(&self) -> HashSet<Ty<'tcx>> {
        let mut found = HashSet::new();
        let mut note = |t: Ty<'tcx>| {
            if !t.has_param() {
                found.insert(self.tcx.erase_and_anonymize_regions(t));
            }
        };
        for id in self.tcx.hir_body_owners() {
            if self.tcx.is_const_fn(id.to_def_id()) && !self.tcx.def_kind(id).is_fn_like() {
                continue;
            }
            let Ok((thir, _)) = self.tcx.thir_body(id) else { continue };
            let thir = thir.borrow();
            for e in &thir.exprs {
                let shared = e.ty.walk().filter_map(|a| a.as_type()).filter(|t| self.adt_is(*t, "Rc"));
                let cells: Vec<_> = shared
                    .filter_map(|t| t.walk().skip(1).find_map(|a| a.as_type()))
                    .filter_map(|t| self.cell_inner(t))
                    .collect();
                cells.into_iter().for_each(&mut note);
                let ExprKind::Call { ty, args, .. } = &e.kind else { continue };
                let ty::FnDef(def, _) = ty.kind() else { continue };
                let method = self.path(*def);
                let changes = ["borrow_mut", "try_borrow_mut", "replace", "replace_with", "take", "swap"];
                if method.strip_prefix("std::cell::RefCell::<T>::").is_some_and(|m| changes.contains(&m))
                    && behind(&thir, args[0])
                    && let Some(inner) = self.cell_inner(thir[args[0]].ty.peel_refs())
                {
                    note(inner);
                }
            }
        }
        found
    }

    pub fn ref_cell_type(&mut self, t: Ty<'tcx>, inner: Ty<'tcx>, span: Span) -> R<String> {
        if self.refers(inner) || self.holds_view(inner) {
            return no(span, format!("a cell that is changed through a reference, and holds references: `{t}`"));
        }
        if self.dropped(inner) != Dropped::Never {
            return no(span, format!("a cell that is changed through a reference, and must be dropped: `{t}`"));
        }
        Ok(format!("rs.RefCell<{}>", self.ty(inner, span)?))
    }

    /// Whether a statement, or the block of an `else`, could look into a cell.
    fn looks(&self, thir: &Thir<'tcx>, block: Option<BlockId>, e: Option<ExprId>) -> bool {
        let mut looks = Looks { tr: self, thir, found: false };
        if let Some(block) = block {
            looks.visit_block(&thir[block]);
        }
        if let Some(e) = e {
            looks.visit_expr(&thir[e]);
        }
        looks.found
    }
}

/// Whether the way to a place goes through a shared reference.
fn behind(thir: &Thir<'_>, e: ExprId) -> bool {
    match &thir[e].kind {
        ExprKind::Scope { value, .. } => behind(thir, *value),
        ExprKind::Borrow { arg, .. } => match &thir[*arg].kind {
            ExprKind::Deref { arg } if matches!(thir[*arg].kind, ExprKind::Borrow { .. }) => behind(thir, *arg),
            _ => behind(thir, *arg),
        },
        ExprKind::Field { lhs, .. } | ExprKind::Index { lhs, .. } => behind(thir, *lhs),
        ExprKind::Deref { arg } => {
            let t = thir[*arg].ty;
            t.ref_mutability() == Some(ty::Mutability::Not) || !t.is_ref() && !t.is_box() || behind(thir, *arg)
        }
        ExprKind::VarRef { .. } | ExprKind::UpvarRef { .. } => thir[e].ty.is_ref(),
        // What a function gives a reference to.
        ExprKind::Call { .. } => thir[e].ty.is_ref(),
        _ => false,
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// Take the value out of a cell until the end of the statement; the name for it.
    pub fn borrow_cell(&mut self, cell: ExprId, inner: Ty<'tcx>, change: bool) -> R<String> {
        let span = self.span(cell);
        let place = self.place(cell)?;
        if place.ends_with(')') || place.contains('{') {
            return no(span, "a borrow of a `RefCell` that is no place");
        }
        let place = self.settled_place(&place)?;
        if !change {
            return self.held_view(&format!("rs.RefCell.once({place})"), inner, true, span);
        }
        if self.reading {
            return no(span, "a `borrow_mut` in a lookup that is done twice");
        }
        let shown = self.tr.ty(inner, span)?;
        let name = self.temp("lent", &shown, &format!("rs.RefCell.out<{shown}>({place})"));
        let line = format!("{PUT}{shown}>({place}, move {name})");
        self.found_in.insert(line.clone(), Vec::new());
        self.refills.push((self.loops.len(), line));
        Ok(name)
    }

    /// Put back what a `let` or a condition borrowed out of cells, since there were `open` refills.
    pub fn end_cells(&mut self, open: usize) {
        let mut kept = Vec::new();
        let last = self.out.last().and_then(|l| l.lines().last()).unwrap_or("");
        let left = ["return", "break", "continue"].iter().any(|k| last.starts_with(k));
        let open = open.min(self.refills.len());
        for refill in self.refills.split_off(open).into_iter().rev() {
            match is_back(&refill.1) {
                true if left => {}
                true => self.push(refill.1),
                false => kept.push(refill),
            }
        }
        self.refills.extend(kept.into_iter().rev());
    }

    pub fn borrows_cells(&self, open: usize) -> bool {
        self.refills.iter().skip(open).any(|r| is_back(&r.1))
    }

    /// `let guard = cell.borrow_mut()`, whose borrow lasts to the end of its block.
    pub fn cell_guard(&mut self, stmt: StmtId) -> R<bool> {
        let thir = self.thir.clone();
        let StmtKind::Let { pattern, initializer: Some(init), else_block: None, .. } = &thir[stmt].kind else {
            return Ok(false);
        };
        let PatKind::Binding { var, subpattern: None, .. } = &pattern.kind else { return Ok(false) };
        let Some((name, args)) = self.lookup_call(*init) else { return Ok(false) };
        if !matches!(name.as_str(), "RefCell::borrow" | "RefCell::borrow_mut") {
            return Ok(false);
        }
        let Some(inner) = self.tr.ref_cell(self.et(args[0]).peel_refs()) else { return Ok(false) };
        let borrowed: Vec<_> = (thir.exprs.iter())
            .filter_map(|e| if let ExprKind::Borrow { arg, .. } = e.kind { Some(self.peel(arg)) } else { None })
            .collect();
        let is_guard = |e: ExprId| match thir[e].kind {
            ExprKind::VarRef { id } | ExprKind::UpvarRef { var_hir_id: id, .. } => id == *var,
            _ => false,
        };
        if let Some(e) = thir.exprs.indices().find(|&e| is_guard(e) && !borrowed.contains(&e)) {
            return no(self.span(e), "moving the guard of a `RefCell`");
        }
        let name = self.borrow_cell(args[0], inner, name == "RefCell::borrow_mut")?;
        self.vars.insert(var.0, Var::Text(name));
        Ok(true)
    }

    /// What a condition or a `let` borrows is free again in its `else`.
    pub fn check_else(&self, open: usize, block: Option<BlockId>, other: Option<ExprId>, span: Span) -> R<()> {
        if self.borrows_cells(open) && self.tr.looks(&self.thir, block, other) {
            return no(span, "an `else` that may look into a `RefCell` that its condition borrows");
        }
        Ok(())
    }

    /// The library's functions for such a cell, and for an `Rc` of one.
    pub fn ref_cell_call(&mut self, name: &str, args: &[ExprId], output: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let (owner, method) = name.split_once("::").unwrap_or(("", name));
        let of = args.first().map_or(output, |&a| self.et(a).peel_refs());
        if self.tr.shared_cell(of).is_some() || self.tr.shared_cell(output).is_some() {
            return Ok(Some(match (owner, method) {
                ("Rc", "new") => self.val(args[0])?,
                ("Clone", "clone") if self.tr.shared_cell(of).is_some() => {
                    format!("{}.clone()", crate::exprs::atom(&self.place(args[0])?))
                }
                ("Deref" | "AsRef" | "Borrow", _) if self.tr.shared_cell(of).is_some() => self.place(args[0])?,
                ("Rc", _) => return no(span, format!("`{name}` of a cell")),
                _ => return Ok(None),
            }));
        }
        if owner == "Deref"
            && self.cell_of(args[0]).is_none()
            && ["Ref", "RefMut"].iter().any(|n| self.tr.adt_is(of, n))
        {
            let guard = self.borrowed_arg(args[0]);
            return self.place(guard).map(Some);
        }
        let cell = if matches!(method, "new" | "default" | "from") { output } else { of };
        let Some(inner) = self.tr.ref_cell(cell) else { return Ok(None) };
        let shown = self.tr.ty(inner, span)?;
        Ok(Some(match (owner, method) {
            ("RefCell", "new") => format!("rs.RefCell.new<{shown}>({})", self.val(args[0])?),
            ("RefCell", "into_inner") => {
                format!("rs.RefCell.out<{shown}>({})", self.val(args[0])?.trim_start_matches("move "))
            }
            ("RefCell", "replace" | "take") => {
                let place = self.place(args[0])?;
                if place.ends_with(')') || place.contains('{') {
                    return no(span, "a `RefCell` that is no place");
                }
                let place = self.settled_place(&place)?;
                let new = match args.get(1) {
                    Some(&new) => self.val(new)?,
                    None => self.default_of(inner, span)?,
                };
                format!("rs.RefCell.replace<{shown}>({place}, {})", crate::tr::unsuffixed(&new))
            }
            // Read or changed where the reference is used.
            ("RefCell", "borrow" | "borrow_mut") => return no(span, "a borrow of a `RefCell` that is kept"),
            ("RefCell", _) | ("Clone", _) => {
                return no(span, format!("`{name}` of a cell that is changed through a reference"));
            }
            _ => return Ok(None),
        }))
    }
}
