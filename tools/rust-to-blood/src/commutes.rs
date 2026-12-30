//! Loops and folds over a hash table that end the same in whatever order the items come.
//!
//! All that such a loop may change outside itself are numbers that it adds to, or
//! combines with, in one way, sets that it only adds to or only removes from, and
//! tables that get the key at hand. It must read none of these, and may not end early.
use crate::exprs::{Cx, Target, thir_of};
use crate::order::{Acts, Walk};
use rustc_hir::HirId;
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_middle::middle::region;
use rustc_middle::mir::{AssignOp, BinOp};
use rustc_middle::thir::visit::{self, Visitor};
use rustc_middle::thir::{self, Expr, ExprId, ExprKind, Pat, PatKind, Thir};
use rustc_middle::ty::{self, Ty};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// The variables that a body makes and uses, and the ways out of it.
struct Scan<'w, 'tcx> {
    thir: &'w Thir<'tcx>,
    made: HashSet<HirId>,
    used: Vec<HirId>,
    /// What is done for itself, its value dropped.
    done: Vec<ExprId>,
    inside: HashSet<region::Scope>,
    exits: Vec<(region::Scope, bool)>,
    returns: bool,
}

impl<'w, 'tcx> Visitor<'w, 'tcx> for Scan<'w, 'tcx> {
    fn thir(&self) -> &'w Thir<'tcx> {
        self.thir
    }

    fn visit_expr(&mut self, e: &'w Expr<'tcx>) {
        match &e.kind {
            ExprKind::VarRef { id } => self.used.push(id.0),
            ExprKind::UpvarRef { var_hir_id, .. } => self.used.push(var_hir_id.0),
            ExprKind::Scope { region_scope, .. } => {
                self.inside.insert(*region_scope);
            }
            ExprKind::Break { label, .. } => self.exits.push((*label, true)),
            ExprKind::Continue { label } => self.exits.push((*label, false)),
            ExprKind::Return { .. } | ExprKind::Become { .. } => self.returns = true,
            ExprKind::Closure(made) => made.upvars.iter().for_each(|&e| self.visit_expr(&self.thir[e])),
            _ => {}
        }
        visit::walk_expr(self, e);
    }

    fn visit_stmt(&mut self, stmt: &'w thir::Stmt<'tcx>) {
        if let thir::StmtKind::Expr { expr, .. } = &stmt.kind {
            self.done.push(*expr);
        }
        visit::walk_stmt(self, stmt);
    }

    fn visit_block(&mut self, block: &'w thir::Block) {
        self.inside.insert(block.region_scope);
        visit::walk_block(self, block);
    }

    fn visit_pat(&mut self, pat: &'w Pat<'tcx>) {
        if let PatKind::Binding { var, .. } = &pat.kind {
            self.made.insert(var.0);
        }
        visit::walk_pat(self, pat);
    }
}

fn peel(thir: &Thir<'_>, mut e: ExprId) -> ExprId {
    loop {
        e = match &thir[e].kind {
            ExprKind::Scope { value, .. } => *value,
            ExprKind::ValueExpr { source } | ExprKind::NeverToAny { source } => *source,
            ExprKind::Block { block } => match &thir[*block] {
                thir::Block { stmts, expr: Some(tail), .. } if stmts.is_empty() => *tail,
                _ => return e,
            },
            _ => return e,
        }
    }
}

/// The variable that an expression is, or reads through references.
fn variable(thir: &Thir<'_>, e: ExprId) -> Option<HirId> {
    match &thir[peel(thir, e)].kind {
        ExprKind::VarRef { id } => Some(id.0),
        ExprKind::Deref { arg } | ExprKind::Borrow { arg, .. } => variable(thir, *arg),
        _ => None,
    }
}

/// The steps from a place that changes to its variable, and the other operands on the way.
fn way(thir: &Thir<'_>, e: ExprId, steps: &mut HashSet<ExprId>, others: &mut Vec<ExprId>) -> Option<HirId> {
    steps.insert(e);
    match &thir[e].kind {
        ExprKind::VarRef { id } => Some(id.0),
        ExprKind::UpvarRef { var_hir_id, .. } => Some(var_hir_id.0),
        ExprKind::Scope { value: of, .. }
        | ExprKind::Field { lhs: of, .. }
        | ExprKind::Deref { arg: of }
        | ExprKind::Borrow { arg: of, .. } => way(thir, *of, steps, others),
        ExprKind::Index { lhs, index } => {
            others.push(*index);
            way(thir, *lhs, steps, others)
        }
        ExprKind::Call { fun, args, .. } => {
            let ty::FnDef(def, _) = thir[*fun].ty.kind() else { return None };
            let name = ty::tls::with(|tcx| tcx.item_name(*def));
            if def.is_local() || !matches!(name.as_str(), "index_mut" | "deref_mut") {
                return None;
            }
            others.extend(&args[1..]);
            way(thir, args[0], steps, others)
        }
        _ => None,
    }
}

#[derive(Clone, Copy, PartialEq)]
enum How {
    Sum,
    Product,
    Or,
    And,
    Xor,
    Insert,
    Remove,
    /// Into a table, under the key at hand.
    Own,
}

fn how(op: BinOp) -> Option<How> {
    Some(match op {
        // These wrap in a release build.
        BinOp::Add | BinOp::Sub => How::Sum,
        BinOp::Mul => How::Product,
        BinOp::BitOr => How::Or,
        BinOp::BitAnd => How::And,
        BinOp::BitXor => How::Xor,
        _ => return None,
    })
}

/// The same for the traits of the operators.
fn traits(name: &str) -> Option<How> {
    Some(match name {
        "Add::add" | "Sub::sub" | "AddAssign::add_assign" | "SubAssign::sub_assign" => How::Sum,
        "Mul::mul" | "MulAssign::mul_assign" => How::Product,
        "BitOr::bitor" | "BitOrAssign::bitor_assign" => How::Or,
        "BitAnd::bitand" | "BitAndAssign::bitand_assign" => How::And,
        "BitXor::bitxor" | "BitXorAssign::bitxor_assign" => How::Xor,
        _ => return None,
    })
}

impl<'tcx> Cx<'_, 'tcx> {
    /// Whether an expression only gives a value.
    pub fn only_gives(&mut self, e: ExprId) -> bool {
        let (thir, args) = (self.thir.clone(), self.args);
        let mut acts = Acts::new(self.tr, Vec::new(), Vec::new());
        let mut walk = Walk::new(&thir, &mut acts, args);
        walk.visit_expr(&thir[e]);
        !walk.found
    }

    /// Whether the loop `for pat in table { body }` hides the order of its items.
    /// `keys` says that the items are the keys of a table, or pairs of a key and its value.
    pub fn loop_hides(&mut self, pat: &Pat<'tcx>, body: ExprId, scopes: &[Target], keys: Option<bool>) -> bool {
        let thir = self.thir.clone();
        let mut scan = Scan {
            thir: &thir,
            made: HashSet::new(),
            used: Vec::new(),
            done: Vec::new(),
            inside: HashSet::new(),
            exits: Vec::new(),
            returns: false,
        };
        scan.visit_pat(pat);
        scan.visit_expr(&thir[body]);
        let Scan { made, used, done, inside, exits, returns, .. } = scan;
        let leaves = |&(scope, breaks): &(region::Scope, bool)| {
            !inside.contains(&scope)
                && (breaks || !scopes.iter().any(|s| matches!(s, Target::Scope(own) if *own == scope)))
        };
        if returns || exits.iter().any(leaves) {
            return false;
        }
        let key = keys.and_then(|pairs| own_key(pat, pairs));
        // How each variable from outside changes, and how often.
        let mut changes: HashMap<HirId, (How, usize)> = HashMap::new();
        let (mut steps, mut others, mut calls) = (HashSet::new(), Vec::new(), HashSet::new());
        for e in thir.exprs.indices() {
            let (place, kind) = match &thir[e].kind {
                ExprKind::AssignOp { op, lhs, .. } => {
                    let op: BinOp = match *op {
                        AssignOp::AddAssign => BinOp::Add,
                        AssignOp::SubAssign => BinOp::Sub,
                        AssignOp::MulAssign => BinOp::Mul,
                        AssignOp::BitOrAssign => BinOp::BitOr,
                        AssignOp::BitAndAssign => BinOp::BitAnd,
                        AssignOp::BitXorAssign => BinOp::BitXor,
                        _ => continue,
                    };
                    let whole = matches!(self.et(*lhs).kind(), ty::Int(_) | ty::Uint(_) | ty::Bool);
                    let Some(kind) = how(op).filter(|_| whole) else { continue };
                    (*lhs, kind)
                }
                ExprKind::Call { fun, args, .. } => {
                    let ty::FnDef(def, _) = *self.et(*fun).kind() else { continue };
                    let name = self.std_name(def);
                    // `n += x`, where `x` is a reference
                    if let Some(kind) = traits(&name).filter(|_| name.ends_with("_assign")) {
                        let whole = matches!(self.et(args[0]).peel_refs().kind(), ty::Int(_) | ty::Uint(_));
                        (args[0], if whole { kind } else { continue })
                    } else {
                        let kind = match name.as_str() {
                            "HashSet::insert" | "BTreeSet::insert" if self.tr.exact(self.et(args[1])) => How::Insert,
                            "HashSet::remove" | "BTreeSet::remove" | "HashMap::remove" | "BTreeMap::remove" => {
                                How::Remove
                            }
                            "HashMap::insert" | "BTreeMap::insert"
                                if key.is_some()
                                    && variable(&thir, args[1]) == key
                                    && self.tr.exact(self.et(args[1])) =>
                            {
                                How::Own
                            }
                            "Vec::push" => How::Own,
                            "Extend::extend"
                                if self.tr.adt_is(self.et(args[0]).peel_refs(), "Vec")
                                    && self.tr.adt_is(self.et(args[1]), "Vec") =>
                            {
                                How::Own
                            }
                            _ => continue,
                        };
                        // A list ends in the order of the items unless it is the key's own.
                        let lists = matches!(name.as_str(), "Vec::push" | "Extend::extend");
                        if lists && self.entry_way(args[0], key, &mut HashSet::new()).is_none() {
                            continue;
                        }
                        if !done.iter().any(|&d| peel(&thir, d) == e) {
                            continue;
                        }
                        (args[0], kind)
                    }
                }
                _ => continue,
            };
            let (mut on_way, mut beside) = (HashSet::new(), Vec::new());
            let (mut kind, mut found) = (kind, way(&thir, place, &mut on_way, &mut beside));
            if found.is_none() {
                on_way.clear();
                found = self.entry_way(place, key, &mut on_way);
                kind = How::Own;
            }
            let Some(var) = found else { continue };
            // A body elsewhere in the function has no part in this.
            if made.contains(&var) || !used.contains(&var) {
                continue;
            }
            let entry = changes.entry(var).or_insert((kind, 0));
            if entry.0 != kind {
                return false;
            }
            entry.1 += 1;
            steps.extend(on_way);
            others.extend(beside);
            calls.insert(e);
        }
        // What changes is used for nothing else.
        let times = |var: &HirId| used.iter().filter(|v| *v == var).count();
        if changes.iter().any(|(var, (_, count))| times(var) > *count) {
            return false;
        }
        let outside: Vec<HirId> = used.iter().copied().filter(|v| !made.contains(v)).collect();
        let args = self.args;
        let bodies = body_owner(&outside, &made).map(|def| vec![def]).unwrap_or_default();
        let mut acts = Acts::new(self.tr, outside, bodies);
        let mut walk = Walk::new(&thir, &mut acts, args);
        walk.allow(calls.iter().chain(&steps).map(|&e| &thir[e]));
        walk.visit_pat(pat);
        walk.visit_expr(&thir[body]);
        !walk.found
    }

    /// The table that a place is in, if it is in the entry of the key at hand: `t.entry(key).or_default().x`.
    fn entry_way(&mut self, e: ExprId, key: Option<HirId>, steps: &mut HashSet<ExprId>) -> Option<HirId> {
        let thir = self.thir.clone();
        steps.insert(e);
        match &thir[e].kind {
            ExprKind::Scope { value: of, .. }
            | ExprKind::Field { lhs: of, .. }
            | ExprKind::Deref { arg: of }
            | ExprKind::Borrow { arg: of, .. } => self.entry_way(*of, key, steps),
            ExprKind::Call { fun, args, .. } => {
                let ty::FnDef(def, _) = *self.et(*fun).kind() else { return None };
                match self.std_name(def).as_str() {
                    "Entry::or_default" | "Entry::or_insert" => {}
                    "Entry::or_insert_with" if !self.acts(self.et(args[1])) => {}
                    _ => return None,
                }
                let entry = peel(&thir, args[0]);
                let ExprKind::Call { fun, args, .. } = &thir[entry].kind else { return None };
                let ty::FnDef(def, _) = *self.et(*fun).kind() else { return None };
                let of = matches!(self.std_name(def).as_str(), "HashMap::entry" | "BTreeMap::entry");
                if !of || key.is_none() || variable(&thir, args[1]) != key || !self.tr.exact(self.et(args[1])) {
                    return None;
                }
                steps.insert(entry);
                way(&thir, args[0], steps, &mut Vec::new())
            }
            _ => None,
        }
    }

    /// The body of a function, without translating it.
    fn body_of(&mut self, def: LocalDefId) -> Option<(Rc<Thir<'tcx>>, ExprId)> {
        let known = self.tr.translated.contains(&def);
        let found = thir_of(self.tr, def);
        if !known {
            self.tr.translated.remove(&def);
        }
        found.ok()
    }

    /// Whether `fold(_, clo)` gives the same in whatever order the items come.
    pub fn fold_hides(&mut self, clo: ExprId) -> bool {
        let t = self.et(clo);
        let ty::Closure(def, _) = *t.kind() else { return false };
        if self.acts(t) {
            return false;
        }
        let Some((thir, body)) = def.as_local().and_then(|def| self.body_of(def)) else { return false };
        // The first parameter is the closure itself.
        let Some(pat) = thir.params.iter().nth(1).and_then(|p| p.pat.as_ref()) else { return false };
        self.combines(&thir, pat, body)
    }

    /// Whether `e` combines what `pat` has with something that doesn't depend on it.
    fn combines(&mut self, thir: &Thir<'tcx>, pat: &Pat<'tcx>, e: ExprId) -> bool {
        let e = peel(thir, e);
        let whole = |t: Ty<'tcx>| matches!(t.kind(), ty::Int(_) | ty::Uint(_) | ty::Bool);
        match &pat.kind {
            PatKind::Leaf { subpatterns } => {
                let ExprKind::Tuple { fields } = &thir[e].kind else { return false };
                subpatterns.len() == fields.len()
                    && subpatterns.iter().all(|sub| {
                        let others = subpatterns.iter().filter(|o| o.field != sub.field);
                        let mut names = Vec::new();
                        others.for_each(|o| o.pattern.walk_always(|p| names.extend(binding(p))));
                        let value = fields[sub.field.as_usize()];
                        self.combines(thir, &sub.pattern, value) && !names.iter().any(|v| mentions(thir, value, *v))
                    })
            }
            PatKind::Binding { var, subpattern: None, .. } => {
                let is = |e| variable(thir, e) == Some(var.0);
                let free = |e| !mentions(thir, e, var.0);
                match &thir[e].kind {
                    ExprKind::Binary { op, lhs, rhs } if whole(pat.ty) => {
                        *op != BinOp::Sub && how(*op).is_some() && is(*lhs) && free(*rhs)
                            || *op == BinOp::Sub && is(*lhs) && free(*rhs)
                            || *op != BinOp::Sub && how(*op).is_some() && is(*rhs) && free(*lhs)
                    }
                    ExprKind::Call { fun, args, .. } if whole(pat.ty) && args.len() == 2 => {
                        let ty::FnDef(def, _) = thir[*fun].ty.kind() else { return false };
                        let name = self.std_name(*def);
                        let either = matches!(name.as_str(), "Ord::max" | "Ord::min")
                            || traits(&name).is_some() && name != "Sub::sub";
                        (either || name == "Sub::sub") && is(args[0]) && free(args[1])
                            || either && is(args[1]) && free(args[0])
                    }
                    _ => is(e),
                }
            }
            PatKind::Wild => false,
            _ => false,
        }
    }

    /// Whether calling a closure for each item only asks something.
    pub fn asks_only(&mut self, clo: ExprId) -> bool {
        let t = self.et(clo);
        !self.acts(t)
    }
}

fn binding(p: &Pat<'_>) -> Option<HirId> {
    match &p.kind {
        PatKind::Binding { var, .. } => Some(var.0),
        _ => None,
    }
}

/// The function that the variables here belong to.
fn body_owner(outside: &[HirId], made: &HashSet<HirId>) -> Option<DefId> {
    outside.first().or(made.iter().next()).map(|id| id.owner.to_def_id())
}

fn mentions(thir: &Thir<'_>, e: ExprId, var: HirId) -> bool {
    let mut scan = Scan {
        thir,
        made: HashSet::new(),
        used: Vec::new(),
        done: Vec::new(),
        inside: HashSet::new(),
        exits: Vec::new(),
        returns: false,
    };
    scan.visit_expr(&thir[e]);
    scan.used.contains(&var)
}

/// The variable that a pattern for the items of a table gives the key.
fn own_key(pat: &Pat<'_>, pairs: bool) -> Option<HirId> {
    let mut pat = pat;
    if pairs {
        let PatKind::Leaf { subpatterns } = &pat.kind else { return None };
        pat = &subpatterns.iter().find(|s| s.field.as_usize() == 0)?.pattern;
    }
    while let PatKind::Deref { subpattern, .. } = &pat.kind {
        pat = subpattern;
    }
    match &pat.kind {
        PatKind::Binding { var, subpattern: None, mode, .. } if !mode.1.is_mut() => Some(var.0),
        _ => None,
    }
}
