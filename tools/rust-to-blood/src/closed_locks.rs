//! Fields with a lock of what Blood's locks can't hold: references, or what must be dropped. Or
//! with a cell that is filled once with what Blood's cells can't hold.
//!
//! They are left out of their structs, and so are references to them. Such a field may only be
//! given an empty value, or a reference, and nothing may look into it, so nobody can tell. Most
//! crates only pass the structs on.
use crate::exprs::Cx;
use crate::host::Dropped;
use crate::tr::Tr;
use rustc_middle::thir::visit::{Visitor, walk_expr};
use rustc_middle::thir::{Expr, ExprId, ExprKind, Thir};
use rustc_middle::ty::{self, Ty};
use std::collections::HashSet;

/// The cells that are filled once, and how `bald_par` wraps them.
pub const ONCE: &[&str] = &["std::sync::OnceLock", "std::cell::OnceCell", "bald_par::Once", "bald_par::RaceOnce"];

impl<'tcx> Tr<'tcx> {
    /// Whether the field, as its struct writes it, has such a lock.
    pub fn has_closed_lock(&self, f: &ty::FieldDef) -> bool {
        if let Some(&known) = self.closed.borrow().get(&f.did) {
            return known;
        }
        // A type that holds itself adds nothing.
        self.closed.borrow_mut().insert(f.did, false);
        let t = self.tcx.type_of(f.did).instantiate_identity();
        let t = self.tcx.normalize_erasing_regions(ty::TypingEnv::post_analysis(self.tcx, f.did), t);
        let found = self.closed_lock_in(self.messages(t), &mut Vec::new());
        self.closed.borrow_mut().insert(f.did, found);
        found
    }

    fn closed_lock_in(&self, t: Ty<'tcx>, around: &mut Vec<Ty<'tcx>>) -> bool {
        if let Some(inner) = self.lock_of(t) {
            // What this finds out about other locks is not asked for here.
            let linear = self.linear.borrow().clone();
            let closed = self.refers(inner) || self.holds_view(inner) || self.dropped(inner) != Dropped::Never;
            *self.linear.borrow_mut() = linear;
            return closed;
        }
        if let Some(inner) = self.boxed_once(t) {
            let linear = self.linear.borrow().clone();
            // One with a lock can be held once the lock is a cell, see `locks`.
            let locked = self.owns_lock(inner, &mut Vec::new());
            let closed = self.owns_copy(inner) && self.unheld(inner).is_some()
                || !locked && self.dropped(inner) != Dropped::Never;
            *self.linear.borrow_mut() = linear;
            return closed;
        }
        match t.kind() {
            ty::Tuple(ts) => ts.iter().any(|t| self.closed_lock_in(t, around)),
            ty::Array(t, _) | ty::Ref(_, t, ty::Mutability::Not) => self.closed_lock_in(*t, around),
            // The fields of another struct are left out there, but for what this one puts into them.
            ty::Adt(def, args) if def.did().is_local() => {
                if args.types().next().is_none() || around.contains(&t) {
                    return false;
                }
                around.push(t);
                let found = self.kept_fields(*def).any(|f| {
                    let of = self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
                    self.closed_lock_in(of, around)
                });
                around.pop();
                found
            }
            ty::Adt(_, args) if ["Option", "Box", "Vec", "OnceLock", "OnceCell"].iter().any(|n| self.adt_is(t, n)) => {
                self.closed_lock_in(args.type_at(0), around)
            }
            _ => false,
        }
    }
}

/// Collects the parts of expressions.
struct Parts<'a, 'tcx> {
    thir: &'a Thir<'tcx>,
    found: Vec<*const Expr<'tcx>>,
}

impl<'a, 'tcx> Visitor<'a, 'tcx> for Parts<'a, 'tcx> {
    fn thir(&self) -> &'a Thir<'tcx> {
        self.thir
    }

    fn visit_expr(&mut self, e: &'a Expr<'tcx>) {
        self.found.push(e);
        walk_expr(self, e);
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// The expressions that only give fields that are left out. They are not translated.
    pub fn values_left_out(&self) -> HashSet<ExprId> {
        let mut parts = Parts { thir: &self.thir, found: Vec::new() };
        for expr in &self.thir.exprs {
            let ExprKind::Adt(adt) = &expr.kind else { continue };
            for given in &adt.fields {
                if self.tr.is_left_out(&adt.adt_def.variant(adt.variant_index).fields[given.name]) {
                    parts.visit_expr(&self.thir[given.expr]);
                }
            }
        }
        let found: HashSet<_> = parts.found.into_iter().collect();
        self.thir.exprs.iter_enumerated().filter(|(_, e)| found.contains(&(*e as *const _))).map(|(e, _)| e).collect()
    }

    /// Whether a field that is left out loses nothing with this value: it is `None`, or what
    /// `Default` or `new` give without arguments, in a lock, box or array or not, or the raw
    /// memory of a `SeededOnce` with its seed. For the structs that `STRUCTS` `knows`, `new` and
    /// `Default` may be the crate's own.
    pub fn is_empty_value(&self, e: ExprId, knows: bool) -> bool {
        match &self.thir[self.peel(e)].kind {
            ExprKind::Adt(adt) if adt.adt_def.is_union() => adt.fields.iter().all(|f| !self.effects(f.expr)),
            ExprKind::Call { fun, args, .. }
                if let [inner] = **args
                    && matches!(self.et(*fun).kind(), ty::FnDef(def, _)
                        if self.tr.path(*def).starts_with("std::cell::UnsafeCell")) =>
            {
                self.is_empty_value(inner, knows)
            }
            // A reference that nothing uses.
            _ if self.tr.is_copy(self.et(e)) && !self.effects(e) => true,
            _ => self.tr.is_empty_in(&self.thir, e, knows),
        }
    }
}

impl<'tcx> Tr<'tcx> {
    pub fn is_empty_in(&self, thir: &Thir<'tcx>, e: ExprId, knows: bool) -> bool {
        match &thir[e].kind {
            ExprKind::Scope { value, .. } => self.is_empty_in(thir, *value, knows),
            ExprKind::ValueExpr { source } => self.is_empty_in(thir, *source, knows),
            ExprKind::Block { block } => {
                let block = &thir[*block];
                block.stmts.is_empty() && block.expr.is_some_and(|e| self.is_empty_in(thir, e, knows))
            }
            ExprKind::Call { fun, args, .. } => {
                let ty::FnDef(def, _) = *thir[*fun].ty.kind() else { return false };
                let path = self.path(def);
                match (&**args, self.tcx.item_name(def).as_str()) {
                    ([], "default" | "new") => {
                        let cell = ONCE.iter().any(|c| path.starts_with(c));
                        let own = def.is_local() && self.tcx.item_name(def).as_str() == "new" && !cell;
                        knows || !own && self.starts_empty(thir[e].ty, &mut Vec::new())
                    }
                    ([inner], "new") => {
                        let within = ["bald_par::Mutex", "std::sync::Mutex", "std::boxed::Box"];
                        within.iter().any(|w| path.starts_with(w)) && self.is_empty_in(thir, *inner, knows)
                    }
                    ([each], "from_fn") if path == "std::array::from_fn" => self.gives_empty(thir, *each, knows),
                    _ => false,
                }
            }
            ExprKind::Adt(adt) => self.adt_is(thir[e].ty, "Option") && adt.fields.is_empty(),
            _ => false,
        }
    }

    /// Whether this is a closure whose body is only such a value.
    fn gives_empty(&self, thir: &Thir<'tcx>, closure: ExprId, knows: bool) -> bool {
        match &thir[closure].kind {
            ExprKind::Scope { value, .. } => self.gives_empty(thir, *value, knows),
            ExprKind::Closure(c) => {
                let Ok((thir, body)) = self.tcx.thir_body(c.closure_id) else { return false };
                self.is_empty_in(&thir.borrow(), body, knows)
            }
            _ => false,
        }
    }

    /// Whether `Default` of this type, or `new()` of the standard library, only makes an empty
    /// value, which does nothing at its end either.
    fn starts_empty(&self, t: Ty<'tcx>, seen: &mut Vec<Ty<'tcx>>) -> bool {
        const EMPTY: &[&str] = &["String", "Vec", "VecDeque", "BTreeMap", "BTreeSet", "Option", "OnceLock", "OnceCell"];
        match t.kind() {
            ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Float(_) => true,
            ty::Tuple(ts) => ts.iter().all(|t| self.starts_empty(t, seen)),
            ty::Array(t, _) => self.starts_empty(*t, seen),
            ty::Adt(_, args) if self.lock_of(t).is_some() || self.adt_is(t, "Box") => {
                self.starts_empty(args.type_at(0), seen)
            }
            ty::Adt(..) if EMPTY.iter().any(|n| self.adt_is(t, n)) => true,
            ty::Adt(def, _) if ONCE.contains(&self.path(def.did()).as_str()) => true,
            ty::Adt(def, args) if self.adt_is(t, "HashMap") || self.adt_is(t, "HashSet") => {
                // Its hasher is made too.
                let made = |hasher: Ty<'tcx>| hasher.ty_adt_def().is_some_and(|h| !h.did().is_local());
                def.is_struct() && args.types().nth(if self.adt_is(t, "HashMap") { 2 } else { 1 }).is_some_and(made)
            }
            ty::Adt(def, args) if def.did().is_local() && def.is_struct() => {
                let trait_id = self.tcx.get_diagnostic_item(rustc_span::sym::Default);
                let derived = |d| self.tcx.is_automatically_derived(d);
                if seen.contains(&t) || !self.trait_impl(t, trait_id, None).is_some_and(derived) {
                    return false;
                }
                seen.push(t);
                let empty = def.all_fields().all(|f| {
                    self.starts_empty(self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args)), seen)
                });
                seen.pop();
                empty
            }
            _ => false,
        }
    }
}
