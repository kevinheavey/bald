//! `std::sync::Mutex` as Blood's own `Mutex`.
//!
//! Blood's lock lends its value to a block, `m.with { mut value => .. }`. So a guard that a `let`
//! takes is that block, up to the end of the Rust block that the guard lives in. A lock must be
//! used up on every path: `host.rs` ends one like an open file, at each exit of its block.
//!
//! That makes all that holds a lock linear too. Where this gets a function refused, the package is
//! translated again with locks of that type as `rs.Lock`, a cell with the number of a `std.hot`
//! box. A guard takes the value out and puts it back at the end of its block. Blood lets no task
//! have such a cell, so it is only for locks that threads don't share.
use crate::exprs::{Cx, Var, braces};
use crate::host::Dropped;
use crate::tr::{R, Tr, no};
use rustc_hir::HirId;
use rustc_middle::thir::{self, ExprId, ExprKind, PatKind, StmtKind};
use rustc_middle::ty::{self, GenericArgsRef, Ty};
use rustc_span::Span;
use rustc_span::def_id::DefId;

/// How the statement that ends a lock starts.
pub const END: &str = "let _ = Mutex.into_inner(";

const BACK: &str = "rs.Lock.back<";

/// The variable whose value this statement puts back into a lock.
pub fn guard_in(line: &str) -> Option<&str> {
    let line = line.strip_prefix(BACK)?;
    Some(line.rsplit_once("move ")?.1.trim_end_matches(')'))
}

/// The statement that ends the lock in this place.
pub fn end(place: &str) -> String {
    format!("{END}move {place})")
}

/// What a statement was found to do with a lock.
pub enum Locked {
    No,
    /// It takes the value out of a cell until the end of the block.
    Cell,
    /// The rest of the block, and what it gives, unless that is nothing.
    Rest(Option<String>),
}

impl<'tcx> Tr<'tcx> {
    /// `T` of a `Mutex<T>` of `std`.
    pub fn lock_of(&self, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
        let ty::Adt(def, args) = t.kind() else { return None };
        (self.path(def.did()) == "std::sync::Mutex" && !self.is_receiver_lock(t)).then(|| args.type_at(0))
    }

    /// `T` of a lock that is a cell.
    pub fn cell_lock(&self, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
        self.lock_of(t).filter(|&inner| self.cells.contains(&self.tcx.erase_and_anonymize_regions(inner)))
    }

    /// Note which locks a value has that must be dropped. If it is refused, they can be the reason.
    pub fn note_locks(&self, t: Ty<'tcx>) {
        let mut found = Vec::new();
        self.locks_in(t, &mut Vec::new(), &mut found);
        *self.linear.borrow_mut() = found;
    }

    pub fn locks_in(&self, t: Ty<'tcx>, seen: &mut Vec<Ty<'tcx>>, found: &mut Vec<Ty<'tcx>>) {
        if seen.contains(&t) {
            return;
        }
        seen.push(t);
        if let Some(inner) = self.lock_of(t) {
            if self.cell_lock(t).is_none() && !self.refers(inner) && !self.holds_view(inner) {
                found.push(self.tcx.erase_and_anonymize_regions(inner));
            }
            return;
        }
        match t.kind() {
            ty::Tuple(ts) => ts.iter().for_each(|t| self.locks_in(t, seen, found)),
            ty::Array(t, _) | ty::Slice(t) => self.locks_in(*t, seen, found),
            ty::Closure(_, args) => args.as_closure().upvar_tys().iter().for_each(|t| self.locks_in(t, seen, found)),
            ty::Adt(def, args) => {
                for f in def.all_fields() {
                    let of = self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
                    self.locks_in(of, seen, found);
                }
                args.types().for_each(|t| self.locks_in(t, seen, found));
            }
            _ => {}
        }
    }

    /// The locks because of which something was refused.
    pub fn refused_locks(&mut self, error: &str) {
        if error.contains("must be dropped") || error.starts_with("dropping a ") || error.contains("beside an operand")
        {
            self.wanted.extend(self.linear.borrow().iter().copied());
        }
    }

    /// Whether there is a lock in a value itself, and not only behind a reference. Rust's own locks
    /// need no drop on Linux.
    pub fn owns_lock(&self, t: Ty<'tcx>, seen: &mut Vec<Ty<'tcx>>) -> bool {
        if self.lock_of(t).is_some() {
            return self.cell_lock(t).is_none();
        }
        match t.kind() {
            ty::Tuple(ts) => ts.iter().any(|t| self.owns_lock(t, seen)),
            ty::Array(t, _) | ty::Slice(t) => self.owns_lock(*t, seen),
            ty::Closure(_, args) => args.as_closure().upvar_tys().iter().any(|t| self.owns_lock(t, seen)),
            ty::Adt(def, args) if def.is_phantom_data() => self.owns_lock(args.type_at(0), seen),
            ty::Adt(def, args) => {
                if seen.contains(&t) {
                    return false;
                }
                seen.push(t);
                self.kept_fields(*def).any(|f| {
                    let of = self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
                    self.owns_lock(of, seen)
                })
            }
            _ => false,
        }
    }

    /// Blood's type for a lock.
    pub fn lock_type(&mut self, inner: Ty<'tcx>, span: Span) -> R<String> {
        if self.refers(inner) || self.holds_view(inner) {
            return no(span, format!("a lock of `{inner}`, which refers to something"));
        }
        if self.dropped(inner) != Dropped::Never {
            return no(span, format!("a lock of `{inner}`, which must be dropped"));
        }
        if self.cells.contains(&self.tcx.erase_and_anonymize_regions(inner)) {
            return Ok(format!("rs.Lock<{}>", self.kept_in(inner, span)?.0));
        }
        Ok(format!("Mutex<{}>", self.ty(inner, span)?))
    }

    /// What the box of a cell holds, and whether it has none for `None`.
    fn kept_in(&mut self, inner: Ty<'tcx>, span: Span) -> R<(String, bool)> {
        match inner.kind() {
            ty::Adt(_, args) if self.adt_is(inner, "Option") => Ok((self.ty(args.type_at(0), span)?, true)),
            _ => Ok((self.ty(inner, span)?, false)),
        }
    }

    /// Whether a function calls a closure that it is given while it holds a lock. Blood lends the
    /// value only to a block that is written there, so such a function is written out.
    pub fn lends_locked(&self, def: DefId, args: GenericArgsRef<'tcx>) -> bool {
        self.lends_locked_in(def, args, &mut Vec::new())
    }

    fn lends_locked_in(&self, def: DefId, args: GenericArgsRef<'tcx>, seen: &mut Vec<DefId>) -> bool {
        let Some(id) = def.as_local() else { return false };
        let function = |t: Ty<'tcx>| matches!(t.peel_refs().kind(), ty::Closure(..) | ty::FnDef(..));
        if seen.contains(&def)
            || self.tcx.hir_maybe_body_owned_by(id).is_none()
            || !self.signature(def, args).inputs().iter().any(|&t| function(t))
        {
            return false;
        }
        seen.push(def);
        // A trait's method may have none.
        if self.tcx.hir_maybe_body_owned_by(id).is_none() {
            return false;
        }
        let Ok((thir, _)) = self.tcx.thir_body(id) else { return false };
        let thir = thir.borrow();
        thir.exprs.iter().any(|e| {
            let ExprKind::Call { fun, .. } = &e.kind else { return false };
            let ty::FnDef(def, inner) = thir[*fun].ty.kind() else { return false };
            if self.path(*def) == "std::sync::Mutex::<T>::lock" {
                return true;
            }
            let inner = self.tcx.instantiate_and_normalize_erasing_regions(
                args,
                self.env(),
                ty::EarlyBinder::bind(self.tcx, inner.no_bound_vars().unwrap()),
            );
            def.is_local()
                && matches!(self.tcx.def_kind(*def), rustc_hir::def::DefKind::Fn | rustc_hir::def::DefKind::AssocFn)
                && self.lends_locked_in(*def, inner, seen)
        })
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// `lock` or `into_inner` of a lock whose `Result` is taken apart at once, and the lock.
    /// Only a panic poisons a lock. Here one ends the process, so no lock is ever poisoned.
    fn unpoisoned(&self, e: ExprId) -> Option<(String, ExprId)> {
        let (name, of) = self.without_poison(e)?;
        self.tr.lock_of(self.et(*of.first()?).peel_refs())?;
        Some((name.strip_prefix("Mutex::")?.to_owned(), of[0]))
    }

    /// The call whose error, that the lock is poisoned, this takes away.
    pub fn without_poison(&self, e: ExprId) -> Option<(String, Vec<ExprId>)> {
        let (name, args) = self.lookup_call(e)?;
        match name.as_str() {
            "Result::unwrap" | "Result::expect" => {}
            "Result::unwrap_or_else" => {
                let ty::FnDef(def, _) = self.et(args[1]).kind() else { return None };
                if self.std_name(*def) != "PoisonError::into_inner" {
                    return None;
                }
            }
            _ => return None,
        }
        self.lookup_call(args[0]).map(|(name, args)| (name, args.to_vec()))
    }

    pub fn lock_call(&mut self, e: ExprId, name: &str, args: &[ExprId], span: Span) -> R<Option<String>> {
        if let Some((method, lock)) = self.unpoisoned(e) {
            return match method.as_str() {
                "into_inner" => {
                    let Some(inner) = self.tr.cell_lock(self.et(lock)) else {
                        return Ok(Some(format!("Mutex.into_inner({})", self.val(lock)?)));
                    };
                    let (of, optional) = self.tr.kept_in(inner, span)?;
                    let how = if optional { "into_option" } else { "into_inner" };
                    Ok(Some(format!("rs.Lock.{how}<{of}>({})", self.val(lock)?)))
                }
                _ => no(span, format!("`Mutex::{method}`, but for a guard that a `let` keeps or that is used at once")),
            };
        }
        if let Some(text) = self.receiver_call(e, name, args, span)? {
            return Ok(Some(text));
        }
        if let Some(text) = self.condvar_call(name, span)? {
            return Ok(Some(text));
        }
        if name == "Mutex::new"
            && let Some(inner) = self.tr.lock_of(self.et(e))
        {
            let value = self.val(args[0])?;
            return self.lock_made(inner, &value, span).map(Some);
        }
        Ok(None)
    }

    /// A function that changes a place and is passed by its name, as in `lock.with(Option::take)`.
    pub fn changing_item(&mut self, name: &str, x: &str, t: Ty<'tcx>, span: Span) -> R<Option<String>> {
        if t.ref_mutability() != Some(ty::Mutability::Mut) || !self.is_path(x) {
            return Ok(None);
        }
        Ok(Some(match name {
            "Option::take" => format!("std.mem.replace(mut {x}, .None)"),
            "Vec::pop" => format!("{x}.try_pop()"),
            "Vec::clear" => {
                self.push(format!("{x}.clear()"));
                "()".into()
            }
            "mem::take" => {
                let empty = self.default_of(t.peel_refs(), span)?;
                format!("std.mem.replace(mut {x}, {})", crate::tr::unsuffixed(&empty))
            }
            _ => return Ok(None),
        }))
    }

    /// The body of `{:?}` for the lock `x`. Like Rust's, it does not wait.
    pub fn debug_lock(&mut self, inner: Ty<'tcx>, span: Span) -> R<()> {
        let plain = self.debug_line("value", inner, "false", "text", span)?;
        let pretty = self.debug_line("value", inner, "true", "text", span)?;
        let shown = format!("if alternate {{\n{pretty}\n}} else {{\n{plain}\n}}");
        let looked = if self.tr.cells.contains(&self.tr.tcx.erase_and_anonymize_regions(inner)) {
            let (taken, back) = self.lock_lent("x", "value", inner, span)?;
            format!("if rs.Lock.is_held(x) {{ text = \"\\\"<locked>\\\"\" }} else {{\n{taken}\n{shown}\n{back}\n}}")
        } else {
            format!(
                "let seen = x.try_with {{ mut value => {shown} }}\nif seen is .None {{ text = \"\\\"<locked>\\\"\" }}"
            )
        };
        for line in [
            "let text: str = \"\"".to_owned(),
            looked,
            "if alternate {\nstd.text.push(mut out, \"Mutex {\\n\")\nrs.push_indented(mut out, \"data: \", text)"
                .into(),
            "rs.push_indented(mut out, \"poisoned: \", \"false\")\nstd.text.push(mut out, \"    ..\\n}\")".into(),
            "} else {\nstd.text.push(mut out, \"Mutex { data: \")\nstd.text.push(mut out, text)".into(),
            "std.text.push(mut out, \", poisoned: false, .. }\")\n}".into(),
        ] {
            self.push(line);
        }
        Ok(())
    }

    pub fn lock_made(&mut self, inner: Ty<'tcx>, value: &str, span: Span) -> R<String> {
        let made = self.tr.lock_type(inner, span)?;
        if made.starts_with("rs.") {
            let (of, optional) = self.tr.kept_in(inner, span)?;
            let value = if optional { value.to_owned() } else { format!(".Some({value})") };
            return Ok(format!("rs.Lock.new<{of}>({value})"));
        }
        Ok(format!("Mutex.new<{}>({value})", self.tr.ty(inner, span)?))
    }

    /// The statements that take the value of the lock `cell` out, and put it back.
    fn lock_lent(&mut self, cell: &str, name: &str, inner: Ty<'tcx>, span: Span) -> R<(String, String)> {
        let (of, optional) = self.tr.kept_in(inner, span)?;
        let shown = self.tr.ty(inner, span)?;
        let (how, back) =
            if optional { ("take", format!("move {name}")) } else { ("value", format!(".Some(move {name})")) };
        Ok((format!("let {name}: {shown} = rs.Lock.{how}<{of}>({cell})"), format!("{BACK}{of}>({cell}, {back})")))
    }

    /// The value of a guard that no variable keeps, which goes back at the end of the statement.
    pub fn passing_guard(&mut self, e: ExprId) -> R<Option<String>> {
        let mut of = self.peel(e);
        while let ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } = &self.thir[of].kind {
            of = self.peel(*arg);
        }
        let Some((method, lock)) = self.unpoisoned(of) else { return Ok(None) };
        if method != "lock" {
            return Ok(None);
        }
        let span = self.span(of);
        let t = self.et(lock).peel_refs();
        let Some(inner) = self.tr.cell_lock(t) else {
            // A cell can be left in the middle of a statement.
            let inner = self.tr.lock_of(t).unwrap();
            self.tr.lock_type(inner, span)?;
            let inner = self.tr.tcx.erase_and_anonymize_regions(inner);
            self.tr.wanted.push(inner);
            return no(span, "the guard of a lock that threads may share, but for one that a `let` keeps");
        };
        if self.reading {
            return no(span, "a lock in a lookup that is done twice");
        }
        let cell = self.lock_cell(lock)?;
        let name = self.fresh("guard");
        let (taken, back) = self.lock_lent(&cell, &name, inner, span)?;
        self.push(taken);
        self.temporaries.insert(name.clone());
        self.refills.push((self.loops.len(), back));
        Ok(Some(name))
    }

    /// The place of a lock that is a cell, which no statement after this changes.
    fn lock_cell(&mut self, lock: ExprId) -> R<String> {
        let of = crate::exprs::inner(&self.thir, lock);
        let place = self.place(lock)?;
        if self.et(of).is_ref()
            && (matches!(self.thir[self.peel(of)].kind, ExprKind::Call { .. })
                || self.is_place(of) && place.ends_with(')') && !place.contains('{'))
        {
            // It lasts as long as this reference, which a function gives.
            let shown = self.tr.ty(self.et(lock).peel_refs(), self.span(lock))?;
            let name = self.temp("lock", &format!("view {shown}"), &place);
            self.see_view(&name);
            return Ok(name);
        }
        if !self.is_place(of) || place.ends_with(')') || place.contains('{') {
            return no(self.span(lock), "a lock that no variable holds");
        }
        self.settled_place(&place)
    }

    /// Refuse a guard that no variable keeps where it would be put back too late, or be taken too
    /// early, for other code that may take the same lock.
    pub fn check_guards(&mut self) -> R<()> {
        let thir = self.thir.clone();
        let mut guards = Vec::new();
        for e in thir.exprs.indices() {
            if self.tr.adt_is(self.et(e), "MutexGuard") && self.unpoisoned(e).is_some_and(|(m, _)| m == "lock") {
                guards.push(self.span(e));
            }
        }
        if guards.is_empty() {
            return Ok(());
        }
        let within = |outer: Span| guards.iter().copied().find(|&g| outer.source_callsite().contains(g));
        // Code of `std` takes no lock, unless it is given something of the package.
        let own = |t: Ty<'tcx>| {
            t.walk().filter_map(|a| a.as_type()).any(|t| match t.kind() {
                ty::Adt(def, _) => def.did().is_local(),
                ty::Closure(..) | ty::FnPtr(..) | ty::Dynamic(..) => true,
                ty::FnDef(def, _) => def.is_local(),
                _ => false,
            })
        };
        let locks = |e: ExprId| match &thir[e].kind {
            ExprKind::Call { fun, .. } => match self.et(*fun).kind() {
                ty::FnDef(def, args) => {
                    let made = matches!(self.tr.tcx.def_kind(*def), rustc_hir::def::DefKind::Ctor(..));
                    !made && (def.is_local() || args.skip_binder().types().any(own))
                        || self.tr.adt_is(self.et(e), "MutexGuard")
                }
                _ => true,
            },
            _ => false,
        };
        let calls = |outer: Span| {
            let outer = outer.source_callsite();
            thir.exprs.indices().any(|e| locks(e) && outer.contains(thir[e].span.source_callsite()))
        };
        for expr in &thir.exprs {
            match &expr.kind {
                ExprKind::If { cond, else_opt: Some(other), .. } => {
                    let lets = thir.exprs.iter().filter_map(|e| match e.kind {
                        ExprKind::Let { expr: of, .. } if self.span(*cond).contains(e.span) => Some(self.span(of)),
                        _ => None,
                    });
                    if let Some(guard) = lets.filter_map(within).next()
                        // The `else` of a `while let` only leaves the loop.
                        && !self.span(*other).contains(self.span(*cond))
                        && calls(self.span(*other))
                    {
                        return no(guard, "a guard that ends before the `else`, which may lock again");
                    }
                }
                ExprKind::Assign { lhs, rhs } | ExprKind::AssignOp { lhs, rhs, .. } => {
                    if let Some(guard) = within(self.span(*lhs))
                        && self.effects(*rhs)
                        && calls(self.span(*rhs))
                    {
                        return no(guard, "a lock that is taken after a value that may lock too");
                    }
                }
                _ => {}
            }
        }
        for stmt in &thir.stmts {
            if let StmtKind::Let { initializer: Some(init), else_block: Some(other), .. } = &stmt.kind
                && let Some(guard) = within(self.span(*init))
                && calls(thir[*other].span)
            {
                return no(guard, "a guard that ends before the `else`, which may lock again");
            }
        }
        Ok(())
    }

    /// The lock of `let guard = lock.lock().unwrap()`, and the variable.
    fn guard_of(&self, stmt: thir::StmtId) -> Option<(ExprId, HirId, String)> {
        let StmtKind::Let { pattern, initializer: Some(init), else_block: None, .. } = &self.thir[stmt].kind else {
            return None;
        };
        let PatKind::Binding { var, name, subpattern: None, .. } = &pattern.kind else { return None };
        let (method, lock) = self.unpoisoned(*init)?;
        (method == "lock").then(|| (lock, var.0, name.to_string()))
    }

    /// A guard that is moved ends early, or late.
    pub fn check_unmoved(&self, var: HirId) -> R<()> {
        let thir = &self.thir;
        let mut borrowed = Vec::new();
        for expr in &thir.exprs {
            if let ExprKind::Borrow { arg, .. } = expr.kind {
                borrowed.push(self.peel(arg));
            }
        }
        let is_guard = |e: ExprId| matches!(thir[e].kind, ExprKind::VarRef { id } | ExprKind::UpvarRef { var_hir_id: id, .. } if id.0 == var);
        let moved = |&e: &ExprId| is_guard(e) && !borrowed.contains(&e) && !self.waits_with(e);
        match thir.exprs.indices().find(moved) {
            Some(e) => no(self.span(e), "moving the guard of a lock"),
            None => Ok(()),
        }
    }

    /// If this statement takes a guard of a Blood lock, this translates the rest of its block too, which
    /// has `after` more statements and the value `tail`.
    pub fn locked(&mut self, stmt: thir::StmtId, after: &[thir::StmtId], tail: Option<ExprId>) -> R<Locked> {
        if self.waited(stmt)? || self.locked_receiver(stmt)? {
            return Ok(Locked::Cell);
        }
        let Some((lock, var, hint)) = self.guard_of(stmt) else { return Ok(Locked::No) };
        let span = self.span(lock);
        let thir = self.thir.clone();
        self.check_unmoved(var)?;
        let place = {
            let of = crate::exprs::inner(&thir, lock);
            if self.tr.cell_lock(self.et(lock).peel_refs()).is_some() {
                String::new()
            } else if !self.is_place(of) {
                return no(span, "a lock that no variable holds");
            } else {
                self.place(lock)?
            }
        };
        let t = tail.map(|e| self.et(e)).filter(|t| !t.is_unit() && !t.is_never());
        let name = self.fresh(&hint);
        self.vars.insert(var, Var::Text(name.clone()));
        if let Some(inner) = self.tr.cell_lock(self.et(lock).peel_refs()) {
            let cell = self.lock_cell(lock)?;
            let (taken, back) = self.lock_lent(&cell, &name, inner, span)?;
            self.push(taken);
            self.refills.push((self.loops.len(), back));
            return Ok(Locked::Cell);
        }
        if let Some(t) = t.filter(|&t| self.tr.refers(t)) {
            // Blood takes it for something in the locked value. A cell lends its value to no block.
            let inner = self.tr.lock_of(self.et(lock).peel_refs()).unwrap();
            self.tr.lock_type(inner, span)?;
            let inner = self.tr.tcx.erase_and_anonymize_regions(inner);
            self.tr.wanted.push(inner);
            return no(span, format!("a `{t}` from under a lock that threads may share"));
        }
        let loops = std::mem::take(&mut self.loops);
        let refills = std::mem::take(&mut self.refills);
        let returns = self.returns.take();
        // A `return` would have to leave Blood's block too.
        let left = |e: &thir::Expr<'tcx>| matches!(e.kind, ExprKind::Return { .. }) && e.span.lo() >= span.lo();
        let done = if let Some(e) = thir.exprs.iter().find(|e| left(e)) {
            no(e.span, "a `return` while a lock is held")
        } else {
            self.buffer(|cx| cx.stretch(after, tail, t.is_none(), span))
        };
        self.loops = loops;
        self.refills = refills;
        self.returns = returns;
        let (mut lines, value) = done?;
        lines.extend(value);
        let text = format!("{place}.with {{ mut {name} => {} }}", braces(&lines));
        let Some(t) = t else {
            self.push(text);
            return Ok(Locked::Rest(None));
        };
        let shown = self.tr.ty(t, span)?;
        let result = self.temp("locked", &shown, &text);
        Ok(Locked::Rest(Some(self.passed(&result, t))))
    }
}
