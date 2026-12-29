//! `std::sync::Mutex` as Blood's own `Mutex`.
//!
//! Blood's lock lends its value to a block, `m.with { mut value => .. }`. So a guard that a `let`
//! takes is that block, up to the end of the Rust block that the guard lives in. A lock must be
//! used up on every path: `host.rs` ends one like an open file, at each exit of its block.
use crate::exprs::{Cx, Var, braces};
use crate::host::Dropped;
use crate::tr::{R, Tr, no};
use rustc_hir::HirId;
use rustc_middle::thir::visit::{Visitor, walk_expr};
use rustc_middle::thir::{self, ExprId, ExprKind, PatKind, StmtKind};
use rustc_middle::ty::{self, GenericArgsRef, Ty};
use rustc_span::Span;
use rustc_span::def_id::DefId;

/// What `host.rs` calls the end of a lock.
pub const LOCK: &str = "Mutex";

/// How the statement that ends a lock starts.
pub const END: &str = "let _ = Mutex.into_inner(";

/// The statement that ends the lock in this place.
pub fn end(place: &str) -> String {
    format!("{END}move {place})")
}

impl<'tcx> Tr<'tcx> {
    /// `T` of a `Mutex<T>` of `std`.
    pub fn lock_of(&self, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
        let ty::Adt(def, args) = t.kind() else { return None };
        (self.path(def.did()) == "std::sync::Mutex").then(|| args.type_at(0))
    }

    /// Blood's type for a lock.
    pub fn lock_type(&mut self, inner: Ty<'tcx>, span: Span) -> R<String> {
        if self.refers(inner) || self.holds_view(inner) {
            return no(span, format!("a lock of `{inner}`, which refers to something"));
        }
        if self.dropped(inner) != Dropped::Never {
            return no(span, format!("a lock of `{inner}`, which must be dropped"));
        }
        Ok(format!("Mutex<{}>", self.ty(inner, span)?))
    }

    /// Whether a function calls a closure that it is given while it holds a lock. Blood lends the
    /// value only to a block that is written there, so such a function is written out.
    pub fn lends_locked(&self, def: DefId, args: GenericArgsRef<'tcx>) -> bool {
        self.lends_locked_in(def, args, &mut Vec::new())
    }

    fn lends_locked_in(&self, def: DefId, args: GenericArgsRef<'tcx>, seen: &mut Vec<DefId>) -> bool {
        let Some(id) = def.as_local() else { return false };
        let function = |t: Ty<'tcx>| matches!(t.peel_refs().kind(), ty::Closure(..) | ty::FnDef(..));
        if seen.contains(&def) || !self.signature(def, args).inputs().iter().any(|&t| function(t)) {
            return false;
        }
        seen.push(def);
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
        let (name, of) = self.lookup_call(args[0])?;
        self.tr.lock_of(self.et(*of.first()?).peel_refs())?;
        Some((name.strip_prefix("Mutex::")?.to_owned(), of[0]))
    }

    pub fn lock_call(&mut self, e: ExprId, name: &str, args: &[ExprId], span: Span) -> R<Option<String>> {
        if let Some((method, lock)) = self.unpoisoned(e) {
            return match method.as_str() {
                "into_inner" => Ok(Some(format!("Mutex.into_inner({})", self.val(lock)?))),
                _ => no(span, format!("`Mutex::{method}`, but for a guard that a `let` keeps to the end of its block")),
            };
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
        for line in [
            "let text: str = \"\"".to_owned(),
            format!("let seen = x.try_with {{ mut value => if alternate {{\n{pretty}\n}} else {{\n{plain}\n}} }}"),
            "if seen is .None { text = \"\\\"<locked>\\\"\" }".into(),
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
        self.tr.lock_type(inner, span)?;
        Ok(format!("Mutex.new<{}>({value})", self.tr.ty(inner, span)?))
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

    /// If this statement takes a guard, the rest of its block, which has `after` more statements
    /// and the value `tail`: what the block gives, unless that is nothing.
    pub fn locked(
        &mut self,
        stmt: thir::StmtId,
        after: &[thir::StmtId],
        tail: Option<ExprId>,
    ) -> R<Option<Option<String>>> {
        let Some((lock, var, hint)) = self.guard_of(stmt) else { return Ok(None) };
        let span = self.span(lock);
        let thir = self.thir.clone();
        // A guard that is moved ends early, or late.
        let mut borrowed = Vec::new();
        for expr in &thir.exprs {
            if let ExprKind::Borrow { arg, .. } = expr.kind {
                borrowed.push(self.peel(arg));
            }
        }
        let is_guard = |e: ExprId| matches!(thir[e].kind, ExprKind::VarRef { id } | ExprKind::UpvarRef { var_hir_id: id, .. } if id.0 == var);
        if let Some(e) = thir.exprs.indices().find(|&e| is_guard(e) && !borrowed.contains(&e)) {
            return no(self.span(e), "moving the guard of a lock");
        }
        let place = {
            let of = crate::exprs::inner(&thir, lock);
            if !self.is_place(of) {
                return no(span, "a lock that no variable holds");
            }
            self.place(lock)?
        };
        let t = tail.map(|e| self.et(e)).filter(|t| !t.is_unit() && !t.is_never());
        if t.is_some_and(|t| self.tr.refers(t)) {
            return no(span, format!("a `{}` from under a lock", t.unwrap()));
        }
        let name = self.fresh(&hint);
        self.vars.insert(var, Var::Text(name.clone()));
        let loops = std::mem::take(&mut self.loops);
        let refills = std::mem::take(&mut self.refills);
        let returns = self.returns.take();
        // A `return` would have to leave Blood's block too.
        let left = |e: &thir::Expr<'tcx>| matches!(e.kind, ExprKind::Return { .. }) && e.span.lo() >= span.lo();
        let done = if let Some(e) = thir.exprs.iter().find(|e| left(e)) {
            no(e.span, "a `return` while a lock is held")
        } else {
            self.buffer(|cx| {
                cx.statements(after)?;
                let value = match tail {
                    Some(e) if t.is_none() => {
                        cx.discard(e)?;
                        None
                    }
                    Some(e) => Some(cx.val(e)?),
                    None => None,
                };
                cx.close(0, 0, value.zip(tail))
            })
        };
        self.loops = loops;
        self.refills = refills;
        self.returns = returns;
        let (mut lines, value) = done?;
        lines.extend(value);
        let text = format!("{place}.with {{ mut {name} => {} }}", braces(&lines));
        let Some(t) = t else {
            self.push(text);
            return Ok(Some(None));
        };
        let shown = self.tr.ty(t, span)?;
        let result = self.temp("locked", &shown, &text);
        Ok(Some(Some(self.passed(&result, t))))
    }

    /// Note that the lock in this place moves. Blood asks that it moves on every path or on none,
    /// so only a `return` may move it from inside an `if`, `match` or loop.
    pub fn release(&mut self, place: &str, span: Span) -> R<()> {
        let root = place.split('.').next().unwrap();
        let Some(var) = self.vars.iter().find(|(_, v)| matches!(v, Var::Text(t) if t == root)).map(|(id, _)| *id)
        else {
            // Made for this one use.
            self.released.push(end(place));
            return Ok(());
        };
        let declared = self.tr.tcx.hir_span(var);
        let thir = self.thir.clone();
        let mut parts: Vec<ExprId> = Vec::new();
        for expr in &thir.exprs {
            match &expr.kind {
                ExprKind::If { then, else_opt, .. } => {
                    parts.push(*then);
                    parts.extend(else_opt);
                }
                ExprKind::Match { arms, .. } if arms.len() > 1 => parts.extend(arms.iter().map(|a| thir[*a].body)),
                ExprKind::Loop { body } => parts.push(*body),
                ExprKind::LogicalOp { rhs, .. } => parts.push(*rhs),
                _ => {}
            }
        }
        let sometimes = parts.into_iter().any(|part| {
            let mut found = Found { thir: &thir, span, returns: false, moved: false, returned: false };
            found.visit_expr(&thir[part]);
            found.moved && !found.returned && !thir[part].span.contains(declared)
        });
        if sometimes {
            return no(span, "moving a lock on some paths only");
        }
        self.released.push(end(place));
        Ok(())
    }
}

/// Looks for the move of the place at `span`, and whether that is in a `return`.
struct Found<'a, 'tcx> {
    thir: &'a thir::Thir<'tcx>,
    span: Span,
    returns: bool,
    moved: bool,
    returned: bool,
}

impl<'a, 'tcx> Visitor<'a, 'tcx> for Found<'a, 'tcx> {
    fn thir(&self) -> &'a thir::Thir<'tcx> {
        self.thir
    }

    fn visit_expr(&mut self, e: &'a thir::Expr<'tcx>) {
        if matches!(e.kind, ExprKind::VarRef { .. } | ExprKind::Field { .. }) && e.span.source_callsite() == self.span {
            self.moved = true;
            self.returned |= self.returns;
        }
        let before = self.returns;
        self.returns |= matches!(e.kind, ExprKind::Return { .. });
        walk_expr(self, e);
        self.returns = before;
    }
}
