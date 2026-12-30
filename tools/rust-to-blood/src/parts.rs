//! Values taken apart, where Blood does not let a part leave a variable that holds views.

use crate::exprs::{Cx, Var, is_name};
use crate::gaps::mentions;
use crate::order::root;
use crate::tr::{R, field_name};
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_middle::thir::{ExprId, ExprKind, Pat, PatKind, StmtKind};
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

impl<'tcx> Cx<'_, 'tcx> {
    /// A function that is one expression and moves fields out of a parameter takes the whole apart:
    /// Blood moves no field with views out of a variable that stays.
    pub fn part_params(&mut self, lines: &mut [String], span: Span) -> R<()> {
        let [line] = lines else { return Ok(()) };
        for (name, t) in self.params.clone() {
            let ty::Adt(def, _) = t.kind() else { continue };
            if !def.is_struct()
                || !def.did().is_local()
                || !self.tr.holds_view(t)
                || self.tr.dropped(t) != crate::host::Dropped::Never
                || !line.contains(&format!("move {name}."))
            {
                continue;
            }
            let fields: Vec<_> = def.non_enum_variant().fields.iter().collect();
            let mut text = line.clone();
            let mut patterns = Vec::new();
            for field in fields {
                let field = field_name(field);
                let part = format!("move {name}.{field}");
                let ends = |at: usize| {
                    !text[at + part.len()..].starts_with(|c: char| c.is_alphanumeric() || "_.[".contains(c))
                };
                let Some(at) = text.match_indices(&part).map(|m| m.0).find(|&at| ends(at)) else {
                    patterns.push(format!("{field}: _"));
                    continue;
                };
                let other = self.fresh(&field);
                text.replace_range(at..at + part.len(), &format!("move {other}"));
                patterns.push(format!("{field}: {other}"));
            }
            // Only what is moved whole, and once.
            if mentions(&text, &name) {
                continue;
            }
            let shown = self.tr.ty(t, span)?;
            *line = format!("match move {name} {{\n{shown} {{ {} }} => {text}\n}}", patterns.join(", "));
        }
        Ok(())
    }

    /// A list that leaves several loops at once. Blood doesn't see that the code after the
    /// loops is then skipped, so an empty one stays behind.
    pub fn leaves_loops(&self, value: String, span: Span) -> String {
        let mut value = value;
        for (id, var) in &self.vars {
            let Var::Text(name) = var else { continue };
            let moved = format!("move {name}");
            if !is_name(name) || !value.trim_end_matches(')').ends_with(&moved) || !self.is_used_after(*id, span) {
                continue;
            }
            let list = self.thir.exprs.iter().any(|e| {
                matches!(e.kind, ExprKind::VarRef { id: of } if of.0 == *id)
                    && (self.tr.adt_is(e.ty, "Vec") || self.tr.adt_is(e.ty, "String"))
            });
            if list {
                let ends = value.trim_end_matches(')').len();
                value.replace_range(ends - moved.len()..ends, &format!("std.mem.take(mut {name})"));
                return value;
            }
        }
        value
    }

    /// Whether `list.push(x)` with a list of references gets a part of something that came from
    /// `list.pop()`. Blood takes that for a view of the list in every form.
    pub fn puts_back(&self, args: &[ExprId]) -> bool {
        let Some(list) = root(&self.thir, args[0]) else { return false };
        if !crate::models::generic_first(self.et(args[0]).peel_refs()).is_ref() {
            return false;
        }
        let given = self.span(args[1]);
        let popped = |e: ExprId| {
            self.lookup_call(e).is_some_and(|(name, of)| name == "Vec::pop" && root(&self.thir, of[0]) == Some(list))
        };
        let used = |pat: &Pat<'tcx>| {
            let mut found = false;
            pat.walk_always(|p| {
                let PatKind::Binding { var, .. } = p.kind else { return };
                found |= self.thir.exprs.iter().any(|e| {
                    matches!(e.kind, ExprKind::VarRef { id } if id == var) && given.contains(e.span.source_callsite())
                });
            });
            found
        };
        self.thir.exprs.iter().any(|e| match &e.kind {
            ExprKind::Let { expr, pat } => popped(*expr) && used(pat),
            ExprKind::Match { scrutinee, arms, .. } => {
                popped(*scrutinee) && arms.iter().any(|&a| used(&self.thir[a].pattern))
            }
            _ => false,
        }) || self.thir.stmts.iter().any(|s| {
            matches!(&s.kind, StmtKind::Let { pattern, initializer: Some(from), .. } if popped(*from) && used(pattern))
        })
    }

    /// `while let Some(name) = list.pop()` with a list of views that the caller gave away, and
    /// that only this loop uses. Blood takes a popped view for one of the list, and lets it be kept
    /// from a `for`.
    pub fn emptied(&self, head: &str, cond: ExprId, span: Span) -> Option<(String, String)> {
        let (list, name) = head.strip_suffix(')')?.split_once(".try_pop() is .Some(")?;
        let (_, t) = self.params.iter().find(|(name, _)| name == list)?;
        if !is_name(name)
            || !self.loops.is_empty()
            || !self.tr.adt_is(*t, "Vec")
            || !crate::models::generic_first(*t).is_ref()
        {
            return None;
        }
        let (cond, span) = (self.span(cond), span.source_callsite());
        let used = self.thir.exprs.iter().any(|e| {
            let there = e.span.source_callsite();
            matches!(e.kind, ExprKind::VarRef { id } if self.var_text(id.0).as_deref() == Some(list))
                && !cond.contains(there)
                && there.hi() > span.lo()
        });
        (!used).then(|| (list.to_owned(), name.to_owned()))
    }

    /// What an arm found, as the value of the arm. Blood takes no `clone()` there of a
    /// `Copy` value with views: a tuple is written from its parts, a struct gets a name.
    pub fn handed(&mut self, v: &str, t: Ty<'tcx>, span: Span) -> R<String> {
        if self.tr.is_copy(t) && self.tr.holds_view(t) && self.is_path(v) {
            match t.kind() {
                ty::Tuple(ts) => {
                    let parts = (0..ts.len()).map(|i| format!("{v}.{i}")).collect::<Vec<_>>();
                    return Ok(format!("({})", parts.join(", ")));
                }
                ty::Adt(def, _) if def.did().is_local() => {
                    let shown = self.tr.ty(t, span)?;
                    return Ok(self.temp("kept", &shown, v));
                }
                _ => {}
            }
        }
        Ok(self.passed(v, t))
    }

    /// A list of constants that may leave the function: for Blood it lives on only if it is all literals.
    pub fn spelled(&mut self, fields: &[ExprId], t: Ty<'tcx>) -> R<Option<String>> {
        let item = t.builtin_index().filter(|i| i.is_integral() || i.is_bool());
        let leaves = self.output().is_some_and(|o| o.is_ref() && o.peel_refs().builtin_index() == item);
        let thir = self.thir.clone();
        let named = |e: &ExprId| matches!(thir[self.peel(*e)].kind, ExprKind::NamedConst { .. });
        let known = |e: &ExprId| named(e) || matches!(thir[self.peel(*e)].kind, ExprKind::Literal { .. });
        if item.is_none() || !leaves || !fields.iter().any(named) || !fields.iter().all(known) {
            return Ok(None);
        }
        let mut texts = Vec::new();
        for &e in fields {
            texts.push(match thir[self.peel(e)].kind {
                ExprKind::NamedConst { def_id, args, .. } => {
                    match self.tr.value_of(def_id, args, self.et(e), self.span(e)) {
                        Some(text) => text?,
                        None => return Ok(None),
                    }
                }
                _ => self.val(e)?,
            });
        }
        Ok(Some(format!("[{}]", texts.join(", "))))
    }

    /// `match` on a parameter that holds views and is used only here, by its name: it moves.
    pub fn last_use(&self, e: ExprId, text: String) -> String {
        let ExprKind::VarRef { id } = self.thir[self.peel(e)].kind else { return text };
        let t = self.et(e);
        let given = self.params.iter().any(|(name, of)| *name == text && *of == t);
        let once =
            self.thir.exprs.iter().filter(|e| matches!(e.kind, ExprKind::VarRef { id: of } if of == id)).count() == 1;
        let whole = given && once && !t.is_ref() && !self.tr.is_copy(t) && self.tr.holds_view(t);
        if whole && !self.thir.exprs.iter().any(|e| matches!(e.kind, ExprKind::Loop { .. } | ExprKind::Closure(_))) {
            return format!("move {text}");
        }
        text
    }

    /// The list that a `&[T]` argument is made from, through `Deref`.
    pub fn listed_in(&self, e: ExprId) -> Ty<'tcx> {
        self.et(self.lent_from(e)).peel_refs()
    }

    pub fn lent_from(&self, e: ExprId) -> ExprId {
        let mut e = self.uncoerced(e);
        while let ExprKind::Call { fun, args, .. } = &self.thir[e].kind
            && matches!(*self.et(*fun).kind(), ty::FnDef(def, _) if self.is_deref(def))
        {
            e = self.uncoerced(args[0]);
        }
        e
    }

    fn is_deref(&self, def: DefId) -> bool {
        self.tr.path(def) == "std::ops::Deref::deref"
    }

    /// `Deref::deref(&x)` of a type whose `deref` only gives a field of `x`: that field.
    pub fn field_of_deref(&mut self, fun: ExprId, of: ExprId, span: Span) -> R<Option<String>> {
        let ty::FnDef(def, generic) = *self.et(fun).kind() else { return Ok(None) };
        let tcx = self.tr.tcx;
        let found = ty::Instance::try_resolve(tcx, self.tr.env(), def, generic.skip_binder());
        let Some(id) = found.ok().flatten().and_then(|f| f.def_id().as_local()) else { return Ok(None) };
        let Some(fields) = self.given_field(id) else { return Ok(None) };
        let mut t = self.et(of).peel_refs();
        let mut place = if self.tr.path(def).ends_with("mut") { self.mut_place(of)? } else { self.place(of)? };
        for i in fields {
            let (name, next) = self.field(t, i, span)?;
            place = format!("{place}.{name}");
            t = next;
        }
        Ok(Some(place))
    }

    /// What the `Deref` of a type of the crates lends of `v`.
    pub fn own_deref(&mut self, v: &str, t: Ty<'tcx>) -> Option<String> {
        let tcx = self.tr.tcx;
        let method = tcx.associated_items(tcx.lang_items().deref_trait()?).in_definition_order().find(|i| i.is_fn())?;
        let args = tcx.mk_args(&[t.into()]);
        let found = ty::Instance::try_resolve(tcx, self.tr.env(), method.def_id, args).ok()??;
        found.def_id().is_local().then(|| {
            let name = self.tr.instance(found.def_id(), found.args);
            self.calls.insert(name.clone());
            format!("{name}({v})")
        })
    }

    /// The fields on the way to what the body `&self.a.b` lends.
    fn given_field(&self, id: LocalDefId) -> Option<Vec<usize>> {
        let (thir, body) = self.tr.tcx.thir_body(id).ok()?;
        let mut thir = thir.borrow().clone();
        crate::lifetimes::without_lifetimes(self.tr.tcx, &mut thir);
        let mut fields = Vec::new();
        let mut e = body;
        loop {
            e = match &thir[e].kind {
                ExprKind::Scope { value, .. } | ExprKind::ValueExpr { source: value } => *value,
                ExprKind::Block { block } if thir[*block].stmts.is_empty() => thir[*block].expr?,
                ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } => *arg,
                ExprKind::Field { lhs, name, .. } if thir[*lhs].ty.is_adt() => {
                    fields.push(name.as_usize());
                    *lhs
                }
                ExprKind::VarRef { .. } if !fields.is_empty() => break,
                _ => return None,
            };
        }
        fields.reverse();
        Some(fields)
    }
}
