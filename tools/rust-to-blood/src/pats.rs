//! Patterns: `match`, `if let`, `let else` and `?`.
//!
//! Blood has no range, slice or `@` patterns and cannot bind a mutable
//! reference. The first three become guards. For the last, `match move` takes
//! the value out of its place, and every exit puts it back.
use crate::exprs::{Cx, Var, atom, braces, is_literal, split_tuple};
use crate::host::Dropped;
use crate::regions::tests_inside;
use crate::tr::{R, no, unsuffixed, variant_name};
use rustc_ast::ByRef;
use rustc_hir::HirId;
use rustc_hir::def::CtorKind;
use rustc_middle::thir::{self, ExprId, ExprKind, Pat, PatKind, PatRangeBoundary};
use rustc_middle::ty::consts::ConstExt;
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;
use std::collections::HashSet;

/// The variables that take a reference which the matched value holds, not one to a part of it.
fn stored_refs(pat: &Pat<'_>) -> HashSet<HirId> {
    let mut found = HashSet::new();
    pat.walk_always(|p| {
        if let PatKind::Binding { mode, var, ty, .. } = &p.kind
            && mode.0 == ByRef::No
            && ty.is_ref()
        {
            found.insert(var.0);
        }
    });
    found
}

/// A pattern in Blood: its text, and what else must hold.
#[derive(Default)]
pub struct Tested<'tcx> {
    pub text: String,
    pub conds: Vec<String>,
    /// Bindings in order: variable, Blood name, type, and whether Rust can change it.
    pub binds: Vec<(HirId, String, Ty<'tcx>, bool)>,
}

impl Tested<'_> {
    pub fn names(&self) -> Vec<String> {
        self.binds.iter().map(|b| b.1.clone()).collect()
    }
}

/// What a `match` looks at.
pub enum Subject<'tcx> {
    Value(String),
    /// A place whose value the arms change.
    Mut(String, Ty<'tcx>),
}

pub fn is_mut_ref(t: Ty<'_>) -> bool {
    t.ref_mutability() == Some(ty::Mutability::Mut)
}

fn view_of_box(t: Ty<'_>) -> bool {
    t.is_ref()
        && t.peel_refs()
            .boxed_ty()
            .is_some_and(|of| !of.is_slice() && !of.is_str() && !matches!(of.kind(), ty::Dynamic(..)))
}

pub fn irrefutable(pat: &Pat<'_>) -> bool {
    match &pat.kind {
        PatKind::Wild | PatKind::Binding { subpattern: None, .. } => true,
        PatKind::Leaf { subpatterns } => subpatterns.iter().all(|p| irrefutable(&p.pattern)),
        PatKind::Deref { subpattern, .. } => irrefutable(subpattern),
        PatKind::Array { prefix, slice: None, suffix } if suffix.is_empty() => prefix.iter().all(irrefutable),
        _ => false,
    }
}

fn borrows(pat: &Pat<'_>) -> bool {
    let mut found = false;
    let by_reference = |p: &Pat<'_>| matches!(p.kind, PatKind::Binding { mode, .. } if mode.0 != rustc_hir::ByRef::No);
    pat.walk_always(|p| found |= by_reference(p));
    found
}

pub fn binds(pat: &Pat<'_>) -> bool {
    let mut found = false;
    pat.walk_always(|p| found |= matches!(p.kind, PatKind::Binding { .. }));
    found
}

const TRIED: &str = "alternatives that a guard can choose between";

/// Whether no value matches both patterns.
fn disjoint<'tcx>(a: &Pat<'tcx>, b: &Pat<'tcx>) -> bool {
    match (&a.kind, &b.kind) {
        (PatKind::Deref { subpattern: a, .. }, PatKind::Deref { subpattern: b, .. }) => disjoint(a, b),
        (
            PatKind::Variant { variant_index: i, subpatterns: xs, .. },
            PatKind::Variant { variant_index: j, subpatterns: ys, .. },
        ) if i == j => fields_disjoint(xs, ys),
        (PatKind::Variant { .. }, PatKind::Variant { .. }) => true,
        (PatKind::Leaf { subpatterns: xs }, PatKind::Leaf { subpatterns: ys }) => fields_disjoint(xs, ys),
        (PatKind::Constant { value: a }, PatKind::Constant { value: b }) => a != b,
        _ => false,
    }
}

fn fields_disjoint<'tcx>(xs: &[thir::FieldPat<'tcx>], ys: &[thir::FieldPat<'tcx>]) -> bool {
    xs.iter().any(|x| ys.iter().any(|y| x.field == y.field && disjoint(&x.pattern, &y.pattern)))
}

/// Alternatives that bind and can match the same value. If a guard says no to one, Rust tries the next.
fn tried_again(pat: &Pat<'_>, out: &mut HashSet<Span>) {
    pat.walk_always(|p| {
        if let PatKind::Or { pats } = &p.kind
            && binds(p)
            && pats.iter().enumerate().any(|(i, a)| pats[..i].iter().any(|b| !disjoint(b, a)))
        {
            out.insert(p.span);
        }
    });
}

pub fn deref<'a, 'tcx>(mut pat: &'a Pat<'tcx>, mut t: Ty<'tcx>) -> (&'a Pat<'tcx>, Ty<'tcx>) {
    while let (PatKind::Deref { subpattern, .. }, Some(inner)) = (&pat.kind, t.builtin_deref(true)) {
        (pat, t) = (subpattern, inner);
    }
    (pat, t)
}

/// A scrutinee whose braces would end the header.
fn header(text: &str) -> String {
    if text.contains('{') && !text.starts_with('(') { format!("({text})") } else { text.to_owned() }
}

pub fn arm(pattern: &str, lines: Vec<String>, value: bool) -> String {
    let statement =
        |l: &str| ["return", "break", "continue", "let ", "while ", "for ", "loop "].iter().any(|k| l.starts_with(k));
    if value && lines.len() == 1 && !lines[0].contains('\n') && !statement(&lines[0]) {
        format!("{pattern} => {}", unsuffixed(&lines[0]))
    } else {
        format!("{pattern} => {}", braces(&lines))
    }
}

pub type Arm<'a, 'tcx> = (&'a Pat<'tcx>, Option<ExprId>, ExprId);

impl<'a, 'tcx> Cx<'a, 'tcx> {
    /// Translate a pattern. Its variables become Blood names in `vars`.
    pub fn pattern(&mut self, pat: &Pat<'tcx>, t: Ty<'tcx>) -> R<Tested<'tcx>> {
        let mut out = Tested::default();
        out.text = self.pattern_text(pat, t, &mut out)?;
        for (var, name, ..) in &out.binds {
            self.vars.insert(*var, Var::Text(name.clone()));
        }
        self.note_places(pat);
        Ok(out)
    }

    fn pattern_name(&mut self, var: HirId, name: &str, t: Ty<'tcx>, mutable: bool, out: &mut Tested<'tcx>) -> String {
        if let Some(known) = out.binds.iter().find(|b| b.0 == var) {
            return known.1.clone();
        }
        let shown = self.fresh(name);
        // Blood lends what is in a box for longer than an arm only from variables for
        // a view of the box and one of what is in it.
        // It takes what a function makes of a name in a pattern for a view of that name.
        let again = view_of_box(t) && self.output().is_some_and(|t| self.tr.refers(t))
            || self.keeps_views
                && t.is_ref()
                && matches!(t.peel_refs().kind(), ty::Adt(..))
                && !["Vec", "String"].iter().any(|n| self.tr.adt_is(t.peel_refs(), n))
                && self.tr.is_viewed(t, rustc_span::DUMMY_SP);
        out.binds.push((var, shown.clone(), t, mutable || again));
        shown
    }

    fn pattern_text(&mut self, pat: &Pat<'tcx>, t: Ty<'tcx>, out: &mut Tested<'tcx>) -> R<String> {
        let span = pat.span.source_callsite();
        Ok(match &pat.kind {
            PatKind::Wild => "_".into(),
            PatKind::Binding { var, .. } if self.tr.dyn_signature(self.tr.called_type(t)).is_some() => {
                let Some(clo) = self.function_at(&self.asked) else {
                    return no(span, "a function that is not known here");
                };
                self.vars.insert(var.0, Var::Closure(clo));
                "_".into()
            }
            PatKind::Binding { name, mode, var, ty, subpattern, .. } => {
                let ty = self.mono(*ty);
                if is_mut_ref(ty) && !self.reading && !self.only_read(var.0) {
                    return no(span, "a `&mut` binding here");
                }
                let ty = if is_mut_ref(ty) {
                    let tcx = self.tr.tcx;
                    Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, ty.builtin_deref(true).unwrap())
                } else {
                    ty
                };
                let shown = self.pattern_name(var.0, name.as_str(), ty, mode.1.is_mut(), out);
                self.known_by(&shown);
                if mode.0 == ByRef::No && t.is_ref() && self.tr.is_viewed(ty, span) {
                    self.see_view(&shown);
                }
                if let Some(sub) = subpattern {
                    let conds = self.probe(sub, &shown, t, out)?;
                    out.conds.extend(conds);
                }
                shown
            }
            PatKind::Deref { subpattern, .. } => {
                let Some(inner) = self.behind_pattern(pat, t) else { return no(span, "a box pattern") };
                if let (PatKind::Leaf { .. }, ty::Tuple(_)) = (&subpattern.kind, inner.kind())
                    && !self.tr.is_copy(inner)
                    && binds(subpattern)
                {
                    // Blood does not take a lent tuple apart.
                    return self.guarded(subpattern, inner, out);
                }
                self.pattern_text(subpattern, inner, out)?
            }
            PatKind::Leaf { subpatterns } => match t.kind() {
                ty::Tuple(ts) => {
                    let mut parts = vec!["_".to_owned(); ts.len()];
                    for sub in subpatterns {
                        let i = sub.field.as_usize();
                        parts[i] = self.part_text(&sub.pattern, ts[i], out, &i.to_string())?;
                    }
                    format!("({})", parts.join(", "))
                }
                ty::Adt(def, _) if def.did().is_local() => {
                    let name = self.tr.ty(t, span)?;
                    let mut parts = Vec::new();
                    for sub in subpatterns {
                        let (field, t) = self.field(t, sub.field.as_usize(), span)?;
                        let text = self.part_text(&sub.pattern, t, out, &field)?;
                        if text != "_" {
                            parts.push(if text == field { field } else { format!("{field}: {text}") });
                        }
                    }
                    if parts.len() < def.non_enum_variant().fields.len() {
                        parts.push("..".into());
                    }
                    format!("{name} {{ {} }}", parts.join(", "))
                }
                ty::Adt(..) if self.tr.adt_is(t, "Reverse") => {
                    let Some(sub) = subpatterns.first() else { return Ok("_".into()) };
                    let (field, of) = self.field(t, 0, span)?;
                    format!("std.Reverse {{ {field}: {} }}", self.pattern_text(&sub.pattern, of, out)?)
                }
                _ => return no(span, format!("a pattern for `{t}`")),
            },
            PatKind::Variant { adt_def, args, variant_index, subpatterns } => {
                if let Some(text) = self.open_pattern(t, *variant_index, subpatterns, out, span)? {
                    return Ok(text);
                }
                let around = std::mem::take(&mut self.within);
                let variant = adt_def.variant(*variant_index);
                let args = self.mono(*args);
                let mut parts: Vec<Option<String>> = vec![None; variant.fields.len()];
                let lends = adt_def.did().is_local()
                    && adt_def.is_enum()
                    && self.tr.lent_variant(*adt_def) == Some(*variant_index);
                let whole = self.asked.clone();
                if !self.tr.adt_is(t, "Option") {
                    self.asked.clear();
                }
                for sub in subpatterns {
                    if lends && self.bind_lent_part(&sub.pattern, &whole, t, sub.field.as_usize())? {
                        continue;
                    }
                    let field = &variant.fields[sub.field];
                    let t = self.tr.tcx.normalize_erasing_regions(self.tr.env(), field.ty(self.tr.tcx, args));
                    let text = self.pattern_text(&sub.pattern, t, out)?;
                    if !t.is_ref() && self.tr.has_boxed_once(t) && borrows(&sub.pattern) {
                        return no(span, format!("a pattern that refers to a `{t}`, a cell that Blood would copy"));
                    }
                    parts[sub.field.as_usize()] = Some(text).filter(|t| t != "_");
                }
                self.within = around;
                let name = variant_name(variant);
                match variant.ctor_kind() {
                    Some(CtorKind::Const) => format!(".{name}"),
                    Some(CtorKind::Fn) => {
                        format!(
                            ".{name}({})",
                            parts.into_iter().map(|p| p.unwrap_or("_".into())).collect::<Vec<_>>().join(", ")
                        )
                    }
                    None => {
                        let all = parts.iter().all(Option::is_some);
                        let mut shown: Vec<String> = parts
                            .into_iter()
                            .zip(&variant.fields)
                            .filter_map(|(p, f)| {
                                let field = crate::tr::field_name(f);
                                p.map(|p| if p == field { p } else { format!("{field}: {p}") })
                            })
                            .collect();
                        if !all {
                            shown.push("..".into());
                        }
                        format!(".{name} {{ {} }}", shown.join(", "))
                    }
                }
            }
            PatKind::Constant { value } => {
                let simple = matches!(t.kind(), ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Str)
                    && !self.is_wide(t)
                    || matches!(t.kind(), ty::Ref(_, i, _) if i.is_str());
                if simple {
                    let text = unsuffixed(&self.tr.valtree(*value, span)?);
                    if is_literal(&text) {
                        return Ok(text);
                    }
                }
                self.guarded(pat, t, out)?
            }
            PatKind::Or { .. } if self.tried_again.contains(&pat.span) => return no(span, TRIED),
            PatKind::Or { pats } => {
                let before = (out.conds.len(), out.binds.len());
                let texts = pats.iter().map(|p| self.pattern_text(p, t, out)).collect::<R<Vec<_>>>()?;
                if out.conds.len() == before.0 {
                    return Ok(texts.join(" | "));
                }
                if out.binds.len() != before.1 {
                    return no(span, "alternatives that bind and need a guard");
                }
                out.conds.truncate(before.0);
                self.guarded(pat, t, out)?
            }
            PatKind::Range(range) if range.is_full_range(self.tr.tcx) == Some(true) => "_".into(),
            PatKind::Range(_) | PatKind::Slice { .. } | PatKind::Array { .. } => self.guarded(pat, t, out)?,
            _ => return no(span, "this pattern"),
        })
    }

    /// The same for the value in `text`, of which a function in an `Option` is known.
    fn pattern_for(&mut self, pat: &Pat<'tcx>, t: Ty<'tcx>, text: &str) -> R<Tested<'tcx>> {
        self.asked = text.to_owned();
        self.within = self.asks_within(text);
        let done = self.pattern(pat, t);
        self.asked.clear();
        self.within.clear();
        done
    }

    /// The text for a part of what `asked` names.
    fn part_text(&mut self, pat: &Pat<'tcx>, t: Ty<'tcx>, out: &mut Tested<'tcx>, part: &str) -> R<String> {
        let whole = (self.asked.clone(), self.within.clone());
        for name in [&mut self.asked, &mut self.within] {
            if !name.is_empty() {
                name.push_str(&format!(".{part}"));
            }
        }
        let done = self.pattern_text(pat, t, out);
        (self.asked, self.within) = whole;
        done
    }

    /// The functions in what a pattern is asked about belong to this name.
    fn known_by(&mut self, name: &str) {
        if !self.asked.is_empty() {
            let asked = self.asked.clone();
            self.same_function(&asked, name);
        }
    }

    /// Bind the whole value and test it in the guard.
    fn guarded(&mut self, pat: &Pat<'tcx>, t: Ty<'tcx>, out: &mut Tested<'tcx>) -> R<String> {
        let name = self.fresh(if matches!(t.kind(), ty::Slice(_) | ty::Array(..)) { "items" } else { "n" });
        self.fixed.insert(name.clone());
        let before = out.binds.len();
        self.known_by(&name);
        let conds = self.probe(pat, &name, t, out)?;
        if out.binds[before..]
            .iter()
            .any(|b| !b.1.strip_prefix(&name).is_some_and(|r| !r.starts_with(char::is_alphanumeric)))
        {
            // The arm doesn't see what a test in its guard binds.
            return no(pat.span.source_callsite(), "a binding inside an enum in a slice pattern");
        }
        out.conds.extend(conds);
        Ok(name)
    }

    /// `x is .A(n) | .B(n)`, where nothing else has to be tested.
    fn probe_variants(
        &mut self,
        pats: &[Pat<'tcx>],
        text: &str,
        t: Ty<'tcx>,
        out: &mut Tested<'tcx>,
    ) -> R<Option<String>> {
        let mut inner = Tested { binds: out.binds.clone(), ..Tested::default() };
        let mut shown = Vec::new();
        for pat in pats {
            let (pat, of) = deref(pat, t);
            if !matches!(pat.kind, PatKind::Variant { .. }) {
                return Ok(None);
            }
            let outer = std::mem::replace(&mut self.asked, text.to_owned());
            let around = std::mem::replace(&mut self.within, text.to_owned());
            let made = self.pattern_text(pat, of, &mut inner);
            (self.asked, self.within) = (outer, around);
            shown.push(made?);
        }
        if !inner.conds.is_empty() {
            return Ok(None);
        }
        out.binds = inner.binds;
        Ok(Some(format!("{text} is {}", shown.join(" | "))))
    }

    /// Alternatives that bind different parts: an `Option` of what the first that matches finds.
    fn probe_found(
        &mut self,
        pats: &[Pat<'tcx>],
        text: &str,
        t: Ty<'tcx>,
        out: &mut Tested<'tcx>,
        span: Span,
    ) -> R<String> {
        let mut found: Vec<(HirId, Ty<'tcx>)> = Vec::new();
        let mut arms = Vec::new();
        for p in pats {
            let mut inner = Tested::default();
            let conds = self.probe(p, text, t, &mut inner)?;
            inner.binds.sort_by_key(|b| b.0.local_id);
            if conds.is_empty() || !inner.conds.is_empty() || inner.binds.iter().any(|b| b.3) {
                return no(span, "alternatives that bind and need a guard");
            }
            if found.is_empty() {
                found = inner.binds.iter().map(|b| (b.0, b.2)).collect();
            }
            let texts: Vec<_> = inner.binds.iter().map(|b| b.1.clone()).collect();
            let value = if texts.len() == 1 { texts[0].clone() } else { format!("({})", texts.join(", ")) };
            arms.push((conds.join(" && "), value));
        }
        let shown = found.iter().map(|(_, t)| self.tr.ty(*t, span)).collect::<R<Vec<_>>>()?;
        let shown = if shown.len() == 1 { shown[0].clone() } else { format!("({})", shown.join(", ")) };
        let names: Vec<_> = found.iter().map(|_| self.fresh("found")).collect();
        for ((var, t), name) in found.iter().zip(&names) {
            self.fixed.insert(name.clone());
            out.binds.push((*var, name.clone(), *t, false));
        }
        let name = if names.len() == 1 { names[0].clone() } else { format!("({})", names.join(", ")) };
        let arms: String =
            arms.iter().map(|(cond, value)| format!("if {cond} {{ Option<{shown}>.Some({value}) }} else ")).collect();
        Ok(format!("({arms}{{ Option<{shown}>.None }}) is .Some({name})"))
    }

    /// Conditions under which the place `text` matches. Variables become names of its parts.
    pub fn probe(&mut self, pat: &Pat<'tcx>, text: &str, t: Ty<'tcx>, out: &mut Tested<'tcx>) -> R<Vec<String>> {
        let span = pat.span.source_callsite();
        let mut conds = Vec::new();
        match &pat.kind {
            PatKind::Wild => {}
            PatKind::Binding { var, ty, subpattern, mode, .. } => {
                let ty = self.mono(*ty);
                let moves = !self.tr.is_copy(ty) && !ty.is_ref();
                let text_only = self.tr.adt_is(ty, "String") && self.only_lent(var.0);
                if is_mut_ref(ty) || mode.1.is_mut() || moves && !text_only {
                    return no(span, "this binding inside a slice pattern");
                }
                let by_ref = mode.0 != ByRef::No;
                let copied = (by_ref || self.tr.is_copy(ty)) && self.can_change(text, ty, by_ref);
                out.binds.push((var.0, text.to_owned(), ty, copied));
                if let Some(sub) = subpattern {
                    conds.extend(self.probe(sub, text, t, out)?);
                }
            }
            PatKind::Deref { subpattern, .. } => {
                let Some(inner) = self.behind_pattern(pat, t) else { return no(span, "a box pattern") };
                conds.extend(self.probe(subpattern, text, inner, out)?);
            }
            PatKind::Leaf { subpatterns } => {
                for sub in subpatterns {
                    let (field, t) = self.field(t, sub.field.as_usize(), span)?;
                    conds.extend(self.probe(&sub.pattern, &format!("{text}.{field}"), t, out)?);
                }
            }
            PatKind::Variant { .. } => {
                let mut inner = Tested { binds: std::mem::take(&mut out.binds), ..Tested::default() };
                let outer = std::mem::replace(&mut self.asked, text.to_owned());
                let around = std::mem::replace(&mut self.within, text.to_owned());
                let shown = self.pattern_text(pat, t, &mut inner);
                (self.asked, self.within) = (outer, around);
                let shown = shown?;
                out.binds = inner.binds;
                conds.push(format!("{text} is {shown}"));
                conds.extend(inner.conds);
            }
            PatKind::Constant { value } => {
                let shown = self.tr.valtree(*value, span)?;
                let shown = if shown.ends_with('}') { format!("({shown})") } else { unsuffixed(&shown) };
                conds.push(match shown.as_str() {
                    "true" => text.to_owned(),
                    "false" => format!("!{text}"),
                    _ => format!("{text} == {shown}"),
                });
            }
            PatKind::Range(range) => {
                let end = |cx: &mut Self, tree| -> R<String> {
                    let shown = cx.tr.valtree(ty::Value { ty: range.ty, valtree: tree }, span)?;
                    Ok(if shown.ends_with('}') { format!("({shown})") } else { unsuffixed(&shown) })
                };
                if let PatRangeBoundary::Finite(lo) = range.lo {
                    let lo = end(self, lo)?;
                    // Nothing is below zero.
                    if lo != "0" || matches!(range.ty.kind(), ty::Int(_)) {
                        conds.push(format!("{text} >= {lo}"));
                    }
                }
                if let PatRangeBoundary::Finite(hi) = range.hi {
                    let hi = end(self, hi)?;
                    conds.push(format!(
                        "{text} {} {hi}",
                        if range.end == rustc_hir::RangeEnd::Included { "<=" } else { "<" }
                    ));
                }
            }
            PatKind::Slice { prefix, slice, suffix } | PatKind::Array { prefix, slice, suffix } => {
                let Some(item) = t.builtin_index() else { return no(span, "a slice pattern") };
                let least = prefix.len() + suffix.len();
                let from_end = |cx: &Self, n: usize| match t.kind() {
                    ty::Array(_, len) if let Some(len) = len.try_to_target_usize(cx.tr.tcx) => {
                        (len - n as u64).to_string()
                    }
                    _ => format!("{text}.len() - {n}"),
                };
                if matches!(t.kind(), ty::Slice(_)) {
                    if slice.is_none() {
                        conds.push(format!("{text}.len() == {least}"));
                    } else if least > 0 {
                        conds.push(format!("{text}.len() >= {least}"));
                    }
                }
                for (i, sub) in prefix.iter().enumerate() {
                    conds.extend(self.probe(sub, &format!("{text}[{i}]"), item, out)?);
                }
                if let Some(middle) = slice {
                    let end = if suffix.is_empty() { String::new() } else { from_end(self, suffix.len()) };
                    let shown = if prefix.is_empty() && suffix.is_empty() {
                        text.to_owned()
                    } else {
                        format!("{text}[{}..{end}]", prefix.len())
                    };
                    let whole = Ty::new_slice(self.tr.tcx, item);
                    match t.kind() {
                        ty::Array(_, len)
                            if let Some(len) = len.try_to_target_usize(self.tr.tcx)
                                && len <= 64 =>
                        {
                            let items: Vec<_> = (prefix.len() as u64..len - suffix.len() as u64)
                                .map(|i| format!("{text}[{i}]"))
                                .collect();
                            let whole = Ty::new_array(self.tr.tcx, item, items.len() as u64);
                            conds.extend(self.probe(middle, &format!("[{}]", items.join(", ")), whole, out)?);
                        }
                        _ => conds.extend(self.probe(middle, &shown, whole, out)?),
                    }
                }
                for (i, sub) in suffix.iter().enumerate() {
                    conds.extend(self.probe(
                        sub,
                        &format!("{text}[{}]", from_end(self, suffix.len() - i)),
                        item,
                        out,
                    )?);
                }
            }
            PatKind::Or { .. } if self.tried_again.contains(&pat.span) => return no(span, TRIED),
            PatKind::Or { pats } if binds(pat) => {
                conds.push(match self.probe_variants(pats, text, t, out)? {
                    Some(cond) => cond,
                    None => self.probe_found(pats, text, t, out, span)?,
                });
            }
            PatKind::Or { pats } => {
                let mut any = Vec::new();
                for p in pats {
                    let before = out.binds.len();
                    let part = self.probe(p, text, t, out)?;
                    if out.binds.len() != before {
                        return no(span, "alternatives that bind and need a guard");
                    }
                    any.push(match part.len() {
                        0 => return Ok(Vec::new()),
                        1 => part[0].clone(),
                        _ => format!("({})", part.join(" && ")),
                    });
                }
                conds.push(format!("({})", any.join(" || ")));
            }
            _ => return no(span, "this pattern"),
        }
        Ok(conds)
    }

    /// What a pattern behind a reference is matched with. The place may be behind it already.
    fn behind_pattern(&self, pat: &Pat<'tcx>, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
        let seen = self.mono(pat.ty);
        t.builtin_deref(true).or_else(|| (seen.is_ref() && seen.builtin_deref(true) == Some(t)).then_some(t))
    }

    /// Whether matching this binds `&mut` into a value that has to be taken out.
    pub fn subject_is_mut(&self, pat: &Pat<'tcx>, scrutinee: ExprId) -> bool {
        // A function in it is only called.
        let of = self.et(scrutinee).peel_refs();
        let calls = !self.tr.function_places(of).is_empty() && self.tr.all_beside(of);
        !self.reading
            && !calls
            && !self.reads_lent_variant(pat, self.et(scrutinee))
            && (is_mut_ref(self.et(scrutinee)) && !self.reads_parts(pat) || self.lends_mut(pat))
    }

    /// Whether a condition needs the form of `match` that `if_let` writes.
    pub fn takes_out(&self, cond: ExprId) -> bool {
        match &self.thir[self.peel(cond)].kind {
            ExprKind::LogicalOp { lhs, rhs, .. } => self.takes_out(*lhs) || self.takes_out(*rhs),
            ExprKind::Let { expr, pat } => {
                self.nested_lookup(pat, *expr)
                    || self.subject_is_mut(pat, *expr)
                        && !self.is_mut_lookup(*expr)
                        && !self.is_local_lookup(*expr)
                        && !irrefutable(deref(pat, self.et(*expr)).0)
                    || self.moves(pat) && (self.is_place(self.peel(*expr)) || self.drops && self.takes_dropped(pat))
            }
            _ => false,
        }
    }

    fn subject(&mut self, scrutinee: ExprId, mutable: bool, moves: bool) -> R<Subject<'tcx>> {
        let t = self.et(scrutinee);
        if mutable {
            let (place, inner) = self.mut_subject(scrutinee)?;
            let place = self.settled_place(&place)?;
            return Ok(Subject::Mut(place, inner));
        }
        let text = if moves { self.val(scrutinee)? } else { self.place(scrutinee)? };
        let _ = t;
        Ok(Subject::Value(text))
    }

    /// The place behind a `&mut E`, an `Option<&mut T>` made from one, or a place itself.
    pub fn mut_subject(&mut self, e: ExprId) -> R<(String, Ty<'tcx>)> {
        let t = self.et(e);
        if is_mut_ref(t) {
            return Ok((self.mut_place(e)?, t.builtin_deref(true).unwrap()));
        }
        if let Some(arg) = self.as_mut_arg(e) {
            let inner = self.et(arg).peel_refs();
            return Ok((self.mut_place(arg)?, inner));
        }
        if !self.is_place(self.peel(e)) {
            return no(self.span(e), "a `&mut` inside a temporary");
        }
        if t.walk().any(|a| a.as_type().is_some_and(is_mut_ref)) {
            return no(self.span(e), format!("matching on `{t}`"));
        }
        Ok((self.place(e)?, t))
    }

    /// An arm of a `match` that changes its subject: pattern, the statement that
    /// puts the value back, and the statements that make names changeable.
    pub fn taking(
        &mut self,
        pat: &Pat<'tcx>,
        place: &str,
        t: Ty<'tcx>,
    ) -> R<(String, Vec<String>, String, Vec<String>, bool)> {
        let mut pat = pat;
        // The place is already behind the reference.
        while let (PatKind::Deref { subpattern, .. }, false) = (&pat.kind, t.is_ref()) {
            pat = subpattern;
        }
        let (pat, t) = deref(pat, t);
        let copy = self.tr.is_copy(t);
        let beside = self.tr.holds_view(t) && self.in_param(place);
        let mut changed = false;
        let mut conds = Vec::new();
        let mut lets = Vec::new();
        let (text, back) = self.rebuild(pat, t, copy, &mut conds, &mut lets, &mut changed)?;
        if changed && beside && place.contains('.') {
            // Blood neither takes them out of what is lent nor changes them there.
            return no(pat.span.source_callsite(), "changing a value with views in it that is a part of another one");
        }
        let item = place.strip_suffix(']').and_then(|p| p.rsplit_once('['));
        if let Some((list, i)) = item.filter(|_| copy && self.tr.refers(t)) {
            // Blood takes the views in the old item for views of its place, unless a function changes it.
            return Ok((text, conds, format!("std.slice.fill(mut {list}[{i}..{i} + 1], {back})"), lets, changed));
        }
        Ok((text, conds, format!("{place} = {back}"), lets, changed))
    }

    /// What a pattern inside another one finds is only a view in Blood, also in a `match move`. So an
    /// `Option` there gets a name, is tested in the guard, and is opened in the arm.
    fn rebuild_part(
        &mut self,
        pat: &Pat<'tcx>,
        t: Ty<'tcx>,
        copy: bool,
        conds: &mut Vec<String>,
        lets: &mut Vec<String>,
        changed: &mut bool,
    ) -> R<(String, String)> {
        let (inner, of) = deref(pat, t);
        let PatKind::Variant { variant_index, subpatterns, .. } = &inner.kind else {
            return self.rebuild(pat, t, copy, conds, lets, changed);
        };
        let [sub] = &subpatterns[..] else { return self.rebuild(pat, t, copy, conds, lets, changed) };
        if copy || !self.tr.adt_is(of, "Option") || !matches!(sub.pattern.kind, PatKind::Binding { .. }) {
            return self.rebuild(pat, t, copy, conds, lets, changed);
        }
        let whole = self.fresh("whole");
        let at = lets.len();
        let mut tests = Vec::new();
        let item = crate::models::generic_first(of);
        let (name, back) = self.rebuild(&sub.pattern, item, copy, &mut tests, lets, changed)?;
        if !tests.is_empty() {
            return no(pat.span.source_callsite(), "a test inside an `Option` beside a `&mut` binding");
        }
        let shown = self.tr.ty(item, pat.span.source_callsite())?;
        lets.insert(at, format!("let {name}: {shown} = rs.taken(move {whole})"));
        conds.push(format!("{whole} is .Some(_)"));
        let back = self.tr.construct(of, *variant_index, vec![(sub.field.as_usize(), back)], pat.span)?;
        Ok((whole, back))
    }

    fn rebuild(
        &mut self,
        pat: &Pat<'tcx>,
        t: Ty<'tcx>,
        copy: bool,
        conds: &mut Vec<String>,
        lets: &mut Vec<String>,
        changed: &mut bool,
    ) -> R<(String, String)> {
        let span = pat.span.source_callsite();
        let (pat, t) = deref(pat, t);
        let given = |cx: &Self, name: &str| if cx.tr.is_copy(t) { name.to_owned() } else { format!("move {name}") };
        match &pat.kind {
            PatKind::Wild => {
                let name = self.fresh("rest");
                let back = given(self, &name);
                Ok((name, back))
            }
            PatKind::Binding { name, mode, var, ty, subpattern, .. }
                if !subpattern.as_ref().is_some_and(|sub| binds(sub)) =>
            {
                let ty = self.mono(*ty);
                let shown = self.fresh(name.as_str());
                if let Some(sub) = subpattern {
                    let mut out = Tested::default();
                    conds.extend(self.probe(sub, &shown, t, &mut out)?);
                }
                let by_mut = matches!(mode.0, ByRef::Yes(_, ty::Mutability::Mut)) || is_mut_ref(ty);
                if !by_mut && !self.tr.is_copy(ty) {
                    return no(span, "an owned or shared binding beside a `&mut` one");
                }
                if by_mut {
                    *changed = true;
                }
                if (by_mut || mode.1.is_mut()) && (copy || !by_mut) {
                    let local = self.fresh(name.as_str());
                    lets.push(format!("let {local} = {shown}"));
                    self.vars.insert(var.0, Var::Text(local.clone()));
                    self.note_places(pat);
                    let back = if by_mut { given(self, &local) } else { given(self, &shown) };
                    return Ok((shown, back));
                }
                self.vars.insert(var.0, Var::Text(shown.clone()));
                self.note_places(pat);
                let back = given(self, &shown);
                Ok((shown, back))
            }
            PatKind::Leaf { subpatterns } if matches!(t.kind(), ty::Tuple(_)) => {
                let ty::Tuple(ts) = t.kind() else { unreachable!() };
                let mut parts = Vec::new();
                for (i, t) in ts.iter().enumerate() {
                    let made = match subpatterns.iter().find(|s| s.field.as_usize() == i) {
                        Some(sub) => self.rebuild_part(&sub.pattern, t, copy, conds, lets, changed)?,
                        None => {
                            let name = self.fresh("rest");
                            let back = self.passed(&name, t);
                            (name, back)
                        }
                    };
                    parts.push(made);
                }
                let (texts, backs): (Vec<_>, Vec<_>) = parts.into_iter().unzip();
                Ok((format!("({})", texts.join(", ")), format!("({})", backs.join(", "))))
            }
            PatKind::Variant { adt_def, args, variant_index, subpatterns } => {
                let variant = adt_def.variant(*variant_index);
                let args = self.mono(*args);
                let mut texts = Vec::new();
                let mut backs = Vec::new();
                for (i, field) in variant.fields.iter_enumerated() {
                    let t = self.tr.tcx.normalize_erasing_regions(self.tr.env(), field.ty(self.tr.tcx, args));
                    let (text, back) = match subpatterns.iter().find(|s| s.field == i) {
                        Some(sub) => self.rebuild_part(&sub.pattern, t, copy, conds, lets, changed)?,
                        None => {
                            let name = self.fresh("rest");
                            let back = self.passed(&name, t);
                            (name, back)
                        }
                    };
                    texts.push(match variant.ctor_kind() {
                        None => format!("{}: {text}", crate::tr::field_name(field)),
                        _ => text,
                    });
                    backs.push((i.as_usize(), back));
                }
                let name = variant_name(variant);
                let text = match variant.ctor_kind() {
                    Some(CtorKind::Const) => format!(".{name}"),
                    Some(CtorKind::Fn) => format!(".{name}({})", texts.join(", ")),
                    None => format!(".{name} {{ {} }}", texts.join(", ")),
                };
                let back = self.tr.construct(t, *variant_index, backs, span)?;
                Ok((text, back))
            }
            PatKind::Or { pats } if !binds(pat) => {
                let name = self.fresh("rest");
                let mut any = Vec::new();
                for p in pats {
                    let mut p = p;
                    // The place is already behind the reference.
                    while let (PatKind::Deref { subpattern, .. }, false) = (&p.kind, t.is_ref()) {
                        p = subpattern;
                    }
                    let mut part = self.probe(p, &name, t, &mut Tested::default())?;
                    any.push(if part.len() == 1 { part.remove(0) } else { format!("({})", part.join(" && ")) });
                }
                if !any.iter().any(|part| part == "()") {
                    conds.push(format!("({})", any.join(" || ")));
                }
                let back = given(self, &name);
                Ok((name, back))
            }
            PatKind::Constant { .. } | PatKind::Range(_) => {
                let name = self.fresh("n");
                let mut out = Tested::default();
                conds.extend(self.probe(pat, &name, t, &mut out)?);
                let back = given(self, &name);
                Ok((name, back))
            }
            _ => no(span, "this pattern beside a `&mut` binding"),
        }
    }

    /// The lines of an arm that took its subject out.
    pub fn taken_arm(
        &mut self,
        back: String,
        lets: Vec<String>,
        changed: bool,
        value: bool,
        shown: Option<String>,
        f: impl FnOnce(&mut Self) -> R<Vec<String>>,
    ) -> R<Vec<String>> {
        let mut lines = lets;
        if !changed {
            // Nothing refers to the parts, so the place is whole again at once.
            lines.push(back);
            lines.extend(f(self)?);
            return Ok(lines);
        }
        self.refills.push((self.loops.len(), back.clone()));
        let outer = self.arm_taken.replace((self.refills.len() - 1, self.nest.len() + 1));
        let outer_next = self.arm_next.take();
        let body = f(self);
        self.arm_taken = outer;
        if let Some((next, of)) = std::mem::replace(&mut self.arm_next, outer_next) {
            lines.push(format!("let {next}: Option<{of}> = .None"));
        }
        // The arm may have given the place another value.
        let back = self.refills.pop().unwrap().1;
        lines.extend(body?);
        let last = lines.last().and_then(|l| l.lines().last()).unwrap_or("").to_owned();
        if ["return", "break", "continue"].iter().any(|k| last.starts_with(k)) {
            return Ok(lines);
        }
        if value {
            let result = lines.pop().unwrap();
            if back.is_empty() {
                lines.push(result);
            } else if is_literal(&result) {
                lines.push(back);
                lines.push(result);
            } else {
                let name = self.fresh("result");
                // Blood takes the type of a bare variant from the variable.
                let bare = |line: &str| line.trim_start().starts_with('.');
                let shown = shown.filter(|_| result.lines().any(bare)).map_or(String::new(), |t| format!(": {t}"));
                lines.push(format!("let {name}{shown} = {result}"));
                lines.push(back);
                lines.push(format!("move {name}"));
            }
        } else if !back.is_empty() {
            lines.push(back);
        }
        Ok(lines)
    }

    /// An arm that assigns to what its pattern took apart, which nothing refers to any more.
    /// If only some ways through the arm do so, the variable for the new value.
    pub fn end_taken(&mut self, lhs: ExprId) -> R<Option<String>> {
        let Some((at, nest)) = self.arm_taken.filter(|a| a.1 <= self.nest.len()) else { return Ok(None) };
        let (lines, place) = self.buffer(|cx| {
            let taken = std::mem::take(&mut cx.refills[at].1);
            let open = cx.refills.len();
            let place = cx.place(lhs);
            cx.refills.truncate(open);
            cx.refills[at].1 = taken;
            place
        })?;
        let (depth, back) = &self.refills[at];
        let Some(old) = back.strip_prefix(&format!("{place} = ")).filter(|_| lines.is_empty()) else {
            return Ok(None);
        };
        if nest == self.nest.len() {
            self.refills[at].1.clear();
            return Ok(None);
        }
        let t = self.et(lhs);
        if *depth != self.loops.len() || self.drops && self.tr.dropped(t) != Dropped::Never || self.tr.holds_view(t) {
            return Ok(None);
        }
        if let Some((next, _)) = &self.arm_next {
            return Ok(Some(next.clone()));
        }
        let old = old.to_owned();
        let shown = self.tr.ty(t, self.span(lhs))?;
        let next = self.fresh("next");
        self.refills[at].1 = format!("{place} = match move {next} {{\n.Some(given) => given\n.None => {old}\n}}");
        self.arm_next = Some((next.clone(), shown));
        Ok(Some(next))
    }

    /// `match` and what rustc turns into it.
    /// Whether a guard has an `if let` with names. Blood knows them in the guard only.
    fn guard_binds(&self, e: ExprId) -> bool {
        match &self.thir[self.peel(e)].kind {
            ExprKind::Let { pat, .. } => binds(pat),
            ExprKind::LogicalOp { lhs, rhs, .. } => self.guard_binds(*lhs) || self.guard_binds(*rhs),
            _ => false,
        }
    }

    pub fn match_(&mut self, e: ExprId, discard: bool) -> R<String> {
        let span = self.span(e);
        let thir = self.thir.clone();
        let ExprKind::Match { scrutinee, arms, match_source, .. } = &thir[e].kind else { return no(span, "match") };
        let scrutinee = *scrutinee;
        for &a in arms.iter().filter(|&&a| thir[a].guard.is_some()) {
            tried_again(&thir[a].pattern, &mut self.tried_again);
        }
        match match_source {
            rustc_hir::MatchSource::TryDesugar(_) => {
                let text = self.question(scrutinee, discard, span)?;
                let ExprKind::Call { args, .. } = &thir[self.peel(scrutinee)].kind else { return Ok(text) };
                let found = self.et(args[0]);
                // A `&Vec` becomes a slice within the `?`.
                let list = found.is_adt()
                    && self.et(e).peel_refs().is_slice()
                    && matches!(crate::models::generic_first(found).kind(), ty::Ref(_, of, _) if self.tr.adt_is(*of, "Vec"));
                return Ok(if list && text.ends_with('?') { format!("{text}[..]") } else { text });
            }
            rustc_hir::MatchSource::ForLoopDesugar => return self.for_loop(e).map(|()| String::new()),
            _ => {}
        }
        if let Some(text) = self.match_caught(e, discard)? {
            return Ok(text);
        }
        self.match_arms(e, scrutinee, arms, false, discard)
    }

    /// `partly` if other arms come before these.
    pub fn match_arms(
        &mut self,
        e: ExprId,
        scrutinee: ExprId,
        arms: &[thir::ArmId],
        partly: bool,
        discard: bool,
    ) -> R<String> {
        let span = self.span(e);
        let thir = self.thir.clone();
        let t = self.et(scrutinee);
        if arms.is_empty() {
            return no(span, "a `match` without arms");
        }
        if self.tr.holds_pipe(t) {
            if arms.iter().any(|&a| thir[a].guard.is_some()) {
                return no(span, "a guard for an iterator inside a value");
            }
            let arms: Vec<_> = arms.iter().map(|&a| (Some(&*thir[a].pattern), Some(thir[a].body))).collect();
            return self.choose_carried(scrutinee, &arms, self.et(e), discard, span).map(Option::unwrap_or_default);
        }
        if t.is_never() {
            self.discard(scrutinee)?;
            return Ok(self.panic("\"unreachable\""));
        }
        if self.is_entry(scrutinee) {
            let arms: Vec<_> =
                arms.iter().map(|&a| (Some(&*thir[a].pattern), thir[a].guard, Some(thir[a].body))).collect();
            return self.match_entry(scrutinee, &arms, discard, span);
        }
        let value = !discard;
        let first = &thir[arms[0]];
        if arms.len() == 1 && first.guard.is_none() && irrefutable(&first.pattern) {
            self.bind_expr(&first.pattern, scrutinee)?;
            if discard {
                self.discard(first.body)?;
                return Ok(String::new());
            }
            return self.val(first.body);
        }
        if self.is_mut_lookup(scrutinee) || self.is_local_lookup(scrutinee) {
            let arms: Vec<_> = arms.iter().map(|&a| (&*thir[a].pattern, thir[a].guard, thir[a].body)).collect();
            return self.match_lookup(scrutinee, &arms, discard, e);
        }
        let mutable = arms.iter().any(|&a| self.subject_is_mut(&thir[a].pattern, scrutinee));
        // A `&mut` that no arm keeps is only read.
        let mutable = mutable && (!is_mut_ref(t) || arms.iter().any(|&a| self.lends_mut(&thir[a].pattern)));
        let moves = arms.iter().any(|&a| self.moves(&thir[a].pattern));
        let dropped = self.drops && moves && arms.iter().any(|&a| self.takes_dropped(&thir[a].pattern));
        if !mutable && !dropped && self.wants_steps(scrutinee, arms, moves) {
            return self.stepped_match(e, scrutinee, arms, moves, discard);
        }
        let subject = if !mutable && is_mut_ref(t) {
            Subject::Value(self.mut_place(scrutinee)?)
        } else {
            match self.subject(scrutinee, mutable, moves)? {
                Subject::Value(text) => {
                    let text = self.static_parts(text, scrutinee, arms.iter().map(|&a| &*thir[a].pattern));
                    // Blood takes a guard with a call only for a view.
                    let text = if mutable || moves { text } else { self.last_use(scrutinee, text) };
                    let inner = text.trim_start_matches('(').starts_with("match ") && self.tr.holds_view(t);
                    let text =
                        if crate::models::bare_choice(&text) || inner && !mutable && (!moves || self.tr.is_copy(t)) {
                            // Blood knows the type of such arms only from a variable.
                            let shown = self.tr.ty(t, span)?;
                            self.temp("found", &shown, &text)
                        } else if t.is_ref() || !text.contains('\n') || !text.contains("(.None, ") {
                            text
                        } else {
                            // So it does that of a `None` in a tuple.
                            let shown = self.tr.ty(t, span)?;
                            let name = self.temp("found", &shown, &text);
                            if moves && !self.tr.is_copy(t) { format!("move {name}") } else { name }
                        };
                    let found = !moves && self.finds_parts(t, self.et(e), arms.iter().map(|&a| &*thir[a].pattern));
                    let text = if found && !crate::exprs::is_name(&text) {
                        let shown = self.tr.ty(t.peel_refs(), span)?;
                        self.temp("found", &format!("view {shown}"), &text)
                    } else {
                        self.enum_seen(text, t, self.et(e), arms, span)?
                    };
                    let list = t.is_ref() && t.peel_refs().is_slice() && self.is_path(&text) && text.contains('.');
                    let guards = arms.iter().any(|&a| thir[a].guard.is_some() && binds(&thir[a].pattern));
                    // An owned text would give an arm no view.
                    let owned = self.et(scrutinee).is_ref()
                        && self.et(scrutinee).peel_refs().is_str()
                        && self.is_path(&text)
                        && !self.is_view(&text);
                    Subject::Value(match () {
                        () if owned && !list && arms.iter().any(|&a| binds(&thir[a].pattern)) => {
                            self.temp("text", "view str", &text)
                        }
                        () if list && guards => format!("{text}[..]"),
                        () => text,
                    })
                }
                changed => changed,
            }
        };
        if let (Subject::Value(_), false) = (&subject, self.effects(scrutinee))
            && arms
                .iter()
                .any(|&a| thir[a].guard.is_some_and(|g| self.calls_in(g) || self.narrows(g) || self.guard_binds(g)))
        {
            let arms: Vec<_> = arms.iter().map(|&a| (&*thir[a].pattern, thir[a].guard, thir[a].body)).collect();
            let of = self.et(e);
            let shown = if discard || of.is_never() { "()".to_owned() } else { self.tr.ty(of, span)? };
            return self.chain(scrutinee, &arms, discard, &shown, span);
        }
        if let Subject::Value(text) = &subject
            && self.tr.is_copy(t)
            && !self.tr.refers(t)
            && arms.iter().any(|&a| thir[a].guard.is_some_and(|g| self.asks_given(g)))
        {
            let of = self.tr.ty(t, span)?;
            let name = self.temp("of", &of, text);
            let arms: Vec<_> = arms.iter().map(|&a| (&*thir[a].pattern, thir[a].guard, thir[a].body)).collect();
            let of = self.et(e);
            let shown = if discard || of.is_never() { "()".to_owned() } else { self.tr.ty(of, span)? };
            let known = (self.thir.clone(), self.peel(scrutinee), name);
            let outer = self.subject.replace(known);
            let done = self.chain(scrutinee, &arms, discard, &shown, span);
            self.subject = outer;
            return done;
        }
        let split = if moves && !mutable && self.guard_nests(arms) {
            None
        } else if moves && !mutable {
            self.split_arms(scrutinee, arms)?
        } else {
            None
        };
        let (arms, tail) = split.as_ref().map_or((arms, None), |(head, tail)| (head.as_slice(), Some(tail)));
        // Alternatives that need a guard and bind get an arm each.
        let mut list: Vec<(&Pat<'tcx>, &thir::Arm<'tcx>)> = Vec::new();
        for &a in arms {
            let arm = &thir[a];
            match &arm.pattern.kind {
                PatKind::Or { pats } if binds(&arm.pattern) => list.extend(pats.iter().map(|p| (p, arm))),
                _ => list.push((&arm.pattern, arm)),
            }
        }
        let asks = match list.as_slice() {
            [.., (_, a), _] => a.guard.is_some_and(|g| self.asks_beside(g)),
            _ => false,
        };
        let nested = if (moves || asks) && !dropped && tail.is_none() { self.nested_last(&list) } else { None };
        let mut count = list.len();
        let mut texts = Vec::new();
        // Blood cannot leave a value whole in one arm and take it apart in the next.
        let mut nested_text = None;
        if let (Some(sub), Subject::Value(text)) = (nested, &subject) {
            let ((_, last), (pat, a)) = (list.pop().unwrap(), list.pop().unwrap());
            count = list.len() + 1;
            let vars = self.vars.clone();
            let (pat, t) = deref(pat, t);
            let tested = self.pattern_for(pat, t, text)?;
            let guard = self.guard(a.guard.unwrap())?;
            let mut yes = self.changeable(&tested.binds, a.span)?;
            yes.extend(self.body(a.body, discard)?);
            self.vars = vars.clone();
            let mut no_ = Vec::new();
            if let (Some(sub), Some((_, name, of, _))) = (sub, tested.binds.first()) {
                let (name, of) = (name.clone(), *of);
                no_ = self.buffer(|cx| cx.bind(sub, &name, of))?.0;
            }
            no_.extend(self.body(last.body, discard)?);
            self.vars = vars;
            let text = format!("if {guard} {} else {}", braces(&yes), braces(&no_));
            nested_text = Some(arm(&tested.text, vec![text], value));
        }
        let (mut guarded, mut opens, mut opened) = (false, false, false);
        let mut of_checked_text = false;
        let deep = list.iter().any(|(pat, _)| tests_inside(pat));
        let mut paired = false;
        for (i, &(pat, a)) in list.iter().enumerate() {
            if std::mem::take(&mut paired) {
                continue;
            }
            let last = i + 1 == count && a.guard.is_none() && tail.is_none();
            let vars = self.vars.clone();
            let (mut text, mut conds, lines);
            match &subject {
                Subject::Value(whole) => {
                    let (pat, t) = deref(pat, t);
                    let mut tested = self.pattern_for(pat, t, whole)?;
                    let parts = if a.guard.is_none() {
                        self.found_by_function(pat, t, self.et(e), whole, &mut tested, a.span)?
                    } else {
                        Vec::new()
                    };
                    let mut whole =
                        if a.guard.is_none() && deep { self.in_parts(&mut tested, a.span)? } else { Vec::new() };
                    whole.extend(parts);
                    (text, conds) = (tested.text, tested.conds);
                    if last {
                        // Rust has shown that whatever comes here matches.
                        conds.clear();
                        if (guarded || partly) && tested.binds.is_empty() {
                            text = "_".into();
                        }
                    }
                    if let Some(guard) = a.guard {
                        conds.push(self.guard(guard)?);
                    }
                    let starts = self.changeable(&tested.binds, a.span)?;
                    opens |= tested.binds.iter().any(|b| b.1.contains('('));
                    self.given_found(&tested.binds);
                    let mut all = whole;
                    all.extend(starts);
                    all.extend(self.body(a.body, discard)?);
                    lines = all;
                }
                Subject::Mut(place, t) => {
                    let (shown, c, back, lets, changed) = self.taking(pat, place, *t)?;
                    (text, conds) = (shown, c);
                    let pair = self.guarded_pair(&list, i).filter(|_| lets.is_empty() && conds.is_empty());
                    if last {
                        conds.clear();
                    }
                    if let Some(guard) = a.guard {
                        if !lets.is_empty() {
                            return no(a.span, "a guard beside a `&mut` binding");
                        }
                        conds.push(self.guard(guard)?);
                    }
                    let of = self.et(a.body);
                    let shown = if value && !of.is_never() { Some(self.tr.ty(of, span)?) } else { None };
                    let other = back.clone();
                    let yes = self.taken_arm(back, lets, changed, value, shown, |cx| cx.body(a.body, discard))?;
                    if let Some(names) = pair {
                        paired = true;
                        for (from, to) in names {
                            let var = self.vars[&from].clone();
                            self.vars.insert(to, var);
                        }
                        let (_, next) = list[i + 1];
                        let of = self.et(next.body);
                        let shown = if value && !of.is_never() { Some(self.tr.ty(of, span)?) } else { None };
                        let rest =
                            self.taken_arm(other, Vec::new(), changed, value, shown, |cx| cx.body(next.body, discard))?;
                        lines = vec![format!("if {} {} else {}", conds.join(" && "), braces(&yes), braces(&rest))];
                        conds.clear();
                    } else {
                        lines = yes;
                    }
                }
            }
            self.vars = vars;
            let mut lines = lines;
            if value {
                self.say_slice(&mut lines, a.body);
                let checked = ["rs.text_view(checked", "match rs.utf8_view(checked"];
                if let Some(last) = lines.last().filter(|l| checked.iter().any(|c| l.starts_with(c))).cloned() {
                    self.checked_before(&mut lines, &last);
                }
                // The text that a checked one holds, or a panic.
                let of_checked = |l: &&String| l.starts_with("match rs.utf8_view(checked");
                if self.et(a.body).is_ref()
                    && let Some(last) = lines.last().filter(of_checked).cloned()
                {
                    of_checked_text = self.et(e).peel_refs().is_str();
                    self.checked_before(&mut lines, &last);
                    *lines.last_mut().unwrap() = last.replacen(".Ok(v) => v.clone()", ".Ok(v) => v", 1);
                }
            }
            guarded |= !conds.is_empty();
            opened |= conds.iter().any(|c| c.starts_with("whole") && c.ends_with(" is .Some(_)"));
            let shown = if conds.is_empty() { text } else { format!("{text} if {}", conds.join(" && ")) };
            texts.push(arm(&shown, lines, value));
        }
        texts.extend(nested_text);
        let last = arms.last().map(|&a| &thir[a]);
        if (partly || opened)
            && tail.is_none()
            && last.is_some_and(|a| a.guard.is_none() && (opened || binds(&a.pattern)) && !irrefutable(&a.pattern))
        {
            let of = self.et(e);
            let shown = if discard || of.is_never() { "()".to_owned() } else { self.tr.ty(of, span)? };
            let never = format!("rs.panic<{shown}>(\"unreachable\")");
            texts.push(match &subject {
                Subject::Mut(place, _) if opened => {
                    let rest = self.fresh("rest");
                    arm(&rest, vec![format!("{place} = move {rest}"), never], value)
                }
                _ => format!("_ => {never}"),
            });
        }
        if let Some(tail) = tail {
            texts.push(self.left_arm(&subject, (e, scrutinee), tail, discard)?);
        }
        let head = match &subject {
            Subject::Value(text) => header(text),
            Subject::Mut(place, t) => self.taken_whole(place, *t, span)?,
        };
        let text = format!("match {head} {{\n{}\n}}", texts.join("\n"));
        // Blood knows the type of a bare variant beside such arms only from a variable.
        if opens && value && texts.iter().any(|t| t.contains("=> .")) {
            let shown = self.tr.ty(self.et(e), span)?;
            let name = self.temp("found", &shown, &text);
            return Ok(if self.tr.is_copy(self.et(e)) { name } else { self.passed(&name, self.et(e)) });
        }
        // The other arms may give texts that are lent, which only a type makes views of.
        Ok(if of_checked_text { self.temp("found", "view str", &text) } else { text })
    }

    /// See `nested_last`.
    fn guard_nests(&self, arms: &[thir::ArmId]) -> bool {
        let list: Vec<_> = arms.iter().map(|&a| (&*self.thir[a].pattern, &self.thir[a])).collect();
        self.nested_last(&list).is_some()
    }

    /// Whether the last arm is what a guarded arm before it leaves: the same variant, whose
    /// pattern is returned, or `_` for that variant alone.
    fn nested_last<'p>(&self, list: &[(&'p Pat<'tcx>, &thir::Arm<'tcx>)]) -> Option<Option<&'p Pat<'tcx>>> {
        let [before @ .., (pat, guarded), (last, other)] = list else { return None };
        let variant = |p: &'p Pat<'tcx>| match &p.kind {
            PatKind::Variant { adt_def, variant_index, subpatterns, .. } => {
                Some((*adt_def, *variant_index, subpatterns))
            }
            _ => None,
        };
        let (def, index, parts) = variant(pat)?;
        let bound = match parts.as_slice() {
            [part] => matches!(part.pattern.kind, PatKind::Binding { subpattern: None, .. }),
            parts => parts.is_empty(),
        };
        if guarded.guard.is_none() || other.guard.is_some() || !bound {
            return None;
        }
        // Every other variant is dealt with before.
        let whole = |i| {
            before.iter().any(|(p, a)| {
                a.guard.is_none()
                    && variant(p).is_some_and(|(_, at, parts)| at == i && parts.iter().all(|s| irrefutable(&s.pattern)))
            })
        };
        if !def.variants().indices().all(|i| i == index || whole(i)) {
            return None;
        }
        if matches!(last.kind, PatKind::Wild) {
            return Some(None);
        }
        let (_, at, parts) = variant(last)?;
        match parts.as_slice() {
            [only] if at == index && irrefutable(&only.pattern) => Some(Some(&only.pattern)),
            [] if at == index => Some(None),
            _ => None,
        }
    }

    /// Whether an expression calls something that is given a function, which no guard in Blood may.
    fn asks_beside(&self, e: ExprId) -> bool {
        let given = |&a: &ExprId| !self.tr.function_places(self.et(a)).is_empty();
        match &self.thir[self.peel(e)].kind {
            ExprKind::Call { args, .. } => args.iter().any(given),
            ExprKind::LogicalOp { lhs, rhs, .. } | ExprKind::Binary { lhs, rhs, .. } => {
                self.asks_beside(*lhs) || self.asks_beside(*rhs)
            }
            ExprKind::Unary { arg, .. } => self.asks_beside(*arg),
            _ => false,
        }
    }

    /// Whether an expression calls a closure that was given, which may do anything.
    fn asks_given(&self, e: ExprId) -> bool {
        match &self.thir[self.peel(e)].kind {
            ExprKind::Call { fun, .. } => matches!(self.et(*fun).kind(), ty::FnDef(def, _)
                if self.tr.tcx.trait_of_assoc(*def).is_some_and(|t| self.tr.tcx.is_fn_trait(t))),
            ExprKind::LogicalOp { lhs, rhs, .. } | ExprKind::Binary { lhs, rhs, .. } => {
                self.asks_given(*lhs) || self.asks_given(*rhs)
            }
            ExprKind::Unary { arg, .. } => self.asks_given(*arg),
            _ => false,
        }
    }

    /// Whether an expression calls a function. Blood takes no such guard.
    pub fn calls_in(&self, e: ExprId) -> bool {
        match &self.thir[self.peel(e)].kind {
            ExprKind::Call { .. } => true,
            ExprKind::LogicalOp { lhs, rhs, .. } | ExprKind::Binary { lhs, rhs, .. } => {
                self.calls_in(*lhs) || self.calls_in(*rhs)
            }
            ExprKind::Unary { arg, .. } | ExprKind::Deref { arg } | ExprKind::Borrow { arg, .. } => self.calls_in(*arg),
            ExprKind::Let { expr, .. } => self.calls_in(*expr),
            // The number of a variant is what a function gives.
            ExprKind::Cast { source } => self.et(*source).is_enum() || self.calls_in(*source),
            _ => false,
        }
    }

    /// The arms of a `match`, one `if` after the other.
    fn chain(&mut self, e: ExprId, arms: &[Arm<'_, 'tcx>], discard: bool, shown: &str, span: Span) -> R<String> {
        let Some(((pat, guard, body), rest)) = arms.split_first() else {
            return Ok(format!("rs.panic<{shown}>(\"unreachable\")"));
        };
        let vars = self.vars.clone();
        if guard.is_none() && irrefutable(pat) {
            self.bind_expr(pat, e)?;
            let mut lines = self.body(*body, discard)?;
            if !discard {
                self.say_slice(&mut lines, *body);
            }
            self.vars = vars;
            return Ok(lines.join("\n"));
        }
        let mut cond = self.test(pat, e)?;
        if let Some(guard) = guard {
            let guard = self.guard(*guard)?;
            cond = if cond == "true" { guard } else { format!("{cond} && {guard}") };
        }
        let starts = self.copies(span)?;
        let mut lines = self.body(*body, discard)?;
        if !discard {
            self.say_slice(&mut lines, *body);
        }
        lines.splice(0..0, starts);
        self.vars = vars;
        let (mut other, last) = self.buffer(|cx| cx.chain(e, rest, discard, shown, span))?;
        if !last.is_empty() {
            other.push(last);
        }
        let other = if other.is_empty() { String::new() } else { format!(" else {}", braces(&other)) };
        Ok(format!("if {cond} {}{other}", braces(&lines)))
    }

    pub fn guard(&mut self, guard: ExprId) -> R<String> {
        let outer = std::mem::replace(&mut self.in_guard, true);
        let done = self.buffer(|cx| cx.cond(guard));
        self.in_guard = outer;
        let (lines, text) = done?;
        match text {
            Some(text) if lines.is_empty() => Ok(if text.contains("||") { format!("({text})") } else { text }),
            _ => no(self.span(guard), "a guard that takes statements"),
        }
    }

    /// Whether a place that a pattern names can get another value while the name is used. What a reference
    /// is to can't, but the variable or index that the place is found by can.
    fn can_change(&self, place: &str, ty: Ty<'tcx>, by_ref: bool) -> bool {
        let root = |text: &str| {
            text.trim_start_matches('(').split(|c: char| !c.is_alphanumeric() && c != '_').next().unwrap().to_owned()
        };
        let varies = |text: &str| {
            let name = root(text);
            !name.is_empty() && !is_literal(&name) && !self.fixed.contains(&name) && !self.items.contains(&name)
        };
        if place.starts_with(['[', '"']) || is_literal(place) || is_mut_ref(ty) {
            return false;
        }
        let bounds = place.split('[').skip(1).flat_map(|part| part.split(']').next().unwrap().split(".."));
        // A place in what a variable owns stays, but one behind a reference is lost with that.
        let name = root(place);
        let owned = by_ref
            && self.thir.exprs.iter().any(|e| {
                matches!(&e.kind, ExprKind::VarRef { id } if !self.tr.refers(e.ty) && matches!(self.vars.get(&id.0), Some(Var::Text(text)) if *text == name))
            });
        !owned && varies(place) || bounds.into_iter().any(|text| varies(text) || crate::effects::calls(text))
    }

    /// Copies of the bindings that Rust declares `mut`, and of those whose place can change.
    pub fn changeable(&mut self, binds: &[(HirId, String, Ty<'tcx>, bool)], span: Span) -> R<Vec<String>> {
        let mut lines = Vec::new();
        for (var, name, t, mutable) in binds {
            if *mutable {
                let shown = self.tr.ty(*t, span)?;
                let base =
                    if crate::exprs::is_name(name) { name.clone() } else { self.tr.tcx.hir_name(*var).to_string() };
                let local = self.fresh(&base);
                let lent = t.is_ref() && shown.starts_with(['[', 'v']) && self.is_path(name) && !t.peel_refs().is_str();
                let value = if lent { name.clone() } else { self.passed(name, *t) };
                lines.push(format!("let {local}: {shown} = {value}"));
                self.same_places(name, &local);
                if shown.starts_with("view ") {
                    self.see_view(&local);
                }
                if view_of_box(*t) && !self.is_mutable(*var) {
                    let of = t.peel_refs().boxed_ty().unwrap();
                    let within = self.fresh(&base);
                    lines.push(format!("let {within}: view {} = {local}.view()", self.tr.ty(of, span)?));
                    self.see_view(&within);
                    self.opened.insert(local.clone(), within);
                }
                self.vars.insert(*var, Var::Text(local));
            }
        }
        Ok(lines)
    }

    /// Bindings into a place that is there only if a condition holds. The body copies what they copy.
    fn bind_found(&mut self, pat: &Pat<'tcx>, place: &str, t: Ty<'tcx>) -> R<()> {
        if crate::fallible::ends(place).is_some() {
            return self.bind(pat, place, t);
        }
        match &pat.kind {
            PatKind::Deref { subpattern, .. } if t.is_ref() => {
                self.bind_found(subpattern, place, t.builtin_deref(true).unwrap())
            }
            PatKind::Leaf { subpatterns } if self.is_path(place) => {
                for sub in subpatterns {
                    let (field, t) = self.field(t, sub.field.as_usize(), pat.span)?;
                    self.bind_found(&sub.pattern, &format!("{place}.{field}"), t)?;
                }
                Ok(())
            }
            PatKind::Binding { mode, var, subpattern: None, .. }
                if mode.0 == ByRef::No && !is_mut_ref(t) && self.tr.is_copy(t) =>
            {
                self.vars.insert(var.0, Var::Text(place.to_owned()));
                self.pending_copies.push((var.0, place.to_owned(), t));
                Ok(())
            }
            _ => self.bind(pat, place, t),
        }
    }

    /// `if let` and `let` in a chain, as a condition. Bindings hold to its right.
    pub fn test(&mut self, pat: &Pat<'tcx>, e: ExprId) -> R<String> {
        let span = pat.span.source_callsite();
        let t = self.et(e);
        if let Some((cond, place)) = self.mut_lookup(e)? {
            let (pat, t) = deref(pat, t);
            let PatKind::Variant { subpatterns, .. } = &pat.kind else { return no(span, "this pattern on a lookup") };
            let Some(sub) = subpatterns.first() else { return Ok(format!("!({cond})")) };
            let item = option_item(t);
            // Nothing is read out of the place before the condition holds.
            let place = self.settled_place(&place)?;
            self.bind_found(&sub.pattern, &place, item)?;
            return Ok(cond);
        }
        if irrefutable(pat) {
            self.bind_expr(pat, e)?;
            return Ok("true".into());
        }
        if self.subject_is_mut(pat, e) && !is_mut_ref(t) || self.subject_is_mut(pat, e) && binds(pat) {
            return no(span, "a `&mut` binding in this condition");
        }
        let (pat, t) = deref(pat, t);
        let inner = self.peel(e);
        if let (PatKind::Leaf { subpatterns }, ty::Tuple(ts)) = (&pat.kind, t.kind()) {
            let mut out = Tested::default();
            let mut conds = Vec::new();
            if let ExprKind::Tuple { fields } = &self.thir.clone()[inner].kind {
                let later = fields.iter().skip(1).any(|f| self.effects(*f));
                let mut texts = self.operands(fields, |cx, _, e| cx.view(e))?;
                // A `match` says no type to its arms here.
                if later || texts.iter().any(|t| t.contains('\n')) {
                    for (text, t) in texts.iter_mut().zip(ts.iter()) {
                        let shown = self.tr.ty(t, span)?;
                        *text = self.temp("part", &shown, text);
                    }
                }
                for sub in subpatterns {
                    let i = sub.field.as_usize();
                    conds.extend(self.probe(&sub.pattern, &atom(&texts[i]), ts[i], &mut out)?);
                }
            } else {
                let text = self.place(e)?;
                let text = if self.is_path(&text) {
                    text
                } else {
                    let shown = self.tr.ty(t, span)?;
                    self.temp("whole", &shown, &text)
                };
                conds = self.probe(pat, &text, t, &mut out)?;
            }
            self.keep(&out);
            let copied = out.binds.into_iter().filter(|b| b.3);
            self.pending_copies.extend(copied.map(|(var, name, t, _)| (var, name, t)));
            return Ok(if conds.is_empty() { "true".into() } else { conds.join(" && ") });
        }
        let moves = self.moves(pat);
        if self.drops && self.takes_dropped(pat) {
            return no(span, "a pattern for a value that must be dropped");
        }
        if moves && self.is_place(inner) {
            return no(span, "moving out of a place in this condition");
        }
        let text = if is_mut_ref(self.et(e)) { self.mut_place(e)? } else { self.place(e)? };
        let text = self.static_parts(text, e, [pat]);
        let direct = matches!(pat.kind, PatKind::Variant { .. })
            || matches!(&pat.kind, PatKind::Or { pats } if pats.iter().all(|p| matches!(p.kind, PatKind::Variant { .. })));
        let (shown, conds, binds) = if direct {
            let tested = self.pattern_for(pat, t, &text)?;
            let subject = if text.starts_with("if ") || text.starts_with("(if ") || text.starts_with("match ") {
                let shown = self.tr.ty(self.et(e), span)?;
                self.temp("whole", &shown, &text)
            } else {
                atom(&header(&text))
            };
            let held = if self.is_place(self.peel(e)) { stored_refs(pat) } else { HashSet::new() };
            // What a function gives in an `Option<&T>`.
            let lent =
                subject.ends_with(')') && self.tr.adt_is(t, "Option") && crate::models::generic_first(t).is_ref();
            let all = lent || self.is_view(&format!("{subject}?"));
            if all || !held.is_empty() {
                for (var, name, t, _) in &tested.binds {
                    let is = all || held.contains(var);
                    if is && t.is_ref() && (t.peel_refs().is_adt() || t.peel_refs().is_array()) {
                        self.see_view(name);
                    }
                }
            }
            let mut conds = vec![format!("{subject} is {}", tested.text)];
            conds.extend(tested.conds);
            (String::new(), conds, tested.binds)
        } else {
            let text = if self.is_path(&text) {
                text
            } else {
                let shown = self.tr.ty(self.et(e), span)?;
                self.temp("whole", &shown, &text)
            };
            let mut out = Tested::default();
            let conds = self.probe(pat, &text, t, &mut out)?;
            self.keep(&out);
            (String::new(), conds, out.binds)
        };
        let _ = shown;
        if binds.iter().any(|b| b.3) {
            // The body of the `if` makes the copies.
            for (var, name, t, mutable) in binds {
                if mutable {
                    self.pending_copies.push((var, name, t));
                }
            }
        }
        Ok(if conds.is_empty() { "true".into() } else { conds.join(" && ") })
    }

    pub fn keep(&mut self, out: &Tested<'tcx>) {
        for (var, name, ..) in &out.binds {
            self.vars.insert(*var, Var::Text(name.clone()));
        }
    }

    /// Copies for `mut` bindings of the condition just translated.
    pub fn copies(&mut self, span: Span) -> R<Vec<String>> {
        let pending: Vec<_> =
            std::mem::take(&mut self.pending_copies).into_iter().map(|(v, n, t)| (v, n, t, true)).collect();
        self.changeable(&pending, span)
    }

    /// Blood takes a list in a variant of a variable for a variable of the arm, unless it sees the
    /// whole as a view.
    fn enum_seen(&mut self, text: String, t: Ty<'tcx>, out: Ty<'tcx>, arms: &[thir::ArmId], span: Span) -> R<String> {
        let of = t.peel_refs();
        let own = |name: &String| !self.params.iter().any(|(given, _)| given == name);
        let list = |p: &Pat<'tcx>| {
            let mut found = false;
            p.walk_always(|p| {
                if let PatKind::Binding { ty, .. } = &p.kind {
                    found |= ty.is_ref() && self.tr.adt_is(ty.peel_refs(), "Vec");
                }
            });
            found
        };
        let lent = matches!(of.kind(), ty::Adt(def, _) if def.is_enum() && def.did().is_local())
            && matches!(out.kind(), ty::Adt(def, _) if def.did().is_local())
            && self.tr.holds_view(out)
            && crate::exprs::is_name(&text)
            && own(&text)
            && !self.is_view(&text)
            && arms.iter().any(|&a| list(&self.thir[a].pattern));
        if !lent {
            return Ok(text);
        }
        let shown = self.tr.ty(of, span)?;
        let seen = self.temp("seen", &format!("view {shown}"), &text);
        self.see_view(&seen);
        Ok(seen)
    }

    /// `if let` on a value that is moved from or changed. `None` if a plain `if` will do.
    pub fn if_let(
        &mut self,
        cond: ExprId,
        then: ExprId,
        other: Option<ExprId>,
        discard: bool,
    ) -> R<Option<Option<String>>> {
        if !self.takes_out(cond) {
            return Ok(None);
        }
        let ExprKind::Let { expr, pat } = &self.thir.clone()[self.peel(cond)].kind else { return Ok(None) };
        if self.nested_lookup(pat, *expr) {
            return Ok(None);
        }
        let value = !discard;
        let text = self.take_let(
            pat,
            *expr,
            (value, self.is_left(*expr, &[self.span(then)])),
            |cx| cx.body(then, discard),
            |cx| match other {
                Some(e) => cx.body(e, discard),
                None => Ok(Vec::new()),
            },
        )?;
        if discard {
            self.push(text);
            return Ok(Some(None));
        }
        Ok(Some(Some(text)))
    }

    /// A two-armed `match` for a pattern that takes its subject out.
    pub fn take_let(
        &mut self,
        pat: &Pat<'tcx>,
        e: ExprId,
        (value, left): (bool, bool),
        yes: impl FnOnce(&mut Self) -> R<Vec<String>>,
        no_: impl FnOnce(&mut Self) -> R<Vec<String>>,
    ) -> R<String> {
        let mutable = self.subject_is_mut(pat, e);
        let subject = self.subject(e, mutable, true)?;
        let vars = self.vars.clone();
        let t = self.et(e);
        let (head, first, second);
        match subject {
            Subject::Value(text) => {
                let (pat, t) = deref(pat, t);
                let tested = self.pattern_for(pat, t, &text)?;
                if self.is_view(&format!("{text}?")) {
                    tested.binds.iter().filter(|b| b.2.is_ref()).for_each(|b| self.see_view(&b.1));
                }
                let shown = if tested.conds.is_empty() {
                    tested.text
                } else {
                    format!("{} if {}", tested.text, tested.conds.join(" && "))
                };
                let mut lines = self.changeable(&tested.binds, pat.span)?;
                self.given_found(&tested.binds);
                lines.extend(yes(self)?);
                first = arm(&shown, lines, value);
                self.vars = vars;
                let back = if left && self.moves(pat) { self.put_back_left(&text, e)? } else { None };
                let mut lines = no_(self)?;
                let (rest, back) = back.map_or(("_".to_owned(), None), |(rest, back)| (rest, Some(back)));
                lines.splice(0..0, back);
                second = arm(&rest, lines, value);
                head = header(&text);
            }
            Subject::Mut(place, t) => {
                let (shown, conds, back, lets, changed) = self.taking(pat, &place, t)?;
                let shown = if conds.is_empty() { shown } else { format!("{shown} if {}", conds.join(" && ")) };
                let lines = self.taken_arm(back, lets, changed, value, None, yes)?;
                first = arm(&shown, lines, value);
                self.vars = vars;
                let rest = self.fresh("rest");
                let whole = !(self.tr.is_copy(t) && self.tr.refers(t));
                let mut lines = Vec::new();
                if whole {
                    lines.push(format!("{place} = {}", self.passed(&rest, t)));
                }
                lines.extend(no_(self)?);
                second = arm(if whole { &rest } else { "_" }, lines, value);
                head = self.taken_whole(&place, t, pat.span)?;
            }
        }
        Ok(format!("match {head} {{\n{first}\n{second}\n}}"))
    }

    /// The parts of `(Some(a), Some(b)) = (x.get(i), y.get_mut(j))`, if they can be looked at one after another:
    /// nobody sees whether the later ones were looked up.
    fn lookups_apart<'p>(&self, pat: &'p Pat<'tcx>, init: ExprId) -> Option<Vec<(&'p Pat<'tcx>, ExprId)>> {
        let (ExprKind::Tuple { fields }, PatKind::Leaf { subpatterns }) = (&self.thir[self.peel(init)].kind, &pat.kind)
        else {
            return None;
        };
        let simple = |e: ExprId| match self.lookup_call(e) {
            Some((name, args)) => {
                matches!(name.as_str(), "slice::get" | "slice::get_mut") && args.iter().all(|&a| !self.effects(a))
            }
            None => false,
        };
        let lent = fields.iter().any(|&e| self.is_mut_lookup(e));
        if !lent || subpatterns.len() != fields.len() || !fields.iter().all(|&e| simple(e)) {
            return None;
        }
        Some(subpatterns.iter().map(|p| (&p.pattern, fields[p.field.as_usize()])).collect())
    }

    pub fn let_else(&mut self, pat: &Pat<'tcx>, init: ExprId, other: thir::BlockId) -> R<()> {
        let span = pat.span.source_callsite();
        let t = self.et(init);
        if self.let_else_carried(pat, init, other)? {
            return Ok(());
        }
        if let Some(parts) = self.lookups_apart(pat, init) {
            return parts.into_iter().try_for_each(|(pat, init)| self.let_else(pat, init, other));
        }
        if let Some((cond, place)) = self.mut_lookup(init)? {
            let (pat, t) = deref(pat, t);
            let PatKind::Variant { subpatterns, .. } = &pat.kind else { return no(span, "this pattern on a lookup") };
            let (lines, _) = self.buffer(|cx| cx.block(other, true))?;
            self.push(format!("if !({cond}) {}", braces(&lines)));
            return self.bind(&subpatterns[0].pattern, &place, option_item(t));
        }
        if self.subject_is_mut(pat, init) && binds(pat) {
            return self.let_else_mut(pat, init, other);
        }
        let moves = self.moves(pat);
        let text = if moves {
            self.val(init)?
        } else if is_mut_ref(t) {
            self.mut_place(init)?
        } else {
            let text = self.place(init)?;
            self.static_parts(text, init, [pat])
        };
        // The parts of a tuple say no type to a `match` in them.
        let text = match (split_tuple(&text), t.kind()) {
            (Some(parts), ty::Tuple(ts)) if parts.len() == ts.len() && text.contains('\n') => {
                let mut out = Vec::new();
                for (part, t) in parts.iter().zip(ts.iter()) {
                    let held = self.hold(part, t, "part", span)?;
                    out.push(self.passed(&held, t));
                }
                format!("({})", out.join(", "))
            }
            _ => text,
        };
        let start = text.trim_start_matches('(');
        let text = if start.starts_with('.')
            || start.starts_with("match ") && self.tr.is_copy(t) && self.tr.holds_view(t) && !t.is_ref()
        {
            let shown = self.tr.ty(t, span)?;
            self.temp("subject", &shown, &text)
        } else {
            text
        };
        // The names must not be visible in the `else` block.
        let vars = self.vars.clone();
        let (pat, t) = deref(pat, t);
        let tested = self.pattern_for(pat, t, &text)?;
        let after = std::mem::replace(&mut self.vars, vars);
        let mut types = Vec::new();
        for b in &tested.binds {
            types.push(self.tr.ty(b.2, span)?);
        }
        let shown = match types.len() {
            1 => types[0].clone(),
            _ => format!("({})", types.join(", ")),
        };
        let never = std::mem::replace(&mut self.never, shown.clone());
        let done = self.buffer(|cx| cx.block(other, true));
        self.never = never;
        let (mut lines, _) = done?;
        let back = if moves && self.is_left(init, &[]) { self.put_back_left(&text, init)? } else { None };
        let rest = back.as_ref().map_or("_".to_owned(), |b| b.0.clone());
        lines.splice(0..0, back.map(|b| b.1));
        self.vars = after;
        let last = lines.last().and_then(|l| l.lines().last()).unwrap_or("").to_owned();
        let leaves = ["return", "break", "continue"].iter().any(|k| last.starts_with(k));
        let direct = matches!(pat.kind, PatKind::Variant { .. });
        if leaves && direct && tested.conds.is_empty() && rest == "_" {
            let stored = stored_refs(pat);
            self.push(format!("let {} = {} else {}", tested.text, header(&text), braces(&lines)));
            self.name_parts(&tested, span)?;
            for (b, shown) in tested.binds.iter().zip(&types) {
                if shown.starts_with("view ") && stored.contains(&b.0) {
                    self.see_view(&b.1);
                }
            }
        } else {
            let test = if tested.conds.is_empty() {
                tested.text.clone()
            } else {
                format!("{} if {}", tested.text, tested.conds.join(" && "))
            };
            let given = if let [b] = &tested.binds[..] {
                let (mut inner, value) = self.buffer(|cx| cx.handed(&b.1, b.2, span))?;
                if inner.is_empty() {
                    value
                } else {
                    inner.push(value);
                    braces(&inner)
                }
            } else {
                let given: Vec<_> = tested.binds.iter().map(|b| self.passed(&b.1, b.2)).collect();
                format!("({})", given.join(", "))
            };
            let other = arm(&rest, lines, !tested.binds.is_empty());
            let found = format!("match {} {{\n{test} => {given}\n{other}\n}}", header(&text));
            // An item of a list has only its place for a name.
            let hint = |b: &str| if crate::exprs::is_name(b) { b.to_owned() } else { "part".to_owned() };
            match tested.binds.len() {
                0 => self.push(found),
                1 => {
                    let name = self.fresh(&hint(&tested.binds[0].1));
                    self.push(format!("let {name}: {shown} = {found}"));
                    self.same_places(&tested.binds[0].1, &name);
                    self.vars.insert(tested.binds[0].0, Var::Text(name));
                }
                _ => {
                    let whole = self.temp("parts", &shown, &found);
                    for (i, b) in tested.binds.iter().enumerate() {
                        let copy = self.tr.is_copy(b.2) || b.2.is_ref();
                        let given = if copy { format!("{whole}.{i}") } else { format!("move {whole}.{i}") };
                        let name = self.fresh(&hint(&b.1));
                        self.push(format!("let {name}: {} = {given}", types[i]));
                        self.same_places(&b.1, &name);
                        self.vars.insert(b.0, Var::Text(name));
                    }
                }
            }
            return self.drop_found(&tested.binds, span);
        }
        let starts = self.changeable(&tested.binds, span)?;
        self.out.extend(starts);
        self.drop_found(&tested.binds, span)
    }

    /// `e?`
    fn question(&mut self, scrutinee: ExprId, discard: bool, span: Span) -> R<String> {
        let ExprKind::Call { args, .. } = &self.thir.clone()[self.peel(scrutinee)].kind else { return no(span, "`?`") };
        let e = args[0];
        let t = self.et(e);
        let Some(output) = self.output() else { return no(span, "`?` in a constant") };
        if let Some((cond, place)) = self.mut_lookup(e)? {
            let _ = place;
            let _ = cond;
            return no(span, "`?` on an `Option<&mut T>`");
        }
        let mut text = self.val(e)?;
        if text.starts_with('.') {
            text = format!("{}{text}", self.tr.ty(t, span)?);
        }
        text = self.named_none(text, t, span)?;
        let ty::Adt(_, args) = t.kind() else { return no(span, "`?` on this type") };
        if self.tr.adt_is(t, "ControlFlow") && self.tr.adt_is(output, "ControlFlow") {
            // Rust converts nothing here.
            let (name, end) = (self.fresh("value"), self.fresh("end"));
            let lines = self.buffer(|cx| {
                let end = cx.passed(&end, args.type_at(0));
                let shown = cx.tr.ty(output, span)?;
                cx.return_(Some(format!("{shown}.Break({end})")), span)
            })?;
            let give = self.passed(&name, args.type_at(1));
            let text = format!(
                "match {} {{\n.Continue({name}) => {give}\n.Break({end}) => {}\n}}",
                header(&text),
                braces(&lines.0)
            );
            if discard {
                self.push(text);
                return Ok(String::new());
            }
            return Ok(text);
        }
        let option = self.tr.adt_is(t, "Option");
        if !option && !self.tr.adt_is(t, "Result") {
            return no(span, format!("`?` on `{t}`"));
        }
        // A function that only says which place it finds has no output of its own.
        let looks = option && output.is_unit() && self.written_out();
        let fails = output.ty_adt_def().and_then(|_| crate::threads::error_of(output));
        if output.ty_adt_def().is_none() && !looks {
            return no(span, "`?` in this function");
        }
        let same = option && self.tr.adt_is(output, "Option")
            || !option && self.tr.adt_is(output, "Result") && Some(args.type_at(1)) == fails;
        let arms = ["(match ", "match "].iter().any(|m| text.starts_with(m));
        let bare = arms && ["=> .Some(", "=> .None", "=> .Ok(", "=> .Err("].iter().any(|v| text.contains(v));
        if bare || text.starts_with("std.mem.replace(") || crate::models::bare_choice(&text) {
            // Blood knows the type of such arms only from a variable.
            let shown = self.tr.ty(t, span)?;
            text = self.temp("found", &shown, &text);
        }
        let result = if same && self.plain_question() {
            crate::gaps::asked(&text)
        } else {
            let name = self.fresh("value");
            let good = if option { "Some" } else { "Ok" };
            let (bad, lines) = if option {
                if !self.tr.adt_is(output, "Option") && !looks {
                    return no(span, "`?` on an `Option` in this function");
                }
                (".None".to_owned(), {
                    let item = self.tr.ty(args.type_at(0), span)?;
                    let never = std::mem::replace(&mut self.never, item);
                    let lines = self.buffer(|cx| cx.return_(Some(".None".into()), span));
                    self.never = never;
                    lines?.0
                })
            } else {
                let error = self.fresh("error");
                let (from, to) = (args.type_at(1), fails.unwrap());
                // A panic stands for the value.
                let item = self.tr.ty(args.type_at(0), span)?;
                let never = std::mem::replace(&mut self.never, item);
                let lines = self.buffer(|cx| {
                    let made = match from == to {
                        true => cx.passed(&error, from),
                        false => cx.convert(&error, from, to, span)?,
                    };
                    cx.return_(Some(format!(".Err({made})")), span)
                });
                self.never = never;
                (format!(".Err({error})"), lines?.0)
            };
            let item = args.type_at(0);
            let (mut inner, mut give) = self.buffer(|cx| cx.handed(&name, item, span))?;
            if !inner.is_empty() {
                inner.push(give);
                give = braces(&inner);
            }
            format!("match {} {{\n.{good}({name}) => {give}\n{bad} => {}\n}}", header(&text), braces(&lines))
        };
        if discard {
            return Ok(if args.type_at(0).is_unit() && !same { result } else { format!("let _ = {result}") });
        }
        // `option.ok_or(error)?`
        if !option
            && !self.tr.function_places(args.type_at(0)).is_empty()
            && let Some((name, given)) = self.lookup_call(e)
            && matches!(name.as_str(), "Option::ok_or" | "Option::ok_or_else")
            && self.is_place(given[0])
        {
            let of = self.place(given[0])?;
            let shown = self.tr.ty(args.type_at(0), span)?;
            let name = self.temp("asked", &shown, &result);
            self.same_function(&of, &name);
            return Ok(name);
        }
        self.with_functions(&text, result, args.type_at(0), span)
    }

    /// `<to as From<from>>::from`
    pub fn convert(&mut self, text: &str, from: Ty<'tcx>, to: Ty<'tcx>, span: Span) -> R<String> {
        if self.tr.is_anyhow(to) {
            let text = self.passed(text, from);
            return self.error_converted(&text, from, span);
        }
        if self.tr.is_io_error(to) && self.tr.adt_is(from, "ErrorKind") {
            return Ok(format!("rs.IoError.Kind({text})"));
        }
        let tcx = self.tr.tcx;
        let Some(trait_id) = tcx.get_diagnostic_item(rustc_span::sym::From) else { return no(span, "`From`") };
        let method = tcx.associated_items(trait_id).in_definition_order().find(|i| i.is_fn()).unwrap().def_id;
        let args = tcx.mk_args(&[to.into(), from.into()]);
        let (def, args) = self.resolve(method, args, span)?;
        if !def.is_local() && self.tr.adt_is(to, "String") {
            let text = self.passed(text, from);
            return self.converted(from, to, &text, span);
        }
        if !def.is_local() {
            return no(span, format!("converting `{from}` to `{to}`"));
        }
        if self.tr.copies_text(def) {
            return self.apply_item(def, args, vec![(text.to_owned(), from)], span);
        }
        let name = self.tr.lone_instance(def, args, span)?;
        self.calls.insert(name.clone());
        Ok(format!("{name}({})", self.passed(text, from)))
    }
}

pub fn option_item(t: Ty<'_>) -> Ty<'_> {
    match t.kind() {
        ty::Adt(_, args) => args.type_at(0),
        _ => t,
    }
}
