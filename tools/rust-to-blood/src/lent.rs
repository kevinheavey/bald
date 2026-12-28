//! `&mut` as a value: one that `let else` takes out of an enum, and one that a
//! `match` or `if` chooses.
//!
//! Blood has no such reference. The value is in a variable for as long as Rust
//! lends it, and every exit puts it back. `place` refuses a use of the original
//! before that, so no write can be missed.
use crate::exprs::{Cx, Var, atom, braces, is_literal};
use crate::models::generic_first;
use crate::pats::{deref, is_mut_ref};
use crate::tr::{R, no, unsuffixed};
use rustc_ast::ByRef;
use rustc_middle::thir::{self, ExprId, ExprKind, Pat, PatKind, Thir};
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;
use std::collections::HashSet;
use std::rc::Rc;

/// The `&mut` that a `match` or `if` chooses, while that is translated.
pub struct Choice<'tcx> {
    thir: Rc<Thir<'tcx>>,
    /// The type of what is chosen, in Rust and with numbers in Blood.
    of: (Ty<'tcx>, String),
    /// Each `&mut` that can be chosen.
    options: HashSet<ExprId>,
    /// What those refer to. The number of one stands for the reference.
    places: Vec<String>,
    /// The names that are there before the choice.
    known: HashSet<String>,
    refills: usize,
}

impl<'tcx> Cx<'_, 'tcx> {
    /// `let Variant(x) = place else { … }` for an `x` that is `&mut`.
    pub fn let_else_mut(&mut self, pat: &Pat<'tcx>, init: ExprId, other: thir::BlockId) -> R<()> {
        let span = pat.span.source_callsite();
        let (place, t) = self.mut_subject(init)?;
        let mut pat = pat;
        // The place is already behind the reference.
        while let (PatKind::Deref { subpattern, .. }, false) = (&pat.kind, t.is_ref()) {
            pat = subpattern;
        }
        let (pat, t) = deref(pat, t);
        let PatKind::Variant { adt_def, args, variant_index, subpatterns } = &pat.kind else {
            return no(span, "`let else` with a `&mut` binding in this pattern");
        };
        let variant = adt_def.variant(*variant_index);
        let [sub] = &subpatterns[..] else {
            return no(span, "`let else` with a `&mut` binding beside others");
        };
        let PatKind::Binding { name, mode, var, ty, subpattern: None, .. } = &sub.pattern.kind else {
            return no(span, "`let else` with a `&mut` binding deeper inside");
        };
        let by_mut = matches!(mode.0, ByRef::Yes(_, ty::Mutability::Mut)) || is_mut_ref(self.mono(*ty));
        if !by_mut || variant.fields.len() != 1 {
            return no(span, "`let else` with a `&mut` binding beside others");
        }
        let field = variant.fields[sub.field].ty(self.tr.tcx, self.mono(*args));
        let item = self.tr.tcx.normalize_erasing_regions(self.tr.env(), field);
        if item.is_ref() {
            return no(span, "`let else` with a `&mut` to a reference");
        }
        let shown = self.tr.ty(item, span)?;
        let never = std::mem::replace(&mut self.never, shown.clone());
        let left = self.buffer(|cx| cx.block(other, true));
        self.never = never;
        let (mut lines, _) = left?;
        if self.tr.adt_is(t, "Option") {
            let lent = self.lend(&place, generic_first(t), lines, span)?;
            self.vars.insert(var.0, Var::Text(lent));
            return Ok(());
        }
        let place = self.settled_place(&place)?;
        let copy = self.tr.is_copy(t);
        if !copy && place.contains('[') {
            return no(span, "`let else` with a `&mut` binding into an item of a list");
        }
        let (head, rest) = if copy {
            (place.clone(), "_".to_owned())
        } else {
            let rest = self.fresh("rest");
            lines.insert(0, format!("{place} = move {rest}"));
            (format!("move {place}"), rest)
        };
        let part = self.fresh("part");
        let taken = self.passed(&part, item);
        let found = format!(
            "match {head} {{\n.{}({part}) => {taken}\n{rest} => {}\n}}",
            crate::tr::variant_name(variant),
            braces(&lines)
        );
        let lent = self.temp(name.as_str(), &shown, &found);
        let back = self.passed(&lent, item);
        let back = self.tr.construct(t, *variant_index, vec![(sub.field.as_usize(), back)], span)?;
        self.keep_lent(format!("{place} = {back}"));
        self.vars.insert(var.0, Var::Text(lent));
        Ok(())
    }

    /// Bind a `&mut`, or a tuple with some, that a `match` or `if` chooses.
    /// `false` if `init` is something else.
    pub fn bind_choice(&mut self, pat: &Pat<'tcx>, init: ExprId) -> R<bool> {
        let span = pat.span.source_callsite();
        let t = self.et(init);
        let inner = self.peel(init);
        let chooses = match &self.thir[inner].kind {
            ExprKind::Match { match_source, .. } => matches!(match_source, rustc_hir::MatchSource::Normal),
            ExprKind::If { .. } => true,
            _ => false,
        };
        let parts: Vec<Ty<'tcx>> = match t.kind() {
            ty::Tuple(ts) => ts.iter().collect(),
            _ => vec![t],
        };
        if !chooses || !parts.iter().any(|t| is_mut_ref(*t)) {
            return Ok(false);
        }
        let whole = matches!(t.kind(), ty::Tuple(_));
        let subs: Vec<(usize, &Pat<'tcx>)> = match &pat.kind {
            PatKind::Leaf { subpatterns } if whole => {
                subpatterns.iter().map(|s| (s.field.as_usize(), &s.pattern)).collect()
            }
            _ if !whole => vec![(0, pat)],
            _ => return no(span, "a tuple with a `&mut` in a variable"),
        };
        let mut options = HashSet::new();
        self.options(inner, whole, &mut options)?;
        let byte = self.tr.tcx.types.u8;
        let kept: Vec<Ty<'tcx>> = parts.iter().map(|t| if is_mut_ref(*t) { byte } else { *t }).collect();
        let shown = match whole {
            true => self.tr.ty(Ty::new_tup(self.tr.tcx, &kept), span)?,
            false => "u8".to_owned(),
        };
        let choice = Choice {
            thir: self.thir.clone(),
            of: (t, shown.clone()),
            options,
            places: Vec::new(),
            known: self.names(),
            refills: self.refills.len(),
        };
        let outer = self.choice.replace(choice);
        let done = self.val(init);
        let choice = std::mem::replace(&mut self.choice, outer).unwrap();
        let text = done?;
        let chosen = self.temp("chosen", &shown, &text);
        for (i, sub) in subs {
            let part = if whole { format!("{chosen}.{i}") } else { chosen.clone() };
            if !is_mut_ref(parts[i]) {
                let owned = !self.tr.is_copy(parts[i]) && self.moves(sub);
                let part = if owned { format!("move {part}") } else { part };
                self.bind(sub, &part, parts[i])?;
                continue;
            }
            let (name, var) = match &sub.kind {
                PatKind::Wild => continue,
                PatKind::Binding { name, var, subpattern: None, .. } => (*name, var.0),
                _ => return no(span, "this pattern for a chosen `&mut`"),
            };
            let item = parts[i].builtin_deref(true).unwrap();
            if !self.tr.is_copy(item) || item.is_ref() || self.tr.holds_view(item) {
                return no(span, format!("a choice between places of type `{item}`"));
            }
            let shown = self.tr.ty(item, span)?;
            let last = choice.places.len() - 1;
            let arms: Vec<_> = (choice.places.iter().enumerate())
                .map(|(n, place)| if n == last { format!("_ => {place}") } else { format!("{n} => {place}") })
                .collect();
            let lent = self.temp(name.as_str(), &shown, &format!("match {part} {{\n{}\n}}", arms.join("\n")));
            for (n, place) in choice.places.iter().enumerate() {
                self.keep_lent(format!("if {part} == {n} {{ {place} = {} }}", atom(&lent)));
            }
            self.vars.insert(var, Var::Text(lent));
        }
        Ok(true)
    }

    /// The `&mut` that this may give.
    fn options(&self, e: ExprId, whole: bool, found: &mut HashSet<ExprId>) -> R<()> {
        let e = self.peel(e);
        if self.et(e).is_never() {
            return Ok(());
        }
        match &self.thir[e].kind {
            ExprKind::NeverToAny { .. } => Ok(()),
            ExprKind::Match { arms, match_source: rustc_hir::MatchSource::Normal, .. } => {
                arms.iter().try_for_each(|a| self.options(self.thir[*a].body, whole, found))
            }
            ExprKind::If { then, else_opt: Some(other), .. } => {
                self.options(*then, whole, found)?;
                self.options(*other, whole, found)
            }
            ExprKind::Block { block } if self.thir[*block].expr.is_some() => {
                self.options(self.thir[*block].expr.unwrap(), whole, found)
            }
            ExprKind::Tuple { fields } if whole => {
                found.extend(fields.iter().filter(|f| is_mut_ref(self.et(**f))));
                Ok(())
            }
            ExprKind::Borrow { .. } if !whole => {
                found.insert(e);
                Ok(())
            }
            _ => no(self.span(e), "this way to choose a `&mut`"),
        }
    }

    /// The Blood type for an arm of type `t` that gives no value.
    pub fn never_type(&mut self, t: Ty<'tcx>, span: Span) -> R<String> {
        match self.choice_type(t) {
            Some(shown) => Ok(shown),
            None if t.is_unit() || t.is_never() => Ok("()".into()),
            None => self.tr.ty(t, span),
        }
    }

    /// The Blood type of what is chosen, if `t` is that.
    fn choice_type(&self, t: Ty<'tcx>) -> Option<String> {
        self.choice.as_ref().filter(|c| c.of.0 == t).map(|c| c.of.1.clone())
    }

    /// The number of a `&mut` that is chosen here, if this is one.
    pub fn chosen(&mut self, e: ExprId) -> R<Option<String>> {
        if !self.choice.as_ref().is_some_and(|c| Rc::ptr_eq(&c.thir, &self.thir) && c.options.contains(&e)) {
            return Ok(None);
        }
        let span = self.span(e);
        let mut choice = self.choice.take().unwrap();
        let place = self.mut_place(e);
        let made = place.and_then(|place| {
            let root = place.split(['.', '[']).next().unwrap_or("");
            let steady = place.split('[').skip(1).all(|p| p.split(']').next().is_some_and(is_literal));
            if !self.is_path(&place) || !steady || !choice.known.contains(root) || self.refills.len() != choice.refills
            {
                return no(span, "a choice of a `&mut` that is made here");
            }
            let n = choice.places.iter().position(|p| *p == place).unwrap_or_else(|| {
                choice.places.push(place);
                choice.places.len() - 1
            });
            Ok(Some(unsuffixed(&format!("{n}u8"))))
        });
        self.choice = Some(choice);
        made
    }
}

/// The place that a statement puts a value back into.
pub fn refilled(line: &str) -> &str {
    let line = line.split_once("{ ").filter(|_| line.starts_with("if ")).map_or(line, |l| l.1);
    line.split(" = ").next().unwrap()
}
