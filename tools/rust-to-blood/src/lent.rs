//! `&mut` as a value: one that `let else` takes out of an enum, and one that a
//! `match` or `if` chooses.
//!
//! Blood has no such reference. The value is in a variable for as long as Rust
//! lends it, and every exit puts it back. `place` refuses a use of the original
//! before that, so no write can be missed.
use crate::exprs::{Clo, Cx, Var, atom, braces, is_literal, is_name};
use crate::models::generic_first;
use crate::pats::{deref, is_mut_ref};
use crate::tr::{R, no, unsuffixed};
use rustc_ast::ByRef;
use rustc_middle::thir::{self, ExprId, ExprKind, Pat, PatKind, Thir};
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// The `&mut` that a `match` or `if` chooses, while that is translated.
#[derive(Clone)]
pub struct Choice<'tcx> {
    thir: Rc<Thir<'tcx>>,
    /// The type of what is chosen, in Rust and with numbers in Blood.
    of: (Ty<'tcx>, String),
    /// Each `&mut` that can be chosen, with the part of the tuple it is for.
    options: HashMap<ExprId, usize>,
    /// What those refer to. The number of one stands for the reference.
    places: Vec<String>,
    /// Which part may be which of them.
    of_part: HashSet<(usize, usize)>,
    /// The names that are there before the choice.
    known: HashSet<String>,
    refills: usize,
    /// A variable for an index that is found or made in one of the arms.
    index: Option<String>,
}

/// Stands for an empty list of bytes in a function value.
const NO_BYTES: &str = "b\"\"";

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
        let within = place.contains('[');
        // Until its value is put back, something else is there.
        let looked_at = || crate::order::root(&self.thir, init).is_none_or(|v| self.is_used_after(v, self.span(init)));
        if !copy && within && looked_at() {
            return no(span, "`let else` with a `&mut` binding into an item of a list");
        }
        let (head, rest) = if copy {
            (place.clone(), "_".to_owned())
        } else {
            let rest = self.fresh("rest");
            lines.insert(0, format!("{place} = move {rest}"));
            (self.taken_whole(&place, t, span)?, rest)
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
            PatKind::Binding { mode, subpattern: None, .. } if mode.0 == ByRef::No && mode.1.is_not() => {
                (0..parts.len()).map(|i| (i, pat)).collect()
            }
            _ => return no(span, "a tuple with a `&mut` in a variable"),
        };
        // The variable for the whole tuple, whose parts are used one by one.
        let all = |i: usize, var: rustc_hir::HirId| {
            (whole && matches!(pat.kind, PatKind::Binding { .. })).then_some((var, i))
        };
        let mut options = HashMap::new();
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
            of_part: HashSet::new(),
            known: self.names(),
            refills: self.refills.len(),
            index: None,
        };
        let before = self.out.len();
        let outer = self.choice.replace(choice);
        let done = self.val(init);
        let mut choice = std::mem::replace(&mut self.choice, outer).unwrap();
        let text = done?;
        if let Some(index) = &choice.index {
            self.out.insert(before, format!("let {index}: u64 = 0"));
        }
        if let ([place], false) = (&choice.places[..], whole)
            && let PatKind::Binding { var, subpattern: None, .. } = &pat.kind
        {
            // Every arm chooses the same item of a list, whose index they say.
            self.temp("chosen", &shown, &text);
            let place = self.with_fixed_indices(place);
            self.vars.insert(var.0, Var::Text(place));
            return Ok(true);
        }
        let chosen = self.temp("chosen", &shown, &text);
        // The variables in an index may change before the value is put back.
        for place in &mut choice.places {
            *place = self.with_fixed_indices(place);
        }
        let kept = self.refills.len();
        for (i, sub) in subs {
            let part = if whole { format!("{chosen}.{i}") } else { chosen.clone() };
            if let (PatKind::Binding { var, .. }, false) = (&sub.kind, is_mut_ref(parts[i]))
                && let Some(at) = all(i, var.0)
            {
                self.tuple_parts.insert(at, part);
                continue;
            }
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
            if self.tr.carries(item) {
                // What its field refers to would not change with it.
                return no(span, "a choice between structs with a `&mut` field");
            }
            // A view can be copied out of a variable and back, unlike out of what is lent.
            let views = self.tr.holds_view(item)
                && !(self.tr.is_copy(item) && choice.places.iter().all(|p| is_name(p) && !self.in_param(p)));
            let copies = item.is_slice() && self.tr.is_copy(item.builtin_index().unwrap());
            let turned = item.ref_mutability() == Some(ty::Mutability::Not) && self.only_turned(var, init);
            if item.is_ref() && !turned || views && !turned || !item.is_sized(self.tr.tcx, self.tr.env()) && !copies {
                return no(span, format!("a choice between places of type `{item}`"));
            }
            let shown = self.tr.ty(item, span)?;
            let slices = shown.starts_with('[') && !turned;
            let places: Vec<(usize, String)> =
                choice.places.iter().cloned().enumerate().filter(|(n, _)| choice.of_part.contains(&(i, *n))).collect();
            if !self.tr.is_copy(item) && !slices {
                if choice.of_part.iter().any(|(part, n)| *part != i && choice.of_part.contains(&(i, *n))) {
                    return no(span, "two choices between the same places");
                }
                // The chosen value is brought to the first place, and moved out of there.
                let (_, first) = places[0].clone();
                if places.iter().any(|(_, p)| p.contains('[')) {
                    return no(span, "a choice between items of a list");
                }
                for (n, place) in places.iter().skip(1) {
                    let swap = format!("if {part} == {n} {{ std.mem.swap(mut {first}, mut {place}) }}");
                    self.push(swap.clone());
                    self.keep_lent(swap);
                }
                if !first.contains('.') {
                    // It can stay there. Blood lets no closure move it out.
                    self.staying.insert(var);
                    self.set_chosen(var, all(i, var), first);
                    continue;
                }
                let lent = self.temp(name.as_str(), &shown, &format!("move {first}"));
                self.keep_lent(format!("{first} = move {lent}"));
                self.set_chosen(var, all(i, var), lent);
                continue;
            }
            let last = places.len() - 1;
            let shown = if slices { format!("Vec<{}>", &shown[1..shown.len() - 1]) } else { shown };
            let value = |place: &str| if slices { format!("std.slice.to_vec({place})") } else { place.to_owned() };
            let arms: Vec<_> = (places.iter().enumerate())
                .map(
                    |(at, (n, place))| {
                        if at == last { format!("_ => {}", value(place)) } else { format!("{n} => {}", value(place)) }
                    },
                )
                .collect();
            let lent = self.temp(name.as_str(), &shown, &format!("match {part} {{\n{}\n}}", arms.join("\n")));
            if turned {
                self.fixed.insert(lent.clone());
                self.see_view(&lent);
                self.set_chosen(var, all(i, var), lent);
                self.turned.insert(var, (part, places));
                continue;
            }
            for (n, place) in &places {
                self.keep_lent(if slices {
                    format!("if {part} == {n} {{ std.slice.copy_from(mut {place}, {lent}) }}")
                } else {
                    format!("if {part} == {n} {{ {place} = {} }}", atom(&lent))
                });
            }
            self.set_chosen(var, all(i, var), lent);
        }
        self.keep_group(kept);
        Ok(true)
    }

    /// The text for a variable, or for a part of the tuple in it.
    fn set_chosen(&mut self, var: rustc_hir::HirId, part: Option<(rustc_hir::HirId, usize)>, text: String) {
        match part {
            Some(at) => _ = self.tuple_parts.insert(at, text),
            None => _ = self.vars.insert(var, Var::Text(text)),
        }
    }

    pub fn tuple_part(&self, of: ExprId, i: usize) -> Option<String> {
        let (ExprKind::VarRef { id } | ExprKind::UpvarRef { var_hir_id: id, .. }) = &self.thir[self.peel(of)].kind
        else {
            return None;
        };
        self.tuple_parts.get(&(id.0, i)).cloned()
    }

    /// Whether a `&mut &T` is read, and then only written: to the place that was chosen, as Blood takes
    /// what it refers to for a view of the struct with that place.
    fn only_turned(&self, var: rustc_hir::HirId, init: ExprId) -> bool {
        let thir = &self.thir;
        let names = |e: ExprId| matches!(&thir[self.peel(e)].kind, ExprKind::VarRef { id } if id.0 == var);
        let looks = |e: ExprId| matches!(&thir[self.peel(e)].kind, ExprKind::Deref { arg } if names(*arg));
        let mut writes = Vec::new();
        let (mut all, mut through) = (0, 0);
        for (_, e) in thir.exprs.iter_enumerated() {
            match &e.kind {
                ExprKind::VarRef { id } if id.0 == var => all += 1,
                ExprKind::Deref { arg } if names(*arg) => through += 1,
                ExprKind::Assign { lhs, .. } if looks(*lhs) => writes.push(e.span.source_callsite()),
                ExprKind::Borrow { arg, borrow_kind: rustc_middle::mir::BorrowKind::Mut { .. } } if looks(*arg) => {
                    return false;
                }
                ExprKind::Closure(made) => {
                    let captures = self.tr.tcx.closure_captures(made.closure_id);
                    if captures.iter().any(|c| c.get_root_variable() == var) {
                        return false;
                    }
                }
                _ => {}
            }
        }
        let [write] = writes[..] else { return false };
        let made = self.span(init);
        let again = thir.exprs.iter().any(|e| {
            let at = e.span.source_callsite();
            matches!(e.kind, ExprKind::Loop { .. }) && at.contains(write) && !at.contains(made)
        });
        let late = thir.exprs.iter().any(|e| {
            matches!(&e.kind, ExprKind::VarRef { id } if id.0 == var) && e.span.source_callsite().lo() >= write.hi()
        });
        all == through && !again && !late
    }

    /// `*x = y` for such an `x`.
    pub fn assign_turned(&mut self, lhs: ExprId, rhs: ExprId) -> R<bool> {
        let ExprKind::Deref { arg } = self.thir[self.peel(lhs)].kind else { return Ok(false) };
        let ExprKind::VarRef { id } = &self.thir[self.peel(arg)].kind else { return Ok(false) };
        let Some((chosen, places)) = self.turned.get(&id.0).cloned() else { return Ok(false) };
        let (t, span) = (self.et(rhs), self.span(rhs));
        let value = self.val(rhs)?;
        let value = self.hold(&value, t, "value", span)?;
        let sets: Vec<_> = (places.iter().enumerate())
            .map(|(at, (n, place))| match at + 1 == places.len() {
                true => format!("{{ {place} = {value} }}"),
                false => format!("if {chosen} == {n} {{ {place} = {value} }}"),
            })
            .collect();
        self.push(sets.join(" else "));
        Ok(true)
    }

    /// The `&mut` that this may give.
    fn options(&self, e: ExprId, whole: bool, found: &mut HashMap<ExprId, usize>) -> R<()> {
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
                found.extend(fields.iter().enumerate().filter(|(_, f)| is_mut_ref(self.et(**f))).map(|(i, &f)| (f, i)));
                Ok(())
            }
            ExprKind::Borrow { .. } | ExprKind::VarRef { .. } | ExprKind::Deref { .. } if !whole => {
                found.insert(e, 0);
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

    pub fn is_number_choice(&self, e: ExprId) -> bool {
        let t = self.et(e);
        matches!(self.thir[e].kind, ExprKind::If { .. }) && is_mut_ref(t) && t.peel_refs().is_scalar()
    }

    /// `if a { &mut x } else { &mut y }` for a number, which is in a variable until it goes back.
    pub fn choice_place(&mut self, e: ExprId) -> R<String> {
        let (t, span) = (self.et(e), self.span(e));
        let mut options = HashMap::new();
        self.options(e, false, &mut options)?;
        let choice = Choice {
            thir: self.thir.clone(),
            of: (t, "u8".to_owned()),
            options,
            places: Vec::new(),
            of_part: HashSet::new(),
            known: self.names(),
            refills: self.refills.len(),
            index: None,
        };
        let before = self.out.len();
        let outer = self.choice.replace(choice);
        let done = self.val(e);
        let mut choice = std::mem::replace(&mut self.choice, outer).unwrap();
        let text = done?;
        if let Some(index) = &choice.index {
            self.out.insert(before, format!("let {index}: u64 = 0"));
        }
        let chosen = self.temp("chosen", "u8", &text);
        for place in &mut choice.places {
            *place = self.with_fixed_indices(place);
        }
        let places = choice.places;
        let last = places.len() - 1;
        let label = |n: usize| if n == last { "_".to_owned() } else { n.to_string() };
        let arms: Vec<_> = places.iter().enumerate().map(|(n, place)| format!("{} => {place}", label(n))).collect();
        let shown = self.tr.ty(t.peel_refs(), span)?;
        let lent = self.temp("lent", &shown, &format!("match {chosen} {{\n{}\n}}", arms.join("\n")));
        if !self.reading {
            let back: Vec<_> =
                places.iter().enumerate().map(|(n, p)| format!("{} => {{ {p} = {lent} }}", label(n))).collect();
            let back = format!("match {chosen} {{\n{}\n}}", back.join("\n"));
            self.found_in.insert(back.clone(), places);
            self.refills.push((self.loops.len(), back));
        }
        Ok(lent)
    }

    /// The Blood type of what is chosen, if `t` is that.
    fn choice_type(&self, t: Ty<'tcx>) -> Option<String> {
        self.choice.as_ref().filter(|c| c.of.0 == t).map(|c| c.of.1.clone())
    }

    /// The number of a `&mut` that is chosen here, if this is one.
    pub fn chosen(&mut self, e: ExprId) -> R<Option<String>> {
        if !self.choice.as_ref().is_some_and(|c| Rc::ptr_eq(&c.thir, &self.thir) && c.options.contains_key(&e)) {
            return Ok(None);
        }
        let span = self.span(e);
        let mut choice = self.choice.take().unwrap();
        let place = self.mut_place(e);
        let made = place.and_then(|place| {
            let place = self.with_said_index(place, &mut choice);
            let root = place.split(['.', '[']).next().unwrap_or("");
            let steady = place.split('[').skip(1).all(|p| {
                p.split_once(']').is_some_and(|(at, _)| {
                    is_literal(at) || is_plain_index(at, &choice.known) || Some(at) == choice.index.as_deref()
                })
            });
            let whole = place.split_once('[').map_or(&place[..], |p| p.0);
            if !self.is_path(whole) || !steady || !choice.known.contains(root) || self.refills.len() != choice.refills {
                return no(span, "a choice of a `&mut` that is made here");
            }
            let n = choice.places.iter().position(|p| *p == place).unwrap_or_else(|| {
                choice.places.push(place);
                choice.places.len() - 1
            });
            choice.of_part.insert((choice.options[&e], n));
            Ok(Some(unsuffixed(&format!("{n}u8"))))
        });
        self.choice = Some(choice);
        made
    }
}

/// Whether an index or range is a sum of numbers and variables that are known before the choice.
fn is_plain_index(at: &str, known: &HashSet<String>) -> bool {
    // A name before a parenthesis would be a call.
    let calls = at.match_indices('(').any(|(i, _)| at[..i].ends_with(|c: char| c.is_alphanumeric() || c == '_'));
    !calls
        && at.chars().all(|c| c.is_alphanumeric() || "_. +-()".contains(c))
        && at.split([' ', '+', '-', '(', ')']).flat_map(|p| p.split("..")).all(|word| {
            let root = word.split('.').next().unwrap();
            root.is_empty() || is_literal(root) || known.contains(root)
        })
}

impl Cx<'_, '_> {
    /// The place with a variable for its only index, if that is not known before the choice.
    fn with_said_index(&mut self, place: String, choice: &mut Choice<'_>) -> String {
        let [head, rest] = &place.split('[').collect::<Vec<_>>()[..] else { return place };
        let Some((at, tail)) = rest.split_once(']') else { return place };
        let known = self.is_path(head) && head.split('.').next().is_some_and(|root| choice.known.contains(root));
        if !known || at.contains("..") || is_literal(at) || is_plain_index(at, &choice.known) {
            return place;
        }
        let index = choice.index.get_or_insert_with(|| self.fresh("at")).clone();
        self.push(format!("{index} = {at}"));
        format!("{head}[{index}]{tail}")
    }

    fn with_fixed_indices(&mut self, place: &str) -> String {
        let mut out = String::new();
        let mut rest = place;
        while let Some((head, (at, tail))) = rest.split_once('[').and_then(|(h, t)| Some((h, t.split_once(']')?))) {
            let ends = match at.split_once("..") {
                Some((a, b)) => vec![a, b],
                None => vec![at],
            };
            let mut fixed = Vec::new();
            for end in ends {
                fixed.push(if end.is_empty() || is_literal(end) {
                    end.to_owned()
                } else {
                    let name = self.temp("at", "u64", end);
                    self.fixed.insert(name.clone());
                    name
                });
            }
            out.push_str(&format!("{head}[{}]", fixed.join("..")));
            rest = tail;
        }
        out + rest
    }
}

/// The places that a statement puts a value back into. For an item or part of a list at an index
/// that is not a number, it may be any of the list.
pub fn refilled(line: &str) -> Vec<&str> {
    let chosen = line.starts_with("if ");
    let line = line.split_once("{ ").filter(|_| line.starts_with("if ")).map_or(line, |l| l.1);
    match line.strip_prefix("std.mem.swap(mut ").and_then(|l| l.strip_suffix(") }")) {
        Some(both) => both.split(", mut ").collect(),
        None => {
            let place = line.strip_prefix("std.slice.copy_from(mut ").and_then(|l| l.split_once(", "));
            let place = place.map_or_else(|| line.split(" = ").next().unwrap(), |p| p.0);
            let any = place
                .match_indices('[')
                .find(|(at, _)| chosen && !place[at + 1..].split_once(']').is_some_and(|(index, _)| is_literal(index)));
            vec![&place[..any.map_or(place.len(), |a| a.0)]]
        }
    }
}

/// An `Option<&mut T>` from a function: whether there is one, and its place.
/// The parts of the place that the function works out are in variables.
#[derive(Clone, Default)]
pub struct Sought {
    pub found: String,
    pub how: crate::found::How,
    pub place: Option<String>,
    pub slots: Vec<String>,
    pub known: HashSet<String>,
    pub refills: usize,
}

impl<'tcx> Cx<'_, 'tcx> {
    /// Whether this calls a function of the crate that gives an `Option<&mut T>`.
    pub fn is_local_lookup(&self, e: ExprId) -> bool {
        let t = self.et(e);
        let ExprKind::Call { fun, .. } = &self.thir[self.peel(e)].kind else { return false };
        let ty::FnDef(def, generic) = *self.et(*fun).kind() else { return false };
        self.tr.adt_is(t, "Option")
            && is_mut_ref(generic_first(t))
            && generic
                .no_bound_vars()
                .and_then(|generic| self.resolve(def, generic, self.span(e)).ok())
                .is_some_and(|(def, _)| def.is_local() && !self.tr.tcx.is_constructor(def))
    }

    /// What `mut_lookup` says, for a function of the crate.
    pub fn local_lookup(&mut self, e: ExprId) -> R<(String, String)> {
        let span = self.span(e);
        let inner = self.peel(e);
        let ExprKind::Call { fun, args, .. } = &self.thir.clone()[inner].kind else { unreachable!() };
        let ty::FnDef(def, generic) = *self.et(*fun).kind() else { unreachable!() };
        let (def, generic) = self.resolve(def, generic.no_bound_vars().unwrap(), span)?;
        self.expand_call(def, generic, args, span, |cx, body| {
            if let Err(e) = cx.trial(|cx| cx.found_place(body, span)) {
                let of = generic_first(cx.et(body)).builtin_deref(true).unwrap();
                return if cx.tr.is_copy(of) { cx.found_value(def, body, span) } else { Err(e) };
            }
            cx.found_place(body, span)
        })
    }

    /// The place that the lookup in `body` finds, with the indices in variables.
    fn found_place(&mut self, body: ExprId, span: Span) -> R<(String, String)> {
        // A body that returns early is a loop, outside of which the place is used.
        let mut slots = Vec::new();
        let (lines, found) = self.buffer(|cx| {
            cx.looking(body, |cx, body| {
                if let Some(found) = cx.whole_lookup(body, span)? {
                    return Ok(found);
                }
                let (declared, found, place) = cx.sought_slots(body, span)?;
                slots = declared;
                Ok((found, place))
            })
        })?;
        self.out.extend(slots);
        self.out.extend(lines);
        Ok(found)
    }

    /// The place that `e` finds, with the indices in variables.
    pub fn sought_place(&mut self, e: ExprId, span: Span) -> R<(String, String)> {
        let (lines, (slots, found, place)) = self.buffer(|cx| cx.sought_slots(e, span))?;
        match &mut self.ahead {
            // What the function finds is used after the loop that its returns leave.
            Some((from, ahead)) if !self.loops[*from..].iter().any(|l| l.continues.is_some()) => ahead.extend(slots),
            _ => self.out.extend(slots),
        }
        self.out.extend(lines);
        Ok((found, place))
    }

    /// The same, with the lines that make its variables first.
    fn sought_slots(&mut self, e: ExprId, span: Span) -> R<(Vec<String>, String, String)> {
        let mut sought = Sought { known: self.names(), refills: self.refills.len(), ..Sought::default() };
        sought.found = self.fresh("found");
        let (lines, ()) = self.buffer(|cx| cx.seek(e, &mut sought))?;
        let Some(place) = sought.place else { return no(span, "an `Option<&mut T>` that is never there") };
        let mut slots = vec![format!("let {} = false", sought.found)];
        slots.extend(sought.slots.iter().map(|slot| format!("let {slot}: u64 = 0")));
        self.out.extend(lines);
        Ok((slots, sought.found, place))
    }

    pub fn seek(&mut self, e: ExprId, sought: &mut Sought) -> R<()> {
        let open = self.refills.len();
        self.seek_(e, sought)?;
        self.put_back(open);
        Ok(())
    }

    fn seek_(&mut self, e: ExprId, sought: &mut Sought) -> R<()> {
        let e = self.peel(e);
        let span = self.span(e);
        if !self.is_search(e)
            && let Some((cond, place)) = self.mut_lookup(e)?
        {
            let (lines, ()) = self.buffer(|cx| cx.sought(&place, sought, span))?;
            self.push(format!("if {cond} {}", braces(&lines)));
            return Ok(());
        }
        match &self.thir.clone()[e].kind {
            ExprKind::Block { block } => {
                let block = &self.thir.clone()[*block];
                self.statements(&block.stmts, block.span)?;
                match block.expr {
                    Some(e) => self.seek(e, sought),
                    None => no(span, "a block without a value"),
                }
            }
            ExprKind::If { cond, then, else_opt: Some(other), .. } => {
                let vars = self.vars.clone();
                let Some(cond) = self.cond(*cond)? else { return no(span, "a condition that takes steps") };
                let (yes, ()) = self.buffer(|cx| cx.seek(*then, sought))?;
                self.vars = vars;
                let (other, ()) = self.buffer(|cx| cx.seek(*other, sought))?;
                let other = if other.is_empty() { String::new() } else { format!(" else {}", braces(&other)) };
                self.push(format!("if {cond} {}{other}", braces(&yes)));
                Ok(())
            }
            ExprKind::Match { match_source: rustc_hir::MatchSource::Normal, .. } => self.seek_match(e, sought),
            ExprKind::Call { args, .. } if self.lookup_call(e).is_some_and(|(name, _)| name == "Option::filter") => {
                self.seek_filter(args, sought, span)
            }
            ExprKind::Call { args, .. }
                if self.lookup_call(e).is_some_and(|(name, _)| name == "Option::map")
                    && self.is_mut_lookup(args[0]) =>
            {
                self.seek_map(args, sought, span)
            }
            ExprKind::Call { args, .. } if self.lookup_call(e).is_some_and(|(name, _)| name == "Option::map") => {
                self.seek_known(args, sought, span)
            }
            ExprKind::Call { args, .. } if self.is_search(e) => match self.lookup_call(e).unwrap().0.as_str() {
                "Iterator::find" => self.seek_first(args, sought, span),
                name => self.seek_then(args, name == "Option::map", sought, span),
            },
            ExprKind::Adt(adt) if adt.fields.is_empty() => Ok(()),
            ExprKind::Adt(adt) => {
                let place = self.lent_item(adt.fields[0].expr)?;
                self.sought(&place, sought, span)
            }
            ExprKind::Call { args, .. } if args.len() == 1 && self.is_some(e) => {
                let place = self.lent_item(args[0])?;
                self.sought(&place, sought, span)
            }
            _ => no(span, "this way to make an `Option<&mut T>`"),
        }
    }

    /// Keep where the place is that was found.
    pub fn sought(&mut self, place: &str, sought: &mut Sought, span: Span) -> R<()> {
        if self.found_here(place, sought) {
            return Ok(());
        }
        let mut lines = Vec::new();
        let mut shape = String::new();
        let mut rest = place;
        let mut used = 0;
        while let Some(open) = rest.find('[') {
            let close = crate::exprs::bracket(rest, open);
            shape.push_str(&rest[..=open]);
            let ends: Vec<&str> = rest[open + 1..close].split("..").collect();
            let range = ends.len() == 2;
            let mut texts = Vec::new();
            for end in ends {
                // Another arm can have a variable there.
                if is_literal(end) && !sought.found.is_empty() {
                    texts.push(end.to_owned());
                    continue;
                }
                let end = match end {
                    "" if texts.is_empty() => "0".to_owned(),
                    "" => format!("{}{}.len()", &place[..place.len() - rest.len()], &rest[..open]),
                    end => end.to_owned(),
                };
                if sought.slots.len() == used {
                    let slot = self.fresh("place");
                    sought.slots.push(slot);
                }
                let slot = &sought.slots[used];
                used += 1;
                lines.push(format!("{slot} = {end}"));
                texts.push(slot.clone());
            }
            if range {
                // Rust checks the range where it is taken.
                let base = format!("{}{}", &place[..place.len() - rest.len()], &rest[..open]);
                let [low, high] = &texts[..] else { unreachable!() };
                lines.push(format!("rs.check_range({low}, {high}, {base}.len())"));
            }
            shape.push_str(&texts.join(".."));
            rest = &rest[close..];
        }
        shape.push_str(rest);
        let root = place.split(['.', '[']).next().unwrap_or("");
        let same = sought.place.as_ref().is_none_or(|p| *p == shape);
        if !same || !sought.known.contains(root) || self.refills.len() != sought.refills {
            let what =
                if sought.found.is_empty() { "a `&mut` to one of" } else { "an `Option<&mut T>` to a place made in" };
            let rest = if sought.found.is_empty() { "several places" } else { "a function" };
            return no(span, format!("{what} {rest}"));
        }
        sought.place = Some(shape);
        self.out.extend(lines);
        if !sought.found.is_empty() {
            self.push(format!("{} = true", sought.found));
        }
        Ok(())
    }

    /// `lookup.ok_or_else(error)?` or `lookup.context(text)?` for a `&mut`: the place.
    pub fn mut_or_error(&mut self, e: ExprId, span: Span) -> R<Option<String>> {
        let Some((name, args)) = self.lookup_call(e) else { return Ok(None) };
        let lazy = match name.as_str() {
            "Option::ok_or" | "Context::context" => false,
            "Option::ok_or_else" | "Context::with_context" => true,
            _ => return Ok(None),
        };
        let looked = self.et(args[0]);
        if !self.tr.adt_is(looked, "Option") || !is_mut_ref(generic_first(looked)) && self.split_end(args[0]).is_none()
        {
            return Ok(None);
        }
        let ExprKind::Call { fun, .. } = self.thir[self.peel(e)].kind else { return Ok(None) };
        let ty::FnDef(_, generic) = *self.et(fun).kind() else { return Ok(None) };
        let context = name.starts_with("Context::").then(|| generic.no_bound_vars().unwrap().type_at(3));
        let ty::Adt(_, parts) = self.et(e).kind() else { return Ok(None) };
        let from = parts.type_at(1);
        let Some(ty::Adt(_, output)) = self.output().map(|t| t.kind()) else { return Ok(None) };
        let to = output.type_at(1);
        // `ok_or` and `context` make their argument in any case.
        let ready = |cx: &mut Self| {
            if lazy {
                return Ok(None);
            }
            let (text, given) = (cx.val(args[1])?, context.unwrap_or(from));
            let name = cx.hold(&text, given, "error", span)?;
            Ok(Some(cx.passed(&name, given)))
        };
        let fail = |cx: &mut Self, ready: &Option<String>| {
            let made = cx.buffer(|cx| {
                let error = match ready {
                    Some(error) => error.clone(),
                    None => {
                        let clo = cx.closure_of(args[1])?;
                        cx.apply(&clo, Vec::new(), span)?
                    }
                };
                let error = match context {
                    Some(of) => {
                        let (text, cause) = cx.cause_of(&error, of, span)?;
                        format!("rs.Error.msg({text}, {cause})")
                    }
                    None => error,
                };
                let error = if from == to { error } else { cx.convert(&error, from, to, span)? };
                cx.return_(Some(format!(".Err({error})")), span)
            })?;
            Ok(made.0)
        };
        if let Some(arg) = self.as_mut_arg(args[0]) {
            let of = self.et(arg).peel_refs();
            if !self.tr.adt_is(of, "Option") {
                return Ok(None);
            }
            let place = self.mut_place(arg)?;
            let place = self.settled_place(&place)?;
            let ready = ready(self)?;
            let lines = fail(self, &ready)?;
            return self.lend(&place, generic_first(of), lines, span).map(Some);
        }
        if (lazy || !self.effects(args[1])) && self.is_local_lookup(args[0]) {
            let ready = ready(self)?;
            if let Some(place) = self.found_payload(args[0], &|cx, _| fail(cx, &ready))? {
                return Ok(Some(place));
            }
        }
        let Some((cond, place)) = self.mut_lookup(args[0])? else { return Ok(None) };
        let ready = ready(self)?;
        let lines = fail(self, &ready)?;
        self.push(format!("if !({cond}) {}", braces(&lines)));
        Ok(Some(place))
    }

    /// `x.as_mut().is_some_and(f)`, or that on a lookup.
    pub fn mut_is_some_and(&mut self, args: &[ExprId], span: Span) -> R<Option<String>> {
        if !is_mut_ref(generic_first(self.et(args[0]))) || !self.tr.adt_is(self.et(args[0]), "Option") {
            return Ok(None);
        }
        let by_mut = generic_first(self.et(args[0]));
        let open = self.refills.len();
        if let Some((cond, place)) = self.mut_lookup(args[0])? {
            let clo = self.closure_of(args[1])?;
            let holds = self.temp("holds", "bool", "false");
            let (lines, ()) = self.buffer(|cx| {
                let open = cx.refills.len();
                let text = cx.apply(&clo, vec![(place, by_mut)], span)?;
                cx.push(format!("{holds} = {text}"));
                cx.put_back(open);
                Ok(())
            })?;
            self.push(format!("if {cond} {}", braces(&lines)));
            self.put_back(open);
            return Ok(Some(holds));
        }
        let Some(arg) = self.as_mut_arg(args[0]) else { return Ok(None) };
        let of = self.et(arg).peel_refs();
        let item = generic_first(of);
        if item.is_ref() || self.tr.holds_view(item) {
            return no(span, format!("`is_some_and` with a `&mut {item}`"));
        }
        let place = self.mut_place(arg)?;
        let place = self.settled_place(&place)?;
        let whole = match () {
            () if self.tr.is_copy(of) => place.clone(),
            () if place.contains('[') => format!("move std.mem.replace(mut {place}, .None)"),
            () => format!("move {place}"),
        };
        let clo = self.closure_of(args[1])?;
        let shown = self.tr.ty(item, span)?;
        let holds = self.temp("holds", "bool", "false");
        let part = self.fresh("part");
        let (lines, ()) = self.buffer(|cx| {
            let given = cx.passed(&part, item);
            let lent = cx.temp("lent", &shown, &given);
            let back = format!("{place} = .Some({})", cx.passed(&lent, item));
            cx.with_refill(back.clone(), |cx| {
                let open = cx.refills.len();
                let text = cx.apply(&clo, vec![(lent, by_mut)], span)?;
                cx.push(format!("{holds} = {text}"));
                cx.put_back(open);
                Ok(())
            })?;
            cx.push(back);
            Ok(())
        })?;
        self.push(format!("match {whole} {{\n.Some({part}) => {}\n.None => {{ {place} = .None }}\n}}", braces(&lines)));
        Ok(Some(holds))
    }

    /// `let (a, b) = f(x)` for a function or closure whose tuple has a `&mut` in it.
    pub fn bind_lent_tuple(&mut self, pat: &Pat<'tcx>, init: ExprId) -> R<bool> {
        let ty::Tuple(ts) = self.et(init).kind() else { return Ok(false) };
        let PatKind::Leaf { subpatterns } = &pat.kind else { return Ok(false) };
        let ExprKind::Call { fun, args, .. } = &self.thir.clone()[self.peel(init)].kind else { return Ok(false) };
        if !ts.iter().any(is_mut_ref) {
            return Ok(false);
        }
        let span = self.span(init);
        let parts = if let Some((clo, given)) = self.called(*fun, args, span)? {
            self.apply_with(&clo, given, span, |cx, body| cx.lent_parts(body))?
        } else {
            let ty::FnDef(def, generic) = *self.et(*fun).kind() else { return Ok(false) };
            let (def, generic) = self.resolve(def, generic.no_bound_vars().unwrap(), span)?;
            if !def.is_local() {
                return Ok(false);
            }
            self.expand_call(def, generic, args, span, |cx, body| cx.lent_parts(body))?
        };
        for sub in subpatterns {
            let i = sub.field.as_usize();
            self.bind(&sub.pattern, &parts[i], ts[i])?;
        }
        Ok(true)
    }

    /// The parts of the tuple at the end of a body. Each is a place, or in a variable.
    fn lent_parts(&mut self, body: ExprId) -> R<Vec<String>> {
        let e = self.peel(body);
        let span = self.span(e);
        if crate::exprs::has_return(&self.thir) {
            return no(span, "a `&mut` that a function returns early");
        }
        match &self.thir.clone()[e].kind {
            ExprKind::Block { block } => {
                let block = &self.thir.clone()[*block];
                self.statements(&block.stmts, block.span)?;
                match block.expr {
                    Some(e) => self.lent_parts(e),
                    None => no(span, "a block without a value"),
                }
            }
            ExprKind::Tuple { fields } => {
                let mut parts = Vec::new();
                for &field in fields {
                    let t = self.et(field);
                    if is_mut_ref(t) {
                        let place = self.lent_item(field)?;
                        parts.push(self.settled_place(&place)?);
                    } else {
                        let text = self.val(field)?;
                        let shown = self.tr.ty(t, span)?;
                        let name = self.temp("part", &shown, &text);
                        parts.push(self.passed(&name, t));
                    }
                }
                Ok(parts)
            }
            _ => no(span, "a `&mut` inside a returned value"),
        }
    }

    /// `f as fn(A) -> B`
    pub fn fn_pointer(&mut self, source: ExprId, t: Ty<'tcx>, span: Span) -> R<String> {
        let clo = self.closure_of(source)?;
        self.pointer_text(&clo, t, span)
    }

    /// Whether this is in the text of a function value, which has no variables to refer to.
    pub fn in_function_value(&self) -> bool {
        self.tables.get("no bytes").is_some_and(|name| name == NO_BYTES)
    }

    fn pointer_text(&mut self, clo: &Clo<'tcx>, t: Ty<'tcx>, span: Span) -> R<String> {
        let (inputs, output) = self.closure_sig(clo, span)?;
        if inputs.iter().chain([&output]).any(|t| self.tr.is_iterator(*t)) || self.tr.lends(output) {
            return no(span, "a pointer to a function without a Blood type");
        }
        if let Clo::Item { def, args } = clo {
            let (found, args) = self.resolve(*def, args, span)?;
            if found.is_local()
                && !self.tr.tcx.is_constructor(found)
                && !self.tr.copies_text(found)
                && !self.tr.moves_lent(found)
            {
                let name = self.tr.instance(found, args);
                let name = self.as_pointer(name, found, t, &inputs, output, span)?;
                self.calls.insert(name.clone());
                return Ok(name);
            }
        }
        if inputs.iter().any(|&t| self.tr.carries(t)) {
            return no(span, "a closure that takes a struct with a `&mut` field");
        }
        // It captures nothing, so this can't be a variable of the function.
        let outside = self.tables.insert("no bytes".into(), NO_BYTES.into());
        let text = self.closure_text(clo, span);
        self.tables.remove("no bytes");
        self.tables.extend(outside.map(|name| ("no bytes".to_owned(), name)));
        text
    }

    /// The function that a variable stands for, as a value.
    pub fn known_pointer(&mut self, e: ExprId) -> R<Option<String>> {
        let ExprKind::VarRef { id } = &self.thir[e].kind else { return Ok(None) };
        match self.vars.get(&id.0).cloned() {
            Some(Var::Closure(clo)) if self.et(e).is_fn_ptr() => {
                self.pointer_text(&clo, self.et(e), self.span(e)).map(Some)
            }
            _ => Ok(None),
        }
    }

    /// A variable that never holds another function than this one stands for it.
    pub fn bind_pointer(&mut self, pat: &Pat<'tcx>, init: ExprId) -> R<bool> {
        let PatKind::Binding { mode, var, subpattern: None, .. } = &pat.kind else { return Ok(false) };
        let ExprKind::PointerCoercion { source, .. } = self.thir[self.peel(init)].kind else { return Ok(false) };
        if !self.et(init).is_fn_ptr() || !mode.1.is_not() || !matches!(mode.0, ByRef::No) {
            return Ok(false);
        }
        let clo = self.closure_of(source)?;
        self.vars.insert(var.0, Var::Closure(clo));
        Ok(true)
    }

    /// `(x.f)(a)` through a function pointer.
    pub fn call_pointer(&mut self, fun: ExprId, args: &[ExprId], span: Span) -> R<String> {
        let t = self.et(fun);
        let ty::FnPtr(..) = t.kind() else { return no(span, "a call through this value") };
        let sig = self.tr.tcx.instantiate_bound_regions_with_erased(t.fn_sig(self.tr.tcx));
        let inputs = sig.inputs().to_vec();
        if let ExprKind::VarRef { id } = &self.thir[self.peel(fun)].kind
            && let Some(Var::Closure(clo)) = self.vars.get(&id.0).cloned()
        {
            let mut texts = self.operands(args, |cx, i, e| cx.arg(e, inputs[i]))?;
            self.copied_beside(args, &mut texts, &inputs);
            let texts = texts.into_iter().map(|t| t.strip_prefix("mut ").map(str::to_owned).unwrap_or(t));
            return self.apply(&clo, texts.zip(inputs).collect(), span);
        }
        let shown = self.tr.ty(t, span)?;
        let text = self.val(fun)?;
        // The pointer is read before the arguments change what holds it.
        let run = self.temp("run", &shown, &text);
        let mut texts = self.operands(args, |cx, i, e| cx.arg(e, inputs[i]))?;
        self.copied_beside(args, &mut texts, &inputs);
        for (i, (text, &t)) in texts.iter_mut().zip(&inputs).enumerate() {
            if self.tr.pointer_looks(self.et(fun), i) && !is_literal(text) && !text.starts_with('"') {
                *text = format!("rs.own_text({text})");
            } else if self.tr.pointer_moves(&inputs, t) && self.is_path(text) {
                *text = self.copy_of(text);
            }
        }
        let texts = self.beside_args(texts, &inputs, span)?;
        Ok(format!("{run}({})", texts.join(", ")))
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// `match` on an `Option<&mut T>` from a container: the lookup is made once, and then one `if` follows the other.
    pub fn match_lookup(
        &mut self,
        scrutinee: ExprId,
        arms: &[crate::pats::Arm<'_, 'tcx>],
        discard: bool,
        e: ExprId,
    ) -> R<String> {
        let span = self.span(e);
        let of = self.et(e);
        let shown = if discard { "()".to_owned() } else { self.never_type(of, span)? };
        let Some((cond, place)) = self.mut_lookup(scrutinee)? else { return no(span, "this lookup") };
        let there = if self.is_path(&cond) { cond } else { self.temp("there", "bool", &cond) };
        let item = generic_first(self.et(scrutinee).peel_refs());
        let place = match crate::exprs::split_slice(&place) {
            None => self.settled_place(&place)?,
            Some((base, low, high)) => {
                let low = if low.is_empty() { "0".to_owned() } else { low };
                let high = if high.is_empty() { format!("{base}.len()") } else { high };
                let low = self.temp("low", "u64", &format!("if {there} {{ {low} }} else {{ 0 }}"));
                let high = self.temp("high", "u64", &format!("if {there} {{ {high} }} else {{ 0 }}"));
                format!("{base}[{low}..{high}]")
            }
        };
        self.lookup_arms(&there, &place, item, arms, discard, &shown)
    }

    fn lookup_arms(
        &mut self,
        there: &str,
        place: &str,
        item: Ty<'tcx>,
        arms: &[crate::pats::Arm<'_, 'tcx>],
        discard: bool,
        shown: &str,
    ) -> R<String> {
        let Some(((pat, guard, body), rest)) = arms.split_first() else {
            return Ok(format!("rs.panic<{shown}>(\"unreachable\")"));
        };
        let vars = self.vars.clone();
        let mut conds = Vec::new();
        let (pat, _) = crate::pats::deref(pat, item);
        match &pat.kind {
            PatKind::Wild => {}
            PatKind::Variant { subpatterns, .. } => match subpatterns.first() {
                None => conds.push(format!("!{there}")),
                Some(sub) => {
                    conds.push(there.to_owned());
                    match &sub.pattern.kind {
                        PatKind::Wild | PatKind::Binding { subpattern: None, .. } => {
                            // Without the item, its place has bounds that hold, and is not used.
                            self.bind(&sub.pattern, place, item)?;
                        }
                        PatKind::Leaf { .. } if crate::fallible::ends(place).is_some() => {
                            self.bind(&sub.pattern, place, item)?;
                        }
                        // Its parts are places, and nothing is read before the condition holds.
                        PatKind::Leaf { .. } | PatKind::Deref { .. }
                            if crate::pats::irrefutable(&sub.pattern)
                                && self.is_path(place)
                                && self.buffer(|cx| cx.bind(&sub.pattern, place, item))?.0.is_empty() => {}
                        _ => return no(pat.span.source_callsite(), "a pattern inside a `&mut` that was looked up"),
                    }
                }
            },
            _ => return no(pat.span.source_callsite(), "this pattern on a lookup"),
        }
        if let Some(guard) = guard {
            conds.push(self.guard(*guard)?);
        }
        let mut lines = self.body(*body, discard)?;
        self.vars = vars;
        if conds.is_empty() {
            return Ok(lines.join("\n"));
        }
        // Rust has shown that the last arm matches.
        if rest.is_empty() && guard.is_none() {
            return Ok(lines.join("\n"));
        }
        let (mut other, last) = self.buffer(|cx| cx.lookup_arms(there, place, item, rest, discard, shown))?;
        if !last.is_empty() {
            other.push(last);
        }
        if lines.is_empty() && discard {
            lines.push("()".into());
        }
        let other = if other.is_empty() { String::new() } else { format!(" else {}", braces(&other)) };
        Ok(format!("if {} {}{other}", conds.join(" && "), braces(&lines)))
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// `x.take_if(test).map(f)` for an `x` that holds a reference. Blood keeps no
    /// part of it, so `f` gets a copy before `x` is emptied. It cannot tell.
    /// Blood refuses a `test` that changes the item.
    pub fn map_taken(&mut self, args: &[ExprId], output: Ty<'tcx>, span: Span) -> R<Option<String>> {
        let Some((name, taken)) = self.lookup_call(args[0]) else { return Ok(None) };
        let of = self.et(args[0]);
        if name != "Option::take_if" || self.tr.is_copy(of) || !self.tr.holds_view(of) {
            return Ok(None);
        }
        let place = self.mut_place(taken[0])?;
        let place = self.settled_place(&place)?;
        let test = self.closure_of(taken[1])?;
        let given = self.closure_sig(&test, span)?.0[0];
        let item = self.fresh("item");
        let (mut lines, holds) = self.buffer(|cx| cx.apply(&test, vec![(item.clone(), given)], span))?;
        lines.push(holds);
        let found = format!("match {place} {{\n.Some({item}) => {}\n.None => false\n}}", braces(&lines));
        let takes = self.temp("takes", "bool", &found);
        let shown = self.tr.ty(output, span)?;
        let mapped = self.temp("mapped", &shown, ".None");
        let f = self.closure_of(args[1])?;
        let (item, whole) = (self.fresh("item"), generic_first(of));
        let ty::Tuple(parts) = whole.kind() else {
            return no(span, "`take_if` of a value that holds a reference");
        };
        let parts: Vec<String> = (parts.iter().enumerate())
            .map(|(i, t)| if self.tr.is_copy(t) { format!("{item}.{i}") } else { format!("{item}.{i}.clone()") })
            .collect();
        let (lines, ()) = self.buffer(|cx| {
            let made = cx.apply(&f, vec![(format!("({})", parts.join(", ")), whole)], span)?;
            cx.push(format!("{mapped} = .Some({})", unsuffixed(&made)));
            Ok(())
        })?;
        self.push(format!(
            "if {takes} {{\nmatch {place} {{\n.Some({item}) => {}\n.None => {{}}\n}}\n{place} = .None\n}}",
            braces(&lines)
        ));
        Ok(Some(format!("move {mapped}")))
    }
}
