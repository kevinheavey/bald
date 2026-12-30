//! Iterators that are made of others and kept in variables: a `flat_map`, and a struct of the crate
//! with an iterator in a field, such as `struct Effective<I> { assignments: I, seen: .. }`.
//!
//! The first has the position of its outer iterator, the outer item that it is at, and the position
//! within the items of that. Each step makes the inner iterator again from the outer item, for Blood
//! ties an item to the variable of the list that it is read from. The struct has no Blood value, for its type
//! would need one of the iterator: each field is a variable or an iterator in variables, and its
//! methods are written out where they are called.
use crate::exprs::{Clo, Cx, Env, Var, braces, has_return, is_literal, thir_of};
use crate::iters::{Pipe, Src, Stage};
use crate::tr::{R, Tr, no};
use rustc_middle::thir::{ExprId, ExprKind, PatKind};
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

/// The place of a `flat_map` within the items of one outer item.
#[derive(Clone)]
pub struct Within<'tcx> {
    /// An `Option` of the outer item, and its type.
    pub row: (String, String),
    /// The position: variables with their types and what they start with.
    pub state: Vec<(String, String, String)>,
    /// The name for the outer item, and the statements that make the inner iterator of it.
    pub item: String,
    pub enter: Vec<String>,
    /// What remembers that a single value was given: the flag, and the value's variable.
    pub given: Vec<(String, String)>,
    pub inner: Pipe<'tcx>,
}

/// A field of a struct that has an iterator in it.
#[derive(Clone)]
pub enum Kept<'tcx> {
    Pipe(Pipe<'tcx>),
    Place(String),
}

/// `text` with another name for a variable. Text in quotes stays.
fn renamed(text: &str, from: &str, to: &str) -> String {
    let part = |c: char| c.is_alphanumeric() || c == '_';
    let (mut out, mut at, mut quoted) = (String::new(), 0, false);
    while let Some(c) = text[at..].chars().next() {
        if quoted && c == '\\' {
            let end = at + 1 + text[at + 1..].chars().next().map_or(0, char::len_utf8);
            out.push_str(&text[at..end]);
            at = end;
            continue;
        }
        quoted ^= c == '"';
        if quoted || !part(c) {
            out.push(c);
            at += c.len_utf8();
            continue;
        }
        let end = text[at..].find(|c| !part(c)).map_or(text.len(), |n| at + n);
        let word = &text[at..end];
        // A field of the same name is another thing.
        let field = text[..at].ends_with('.') && !text[..at].ends_with("..");
        out.push_str(if word == from && !field { to } else { word });
        at = end;
    }
    out
}

/// The texts of an iterator that can be kept within another. `None` if it is of another kind.
fn texts<'p>(pipe: &'p mut Pipe<'_>) -> Option<Vec<&'p mut String>> {
    let mut found = Vec::new();
    for stage in &mut pipe.stages {
        match stage {
            Stage::Map(clo, _) | Stage::Filter(clo) | Stage::FilterMap(clo, _) => match clo {
                Clo::Item { .. } => {}
                Clo::Inline { env, .. } => {
                    for var in std::rc::Rc::make_mut(env).values_mut() {
                        if let Var::Text(text) = var {
                            found.push(text);
                        }
                    }
                }
                Clo::Param { .. } | Clo::Runs { .. } => return None,
            },
            Stage::Enumerate(at, _) => found.push(at),
            Stage::Cloned | Stage::Lent => {}
            _ => return None,
        }
    }
    match &mut pipe.src {
        Src::Slice { base, lo, hi, .. } => found.extend([base, lo, hi]),
        Src::Range { lo, hi, open, .. } => found.extend([lo, hi, open]),
        Src::Maybe { value } => found.push(value),
        Src::Chain(a, b) => {
            found.extend(texts(a)?);
            found.extend(texts(b)?);
        }
        _ => return None,
    }
    Some(found)
}

/// The variables of an iterator that a step changes: numbers, and `Option`s that it empties.
fn moving(pipe: &Pipe<'_>, positions: &mut Vec<String>, values: &mut Vec<String>) -> bool {
    positions.extend(pipe.stages.iter().filter_map(|s| match s {
        Stage::Enumerate(at, _) => Some(at.clone()),
        _ => None,
    }));
    match &pipe.src {
        Src::Slice { lo, back: false, .. } | Src::Range { lo, back: false, inclusive: false, .. } => {
            positions.push(lo.clone());
        }
        Src::Maybe { value } => values.push(value.clone()),
        Src::Chain(a, b) => return moving(a, positions, values) && moving(b, positions, values),
        _ => return false,
    }
    true
}

impl<'tcx> Tr<'tcx> {
    /// Whether this is a struct of the crates that is an iterator and has one in a field.
    pub fn keeps_iterator(&self, t: Ty<'tcx>) -> bool {
        let ty::Adt(def, args) = t.kind() else { return false };
        def.is_struct()
            && def.did().is_local()
            && args.types().any(|t| self.is_iterator(t))
            && def.non_enum_variant().fields.iter().any(|f| {
                let t = self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
                !t.is_ref() && self.is_iterator(t) && !self.stored_iterator(t)
            })
            && self
                .tcx
                .get_diagnostic_item(rustc_span::sym::Iterator)
                .is_some_and(|id| self.tcx.non_blanket_impls_for_ty(id, t).next().is_some())
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// Whether what a closure makes of an item stays the same.
    fn repeats(&mut self, clo: &Clo<'tcx>) -> bool {
        let reads = match clo {
            Clo::Inline { def, .. } => self.tr.tcx.closure_captures(*def).iter().any(|c| self.tr.changes(c.place.ty())),
            Clo::Item { .. } => false,
            Clo::Param { .. } | Clo::Runs { .. } => true,
        };
        !reads && !self.closure_acts(clo)
    }

    /// Give a `flat_map` a position within its inner iterators. The outer one has its own.
    pub fn settle_flat(&mut self, pipe: &mut Pipe<'tcx>) -> R<()> {
        let span = rustc_span::DUMMY_SP;
        let gap = "keeping this iterator in a variable";
        let Src::Flat(outer, clo) = pipe.src.clone() else { return no(span, gap) };
        let plain = |cx: &Self, t: Ty<'tcx>| cx.tr.is_copy(t) && !cx.tr.changes(t);
        if !outer.is_fused() || !plain(self, pipe.from) || !plain(self, outer.item) {
            return no(span, gap);
        }
        if clo.as_ref().is_some_and(|clo| !self.repeats(clo)) {
            return no(span, format!("{gap}, with a closure that does more than give a value"));
        }
        let item = self.fresh("item");
        let (mut enter, mut inner) = self.buffer(|cx| {
            let mut inner = match &clo {
                Some(clo) => cx.flat_inner(clo, item.clone(), outer.item, span)?,
                None => cx.item_pipe(item.clone(), outer.item, span)?,
            };
            if inner.live {
                return no(span, gap);
            }
            cx.settle(&mut inner)?;
            Ok(inner)
        })?;
        let (mut positions, mut values) = (Vec::new(), Vec::new());
        if !inner.is_fused() || !moving(&inner, &mut positions, &mut values) || texts(&mut inner).is_none() {
            return no(span, gap);
        }
        let mut state = Vec::new();
        for name in positions {
            let start = format!("let {name}: ");
            let Some(at) = enter.iter().position(|l| l.starts_with(&start)) else { return no(span, gap) };
            let line = enter.remove(at);
            let Some((t, value)) = line[start.len()..].split_once(" = ").filter(|(_, v)| is_literal(v)) else {
                return no(span, gap);
            };
            // The other statements run again when the position has moved, and mean where it started.
            for line in &mut enter {
                *line = renamed(line, &name, value).replace(" = 0 + ", " = ");
            }
            state.push((name, t.to_owned(), value.to_owned()));
        }
        let mut given = Vec::new();
        for value in values {
            let flag = self.fresh("given");
            enter.push(format!("if {flag} {{ {value} = .None }}"));
            state.push((flag.clone(), "bool".into(), "false".into()));
            given.push((flag, value));
        }
        let shown = format!("Option<{}>", self.tr.ty(outer.item, span)?);
        let row = (self.temp("row", &shown, ".None"), shown);
        for (name, t, value) in &state {
            self.push(format!("let {name}: {t} = {value}"));
        }
        pipe.src = Src::Within(outer, Box::new(Within { row, state, item, enter, given, inner }));
        Ok(())
    }

    /// The next item of a `flat_map`, as an `Option`.
    pub fn next_within(&mut self, outer: &Pipe<'tcx>, within: &Within<'tcx>, from: Ty<'tcx>, span: Span) -> R<String> {
        let shown = self.tr.ty(from, span)?;
        let (done, again) = (self.made(), self.made());
        let row = &within.row.0;
        let text = self.enclosed("loop", vec![done], Some(again), Some(&format!("Option<{shown}>")), |cx| {
            let (mut lines, next) = cx.buffer(|cx| {
                cx.out.extend(within.enter.iter().cloned());
                cx.pull(&within.inner, false, span)
            })?;
            lines.extend(within.given.iter().map(|(flag, value)| format!("{flag} = {value} is .None")));
            lines.push(format!("if {next} is .Some(_) {{ break {next} }}"));
            cx.push(format!("if {row} is .Some({}) {}", within.item, braces(&lines)));
            let next = cx.pull(outer, false, span)?;
            cx.push(format!("{row} = {next}"));
            cx.push(format!("if {row} is .None {{ break .None }}"));
            for (name, _, value) in &within.state {
                cx.push(format!("{name} = {value}"));
            }
            Ok(())
        })?;
        let name = self.fresh("found");
        self.push(format!("let {name}: Option<{shown}> = {text}"));
        Ok(name)
    }

    /// A position of its own for the copy of a kept `flat_map`.
    pub fn copy_within(&mut self, pipe: &mut Pipe<'tcx>, span: Span) -> R<()> {
        match &mut pipe.src {
            Src::Within(_, within) => {
                let row = self.temp("row", &within.row.1, &within.row.0);
                within.row.0 = row;
                for (name, t, _) in &mut within.state {
                    let hint = name.trim_end_matches(|c: char| c.is_ascii_digit() || c == '_').to_owned();
                    let copy = self.temp(if hint.is_empty() { "at" } else { &hint }, t, name);
                    for line in &mut within.enter {
                        *line = renamed(line, name, &copy);
                    }
                    for (flag, _) in &mut within.given {
                        *flag = renamed(flag, name, &copy);
                    }
                    let Some(used) = texts(&mut within.inner) else { return no(span, "copying this iterator") };
                    for text in used {
                        *text = renamed(text, name, &copy);
                    }
                    *name = copy;
                }
                Ok(())
            }
            Src::Zip(a, b) | Src::Chain(a, b) => {
                self.copy_within(a, span)?;
                self.copy_within(b, span)
            }
            Src::Peek { inner, .. } => self.copy_within(inner, span),
            _ => Ok(()),
        }
    }

    /// `Effective { assignments, seen: .. }`
    pub fn struct_pipe(&mut self, e: ExprId) -> R<Pipe<'tcx>> {
        let (span, t) = (self.span(e), self.et(e));
        let thir = self.thir.clone();
        let (ExprKind::Adt(adt), ty::Adt(def, args)) = (&thir[self.peel(e)].kind, t.kind()) else {
            return no(span, format!("an iterator of type `{t}` here"));
        };
        let tcx = self.tr.tcx;
        if !matches!(adt.base, rustc_middle::thir::AdtExprBase::None)
            || self.tr.dropped(t) != crate::host::Dropped::Never
        {
            return no(span, format!("making a `{t}` like this"));
        }
        let mut fields: Vec<Option<Kept<'tcx>>> = def.non_enum_variant().fields.iter().map(|_| None).collect();
        for field in &adt.fields {
            let of = self.et(field.expr);
            let name = def.non_enum_variant().fields[field.name].name;
            let kept = if self.tr.is_iterator(of) && !self.tr.stored_iterator(of) {
                let mut pipe = self.pipeline(field.expr)?;
                self.settle(&mut pipe)?;
                Kept::Pipe(pipe)
            } else {
                let value = self.val(field.expr)?;
                let shown = self.tr.ty(of, span)?;
                Kept::Place(self.temp(name.as_str(), &shown, &value))
            };
            fields[field.name.as_usize()] = Some(kept);
        }
        let _ = args;
        let next = tcx.lang_items().next_fn().unwrap();
        let (def, args) = self.resolve(next, tcx.mk_args(&[t.into()]), span)?;
        let item = self.item_of(t);
        let fields = std::rc::Rc::new(fields.into_iter().map(Option::unwrap).collect());
        Ok(Pipe { src: Src::Fields { fields, def, args }, stages: Vec::new(), item, from: item, live: true })
    }

    /// A field of a struct with an iterator in it.
    pub fn kept_field(&mut self, lhs: ExprId, field: usize) -> Option<Kept<'tcx>> {
        match self.pipe_place(lhs)?.src {
            Src::Fields { fields, .. } => fields.get(field).cloned(),
            _ => None,
        }
    }

    /// The next item of such a struct: its `next` written out.
    pub fn next_of_fields(&mut self, pipe: &Pipe<'tcx>, span: Span) -> R<String> {
        let Src::Fields { def, args, .. } = &pipe.src else { unreachable!() };
        let (def, args) = (*def, *args);
        let whole = Pipe { stages: Vec::new(), item: pipe.from, ..pipe.clone() };
        let gap = "a `next` like this for a struct with an iterator in it";
        if self.expanding.contains(&def) {
            return no(span, "a recursive function that takes an iterator");
        }
        let (thir, body) = thir_of(self.tr, def.expect_local())?;
        let param = thir.params.iter().next().and_then(|p| p.pat.as_ref());
        let Some(PatKind::Binding { var, subpattern: None, .. }) = param.map(|p| &p.kind) else {
            return no(span, gap);
        };
        let vars = Env::from([(var.0, Var::Pipe(whole))]);
        let output = self.tr.signature(def, args).output();
        self.expanding.push(def);
        let done = self.inside(thir, args, vars, |cx| {
            let returns = has_return(&cx.thir);
            cx.expanded(body, returns, output, span)
        });
        self.expanding.pop();
        done
    }
}
