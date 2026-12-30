//! `f(..)?` where a function of the crate gives a `Result<&mut T, E>`. The
//! function is written out in the caller, whose `return` its errors take.
use crate::exprs::{Cx, Var, braces, inner, split_slice};
use crate::pats::is_mut_ref;
use crate::tr::{R, no, unsuffixed};
use rustc_middle::thir::{ExprId, ExprKind, PatKind, Thir};
use rustc_middle::ty::consts::ConstExt;
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

/// Behind a list, these stand for the pair that takes an item off it.
const FIRST: &str = ".split_first";
const LAST: &str = ".split_last";

/// The list of such a pair, and whether its first item is taken.
pub fn ends(text: &str) -> Option<(&str, bool)> {
    let first = text.strip_suffix(FIRST).map(|whole| (whole, true));
    first.or_else(|| text.strip_suffix(LAST).map(|whole| (whole, false)))
}

/// The value of `Ok(value)` or `Err(value)`.
fn given(thir: &Thir<'_>, mut e: ExprId, name: &str) -> Option<ExprId> {
    loop {
        match &thir[e].kind {
            ExprKind::Scope { value, .. } => e = *value,
            ExprKind::Adt(adt) if adt.adt_def.variant(adt.variant_index).name.as_str() == name => {
                return adt.fields.first().map(|f| f.expr);
            }
            _ => return None,
        }
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    fn error_of(t: Ty<'tcx>) -> Option<Ty<'tcx>> {
        match t.kind() {
            ty::Adt(_, parts) if parts.len() == 2 => parts[1].as_type(),
            _ => None,
        }
    }

    /// The `x` of an `Err(x)` that could have been a `&mut`.
    pub fn error_for_place(&self, e: ExprId) -> Option<ExprId> {
        let lends = matches!(self.et(e).kind(), ty::Adt(_, parts) if parts.len() == 2 && parts[0].as_type().is_some_and(is_mut_ref));
        if lends { given(&self.thir, e, "Err") } else { None }
    }

    /// The place that `e` finds, after what returns its error.
    pub fn place_or_error(&mut self, e: ExprId, span: Span) -> R<Option<String>> {
        let t = self.et(e);
        let e = self.peel(e);
        let ExprKind::Call { fun, args, .. } = &self.thir.clone()[e].kind else { return Ok(None) };
        let ty::FnDef(def, generic) = *self.et(*fun).kind() else { return Ok(None) };
        if !self.tr.adt_is(t, "Result")
            || !matches!(t.kind(), ty::Adt(_, parts) if parts[0].as_type().is_some_and(is_mut_ref))
        {
            return Ok(None);
        }
        let (def, generic) = self.resolve(def, generic.no_bound_vars().unwrap(), span)?;
        if !def.is_local() || self.tr.tcx.is_constructor(def) {
            return Ok(None);
        }
        let to = self.output().filter(|t| self.tr.adt_is(*t, "Result")).and_then(Self::error_of);
        if to != Self::error_of(t) {
            return no(span, "`?` that converts the error of a function that gives a `&mut`");
        }
        self.expand_call(def, generic, args, span, |cx, body| {
            let thir = cx.thir.clone();
            let early = |e: &rustc_middle::thir::Expr<'tcx>| {
                matches!(e.kind, ExprKind::Return { value: Some(v) } if given(&thir, v, "Ok").is_some())
            };
            if thir.exprs.iter().any(early) {
                return no(span, "an early `return` of a `&mut`");
            }
            cx.placed(body)
        })
        .map(Some)
    }

    fn placed(&mut self, e: ExprId) -> R<String> {
        let e = self.peel(e);
        let span = self.span(e);
        let thir = self.thir.clone();
        if let Some(value) = given(&thir, e, "Ok") {
            return self.mut_place(value);
        }
        match &thir[e].kind {
            ExprKind::Block { block } => {
                let block = &thir[*block];
                self.statements(&block.stmts, block.span)?;
                match block.expr {
                    Some(e) => self.placed(e),
                    None => no(span, "a block without a value"),
                }
            }
            ExprKind::Match { scrutinee, arms, match_source: rustc_hir::MatchSource::Normal } => {
                let Some((cond, place)) = self.mut_lookup(*scrutinee)? else {
                    return no(span, "this way to make a `Result<&mut T, E>`");
                };
                let [some, none] = &arms[..] else { return no(span, "this way to make a `Result<&mut T, E>`") };
                let (some, none) = (&thir[*some], &thir[*none]);
                let (PatKind::Variant { subpatterns, .. }, None, None) = (&some.pattern.kind, some.guard, none.guard)
                else {
                    return no(span, "this way to make a `Result<&mut T, E>`");
                };
                let [PatKind::Binding { var, subpattern: None, .. }] =
                    &subpatterns.iter().map(|s| &s.pattern.kind).collect::<Vec<_>>()[..]
                else {
                    return no(span, "this way to make a `Result<&mut T, E>`");
                };
                let Some(error) = self.error_for_place(self.peel(none.body)) else {
                    return no(span, "this way to make a `Result<&mut T, E>`");
                };
                let (lines, ()) = self.buffer(|cx| {
                    let error = cx.val(error)?;
                    cx.return_(Some(format!(".Err({})", unsuffixed(&error))), span)
                })?;
                self.push(format!("if !({cond}) {}", braces(&lines)));
                self.vars.insert(var.0, Var::Text(place));
                self.placed(some.body)
            }
            _ => {
                if let Some(place) = self.place_or_error(e, span)? {
                    return Ok(place);
                }
                match self.mut_or_error(e, span)? {
                    Some(place) => Ok(place),
                    None => no(span, "this way to make a `Result<&mut T, E>`"),
                }
            }
        }
    }

    /// Whether `e` is `split_first_mut` or `split_last_mut` with a `?`.
    pub fn split_end_call(&self, e: ExprId) -> bool {
        let ExprKind::Match { scrutinee, match_source: rustc_hir::MatchSource::TryDesugar(_), .. } =
            self.thir[self.peel(e)].kind
        else {
            return false;
        };
        let ExprKind::Call { args, .. } = &self.thir[self.peel(scrutinee)].kind else { return false };
        self.split_end(args[0]).is_some()
            || self
                .lookup_call(args[0])
                .is_some_and(|(_, args)| args.first().is_some_and(|&a| self.split_end(a).is_some()))
    }

    pub fn split_end(&self, e: ExprId) -> Option<&'static str> {
        match self.lookup_call(e)?.0.as_str() {
            "slice::split_first_mut" => Some(FIRST),
            "slice::split_last_mut" => Some(LAST),
            _ => None,
        }
    }

    /// The lookup and the function of `x.get_mut(..).and_then(<[T]>::first_mut)`, or of another for an end.
    pub fn end_of_found(&self, e: ExprId) -> Option<(ExprId, String)> {
        let (name, args) = self.lookup_call(e)?;
        if name != "Option::and_then" || !self.is_mut_lookup(args[0]) {
            return None;
        }
        let ty::FnDef(def, _) = self.et(args[1]).kind() else { return None };
        let ends = ["split_first_mut", "split_last_mut", "first_mut", "last_mut"];
        let name = self.std_name(*def);
        let end = name.strip_prefix("slice::").filter(|end| !def.is_local() && ends.contains(end))?;
        Some((args[0], end.to_owned()))
    }

    /// The condition and the place for such a lookup.
    pub fn found_end(&mut self, of: ExprId, end: &str, span: Span) -> R<(String, String)> {
        let Some((cond, base)) = self.mut_lookup(of)? else { return no(span, "`and_then` on this lookup") };
        let place = match end {
            "split_first_mut" => format!("{base}{FIRST}"),
            "split_last_mut" => format!("{base}{LAST}"),
            "first_mut" => format!("{base}[0]"),
            _ => format!("{base}[{base}.len() - 1]"),
        };
        Ok((format!("{cond} && {base}.len() > 0"), place))
    }

    /// `x` in `x.and_then(<[T]>::first_chunk_mut)` or `x.and_then(|y| y.first_chunk_mut())`, where
    /// `x` is a lookup.
    pub fn chunk_within(&mut self, e: ExprId) -> Option<ExprId> {
        let (_, args) = self.lookup_call(e).filter(|(name, _)| name == "Option::and_then")?;
        let is = |cx: &Self, t: Ty<'tcx>| matches!(*t.kind(), ty::FnDef(def, _) if cx.std_name(def) == "slice::first_chunk_mut");
        let test = self.et(args[1]);
        let found = match *test.kind() {
            ty::Closure(def, _) => {
                let (thir, body) = crate::exprs::thir_of(self.tr, def.expect_local()).ok()?;
                let of = |e: ExprId| &thir[inner(&thir, e)].kind;
                let param = thir.params.iter().last().and_then(|p| p.pat.as_ref())?;
                let PatKind::Binding { var, subpattern: None, .. } = &param.kind else { return None };
                matches!(of(body), ExprKind::Call { fun, args, .. } if is(self, thir[*fun].ty)
                    && matches!(of(args[0]), ExprKind::VarRef { id } if id == var))
            }
            _ => is(self, test),
        };
        (found && self.is_mut_lookup(args[0])).then(|| args[0])
    }

    /// `first_chunk_mut`: whether it is there, and a copy that is put back. The list itself is
    /// there under a condition, if one is given.
    pub fn lent_chunk(&mut self, e: ExprId, base: &str, cond: &str, span: Span) -> R<(String, String)> {
        let of = crate::models::generic_first(self.et(e)).builtin_deref(true).unwrap();
        let ty::Array(item, n) = of.kind() else { unreachable!() };
        let Some(n) = n.try_to_target_usize(self.tr.tcx).filter(|n| (1..=16).contains(n)) else {
            return no(span, format!("`first_chunk_mut` of `{of}`"));
        };
        if !self.tr.is_copy(*item) {
            return no(span, format!("`first_chunk_mut` of `{of}`"));
        }
        let (shown, zero) = (self.tr.ty(of, span)?, format!("[{}; {n}]", self.zero(*item, span)?));
        let and = if cond.is_empty() { "" } else { " && " };
        let there = self.temp("there", "bool", &format!("{cond}{and}{base}.len() >= {n}"));
        let chunk = self.temp("chunk", &shown, &zero);
        // Blood takes the end of a range of a range for a view of the list.
        let part = split_slice(base).filter(|(of, low, _)| self.is_path(of) && !low.contains(' ') && !low.is_empty());
        let list: Vec<_> = (0..n)
            .map(|i| match &part {
                Some((of, low, _)) if i > 0 => format!("{of}[{low} + {i}]"),
                Some((of, low, _)) => format!("{of}[{low}]"),
                None => format!("{base}[{i}]"),
            })
            .collect();
        self.push(format!("if {there} {{ {chunk} = [{}] }}", list.join(", ")));
        let place = match &part {
            Some((of, low, _)) => format!("{of}[{low}..{low} + {n}]"),
            None => self.flat(format!("{base}[0..{n}]")),
        };
        let back = format!("if {there} {{ rs.copy_from(mut {place}, {chunk}) }}");
        self.found_in.insert(back.clone(), vec![base.to_owned()]);
        self.refills.push((self.loops.len(), back));
        Ok((there, chunk))
    }
}
