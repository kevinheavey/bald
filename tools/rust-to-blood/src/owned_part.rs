//! A `&mut` to what a value owns in one of its variants: from a `match` whose other arm never ends,
//! and from `Cow::to_mut`. Blood lends no part of an enum to change, so the part is taken out and
//! goes back where the `&mut` ends.
use crate::exprs::{Cx, braces};
use crate::found::behind;
use crate::tr::{FnOut, R, no};
use rustc_middle::thir::{ArmId, ExprId, ExprKind, PatKind};
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;
use std::collections::BTreeSet;

impl<'a, 'tcx> Cx<'a, 'tcx> {
    /// `let name = &self.items()[at].name`, an array of which a part may be the function's result. A copy
    /// would end with the function, as would what a call gives, if it had no name.
    pub fn bind_lent_array(&mut self, var: rustc_hir::HirId, init: ExprId) -> R<bool> {
        let ty::Ref(_, of, ty::Mutability::Not) = *self.et(init).kind() else { return Ok(false) };
        let ty::Array(item, _) = *of.kind() else { return Ok(false) };
        let gives = self.output.is_some_and(|t| t.is_ref() && t.peel_refs().builtin_index() == Some(item));
        let ExprKind::Borrow { arg, .. } = self.thir[self.peel(init)].kind else { return Ok(false) };
        let ExprKind::Field { lhs, .. } = self.thir[self.peel(arg)].kind else { return Ok(false) };
        let ExprKind::Index { lhs: list, .. } = self.thir[self.peel(lhs)].kind else { return Ok(false) };
        if !gives || !item.is_scalar() || !self.et(list).is_slice() {
            return Ok(false);
        }
        let span = self.span(init);
        let (lines, place) = self.buffer(|cx| cx.place(arg))?;
        let Some((call, rest)) = place.split_once(")[").filter(|(call, _)| !call.contains('[')) else {
            return Ok(false);
        };
        self.out.extend(lines);
        let shown = self.tr.ty(self.et(list), span)?;
        let items = self.temp("items", &shown, &format!("{call})"));
        let shown = self.tr.ty(of, span)?;
        let name = self.tr.tcx.hir_name(var).to_string();
        let name = self.temp(&name, &format!("view {shown}"), &format!("{items}[{rest}"));
        self.fixed.insert(name.clone());
        self.see_view(&name);
        self.vars.insert(var, crate::exprs::Var::Text(name));
        Ok(true)
    }

    /// The place in `match &mut x { A(y) => y, _ => unreachable!() }`.
    pub fn only_arm(&mut self, subject: ExprId, arms: &[ArmId], span: Span) -> R<Option<String>> {
        let thir = self.thir.clone();
        let (never, some): (Vec<ArmId>, Vec<ArmId>) =
            arms.iter().partition(|&&a| self.et(self.bare(thir[a].body)).is_never());
        let ([some], [other]) = (&some[..], &never[..]) else { return Ok(None) };
        if [some, other].iter().any(|&&a| thir[a].guard.is_some()) || self.reading {
            return Ok(None);
        }
        let t = self.et(subject).peel_refs();
        let ((pat, t), (rest, _)) = (behind(&thir[*some].pattern, t), behind(&thir[*other].pattern, t));
        let PatKind::Variant { variant_index, subpatterns, .. } = &pat.kind else { return Ok(None) };
        // Which arm is taken must not depend on their order, and the other one gets nothing.
        let is_another = |pat: &rustc_middle::thir::Pat<'tcx>| {
            matches!(&pat.kind, PatKind::Variant { variant_index: v, subpatterns, .. }
                if v != variant_index && subpatterns.iter().all(|s| matches!(s.pattern.kind, PatKind::Wild)))
        };
        let apart = match &rest.kind {
            PatKind::Wild => arms[0] == *some,
            PatKind::Variant { .. } => is_another(rest),
            PatKind::Or { pats } => pats.iter().all(|p| is_another(behind(p, t).0)),
            _ => false,
        };
        let (ty::Adt(def, args), [sub], true) = (*t.kind(), &subpatterns[..], apart) else { return Ok(None) };
        let variant = def.variant(*variant_index);
        if variant.fields.len() != 1 || self.tr.is_copy(t) {
            return Ok(None);
        }
        let (place, _) = self.mut_subject(subject)?;
        let place = self.settled_place(&place)?;
        let of = variant.fields[sub.field].ty(self.tr.tcx, args);
        let of = self.tr.tcx.normalize_erasing_regions(self.tr.env(), of);
        let shown = self.tr.ty(of, span)?;
        let name = crate::tr::variant_name(variant);
        let field = |part: &str| match variant.ctor_kind() {
            None => format!("{{ {}: {part} }}", crate::tr::field_name(&variant.fields[sub.field])),
            _ => format!("({part})"),
        };
        // The other arm runs before anything moves.
        let never = std::mem::replace(&mut self.never, "()".into());
        let ended = self.buffer(|cx| cx.discard(cx.bare(thir[*other].body)));
        self.never = never;
        self.push(format!("if !({place} is .{name}{}) {}", field("_"), braces(&ended?.0)));
        // Blood takes what a `match` finds here for a view of the whole, but not what a function returns.
        let (from, short) = (self.tr.ty(t, span)?, self.tr.short(t));
        let part = field("part");
        let into = self.tr.helper(
            format!("{from} into {name}"),
            format!("{short}_into_{name}").to_lowercase(),
            |_, helper| {
                Ok(FnOut {
                    name: helper.to_owned(),
                    head: format!("fn {helper}(move whole: {from})"),
                    result: format!(" -> {shown}"),
                    body: format!(
                        "{{\nmatch move whole {{\n.{name}{part} => part\n_ => rs.unreachable<{shown}>()\n}}\n}}"
                    ),
                    calls: BTreeSet::new(),
                    needs: BTreeSet::new(),
                })
            },
        )?;
        self.calls.insert(into.clone());
        let away = !place.contains('[') && !self.in_closure;
        let value = if away {
            format!("{into}(move {place})")
        } else if self.tr.holds_view(t) {
            self.taken_from(subject, &place, t, (&into, &shown), span)?
        } else {
            let empty = self.empty_variant(t, span)?;
            let whole = self.temp("whole", &from, &format!("std.mem.replace(mut {place}, {empty})"));
            format!("{into}(move {whole})")
        };
        let taken = self.temp("lent", &shown, &value);
        let back = self.passed(&taken, of);
        let back = self.tr.construct(t, *variant_index, vec![(sub.field.as_usize(), back)], span)?;
        self.refills.push((self.loops.len(), format!("{place} = {back}")));
        self.bind(&sub.pattern, &taken, of)?;
        self.mut_place(thir[*some].body).map(Some)
    }

    /// An expression without what makes it another type because it never ends.
    fn bare(&self, e: ExprId) -> ExprId {
        let mut e = self.peel(e);
        while let ExprKind::NeverToAny { source } = &self.thir[e].kind {
            e = self.peel(*source);
        }
        e
    }

    /// The part of an enum that is a field of what a list holds. `std.mem.replace` takes no type with
    /// views, but a function may move a field out of what it is lent and put another value there.
    fn taken_from(
        &mut self,
        subject: ExprId,
        place: &str,
        t: Ty<'tcx>,
        (into, shown): (&str, &str),
        span: Span,
    ) -> R<String> {
        let thir = self.thir.clone();
        let mut of = self.peel(subject);
        while let ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } = &thir[of].kind {
            of = self.peel(*arg);
        }
        let refused = "changing a part of an enum that holds references, and is no field of a struct";
        let ExprKind::Field { lhs, name, .. } = &thir[of].kind else { return no(span, refused) };
        let owner = self.et(*lhs);
        if !matches!(owner.kind(), ty::Adt(def, _) if def.is_struct()) {
            return no(span, refused);
        }
        let (field, _) = self.field(owner, name.as_usize(), span)?;
        let Some(held) = place.strip_suffix(&format!(".{field}")) else { return no(span, refused) };
        let empty = self.empty_variant(t, span)?;
        let (from, short) = (self.tr.ty(owner, span)?, self.tr.short(owner));
        let name = format!("{short}_take_{field}").to_lowercase();
        let taker = self.tr.helper(format!("{from} take {field} {into}"), name, |_, helper| {
            let lines = [
                format!("let part: {shown} = {into}(move of.{field})"),
                format!("of.{field} = {empty}"),
                "part".into(),
            ];
            Ok(FnOut {
                name: helper.to_owned(),
                head: format!("fn {helper}(mut of: {from})"),
                result: format!(" -> {shown}"),
                body: braces(&lines),
                calls: BTreeSet::from([into.to_owned()]),
                needs: BTreeSet::new(),
            })
        })?;
        self.calls.insert(taker.clone());
        Ok(format!("{taker}(mut {held})"))
    }

    /// A value of an enum that holds nothing.
    pub fn empty_variant(&mut self, t: Ty<'tcx>, span: Span) -> R<String> {
        let ty::Adt(def, args) = *t.kind() else { return no(span, "changing a part of this value") };
        for (index, variant) in def.variants().iter_enumerated() {
            let types = variant.fields.iter().map(|f| f.ty(self.tr.tcx, args));
            let types: Vec<_> = types.map(|t| self.tr.tcx.normalize_erasing_regions(self.tr.env(), t)).collect();
            if self.trial(|cx| types.iter().try_for_each(|&t| cx.zero(t, span).map(|_| ()))).is_ok() {
                let fields = types.iter().enumerate().map(|(i, &t)| Ok((i, self.zero(t, span)?))).collect::<R<_>>()?;
                return self.tr.construct(t, index, fields, span);
            }
        }
        no(span, "changing a part of an enum in a list")
    }

    /// `cow.to_mut()`. From then on the `Cow` is `Owned`.
    pub fn cow_place(&mut self, arg: ExprId, span: Span) -> R<String> {
        let t = self.et(arg).peel_refs();
        let inner = self.tr.cow_of(t).unwrap();
        let (runtime, empty) = match inner.kind() {
            ty::Str => ("rs.CowStr", "\"\""),
            ty::Slice(_) => ("rs.Cow", "[]"),
            _ => return no(span, format!("`Cow::to_mut` of `{t}`")),
        };
        if self.reading {
            return no(span, "`Cow::to_mut` in a lookup that is done twice");
        }
        let place = self.mut_place(arg)?;
        let place = self.settled_place(&place)?;
        let of = match inner.kind() {
            ty::Str => "str".to_owned(),
            ty::Slice(item) => format!("Vec<{}>", self.tr.ty(*item, span)?),
            _ => unreachable!(),
        };
        let owned = format!("{runtime}.into_owned(std.mem.replace(mut {place}, .Owned({empty})))");
        let name = self.temp("owned", &of, &owned);
        self.refills.push((self.loops.len(), format!("{place} = .Owned(move {name})")));
        Ok(name)
    }
}
