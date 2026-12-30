//! Where one slice begins in another, which Rust finds by subtracting addresses. Blood shows no
//! address, but C gives one back. An address by itself is refused: what Rust shares may be a copy here,
//! which the distance notices.
use crate::exprs::Cx;
use crate::tr::{R, no};
use rustc_hir::HirId;
use rustc_middle::mir::BinOp;
use rustc_middle::thir::{ExprId, ExprKind};
use rustc_middle::ty;
use rustc_span::Span;

pub const PLACE: &str = "rs.Place";

impl<'tcx> Cx<'_, 'tcx> {
    /// The bytes in `x.as_ptr() as usize` or `x.as_ptr().addr()`.
    fn addressed(&self, e: ExprId) -> Option<ExprId> {
        let pointer = match &self.thir[self.peel(e)].kind {
            ExprKind::Cast { source } => self.peel(*source),
            ExprKind::Call { args, .. } if self.calls_std(e, "::addr") => self.peel(args[0]),
            _ => return None,
        };
        self.pointed(pointer).filter(|_| self.et(e).is_usize())
    }

    /// The bytes in `x.as_ptr()`.
    fn pointed(&self, e: ExprId) -> Option<ExprId> {
        let ExprKind::Call { args, .. } = &self.thir[self.peel(e)].kind else { return None };
        let of = self.et(*args.first()?).peel_refs();
        let u8 = self.tr.tcx.types.u8;
        let list = self.tr.adt_is(of, "Vec") && crate::models::generic_first(of) == u8;
        let bytes = list || of.is_str() || matches!(of.kind(), ty::Slice(t) if *t == u8);
        (bytes && self.calls_std(e, "::as_ptr") && !self.in_cow(args[0])).then(|| args[0])
    }

    /// Whether bytes are those of a `Cow`, which always has a copy here.
    fn in_cow(&self, e: ExprId) -> bool {
        let e = self.peel(e);
        self.tr.adt_is(self.et(e).peel_refs(), "Cow")
            || match &self.thir[e].kind {
                ExprKind::Borrow { arg, .. }
                | ExprKind::Deref { arg }
                | ExprKind::PointerCoercion { source: arg, .. } => self.in_cow(*arg),
                ExprKind::Call { args, .. } => args.first().is_some_and(|&a| self.in_cow(a)),
                _ => false,
            }
    }

    /// The variable that owns all that an expression lends.
    fn owning_var(&self, e: ExprId) -> Option<HirId> {
        match &self.thir[self.peel(e)].kind {
            ExprKind::Borrow { arg, .. } | ExprKind::RawBorrow { arg, .. } | ExprKind::Deref { arg } => {
                self.owning_var(*arg)
            }
            ExprKind::PointerCoercion { source, .. } => self.owning_var(*source),
            ExprKind::VarRef { id } => {
                let t = self.et(e);
                (self.tr.adt_is(t, "Vec") || self.tr.adt_is(t, "String")).then_some(id.0)
            }
            ExprKind::Call { args, .. }
                if ["::as_str", "::as_slice", "::as_bytes", "::deref"].iter().any(|f| self.calls_std(e, f)) =>
            {
                self.owning_var(args[0])
            }
            _ => None,
        }
    }

    /// `ptr::eq` of two slices of bytes, in tests: what Rust shares may be a copy here, and then the
    /// program stops. That is no answer for a program, but a test just fails.
    pub fn same_place(&mut self, args: &[ExprId], span: Span) -> R<String> {
        let seen = |cx: &Self, mut e: ExprId| {
            while let ExprKind::RawBorrow { arg, .. }
            | ExprKind::Deref { arg }
            | ExprKind::PointerCoercion { source: arg, .. } = cx.thir[cx.peel(e)].kind
            {
                e = arg;
            }
            e
        };
        let given = [seen(self, args[0]), seen(self, args[1])];
        let u8 = self.tr.tcx.types.u8;
        for e in given {
            let of = self.et(e);
            let bytes = of.is_ref() && (of.peel_refs().is_str() || of.peel_refs().builtin_index() == Some(u8));
            if !bytes || of.peel_refs().is_array() {
                return no(span, format!("`ptr::eq` of `{of}`"));
            }
        }
        let file = self.tr.tcx.sess.source_map().span_to_filename(span).prefer_local_unconditionally().to_string();
        if !file.contains("/tests/") && !file.ends_with("/tests.rs") {
            return no(span, "`ptr::eq` outside of tests");
        }
        let apart = match (self.owning_var(given[0]), self.owning_var(given[1])) {
            (Some(a), Some(b)) => a != b,
            _ => false,
        };
        let texts = self.operands(&given, |cx, _, e| cx.seen_bytes(e))?;
        self.needs.insert(PLACE);
        Ok(format!("rs.same_place({}, {}, {apart})", texts[0], texts[1]))
    }

    /// Whether an expression is a call of a function of `core` whose path ends so.
    fn calls_std(&self, e: ExprId, end: &str) -> bool {
        let ExprKind::Call { ty, .. } = &self.thir[self.peel(e)].kind else { return false };
        matches!(ty.kind(), ty::FnDef(def, _) if !def.is_local() && self.tr.path(*def).ends_with(end))
    }

    /// The difference of the addresses of two slices of bytes.
    pub fn distance(&mut self, part: ExprId, whole: ExprId) -> R<Option<String>> {
        let (Some(part), Some(whole)) = (self.addressed(part), self.addressed(whole)) else { return Ok(None) };
        self.distance_of(&[part, whole]).map(|d| Some(d.0))
    }

    /// Between two slices of bytes, and what a third expression gives.
    fn distance_of(&mut self, given: &[ExprId]) -> R<(String, Option<String>)> {
        if let Some(e) = given[..2].iter().find(|&&e| self.in_cow(e)) {
            return no(self.span(*e), "where the text of a `Cow` lies, which is always a copy in Blood");
        }
        let texts = self.operands(given, |cx, i, e| match i {
            2 => cx.val(e),
            _ if cx.tr.adt_is(cx.et(e).peel_refs(), "Vec") => cx.place(e).map(|v| format!("{v}[..]")),
            _ => cx.seen_bytes(e),
        })?;
        self.needs.insert(PLACE);
        Ok((format!("rs.distance({}, {})", texts[0], texts[1]), texts.get(2).cloned()))
    }

    /// `part.as_ptr() < whole.as_ptr()`, or its `wrapping_add(count)`, and the other orders. Two addresses
    /// that are compared for being the same may well be of different things.
    pub fn compared_places(&mut self, op: BinOp, part: ExprId, whole: ExprId) -> R<Option<String>> {
        let sign = match op {
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
            _ => return Ok(None),
        };
        let mut given: Vec<_> = self.pointed(part).into_iter().collect();
        let thir = self.thir.clone();
        match &thir[self.peel(whole)].kind {
            ExprKind::Call { args, .. } if self.calls_std(whole, "::wrapping_add") => {
                given.extend(self.pointed(args[0]).into_iter().chain([args[1]]));
                given.truncate(if given.len() == 3 { 3 } else { 0 });
            }
            _ => given.extend(self.pointed(whole)),
        }
        if given.len() < 2 {
            return Ok(None);
        }
        let (distance, end) = self.distance_of(&given)?;
        Ok(Some(format!("{distance} {sign} {}", end.map_or("0".into(), |e| crate::exprs::atom(&e)))))
    }
}
