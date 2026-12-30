//! Where one slice begins in another, which Rust finds by subtracting addresses. Blood shows no
//! address, but C gives one back. An address by itself is refused: what Rust shares may be a copy here,
//! which the distance notices.
use crate::exprs::Cx;
use crate::tr::{R, no};
use rustc_middle::mir::BinOp;
use rustc_middle::thir::{ExprId, ExprKind};
use rustc_middle::ty;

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
        (bytes && self.calls_std(e, "::as_ptr")).then(|| args[0])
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

    /// Whether this is what a `Cow` derefs to.
    fn in_cow(&self, e: ExprId) -> bool {
        match &self.thir[self.peel(e)].kind {
            ExprKind::Borrow { arg, .. } | ExprKind::Deref { arg } => self.in_cow(*arg),
            ExprKind::Call { args, .. } => {
                args.first().is_some_and(|&a| self.tr.cow_of(self.et(a).peel_refs()).is_some())
            }
            _ => false,
        }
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
