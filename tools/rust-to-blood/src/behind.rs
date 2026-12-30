//! A `&mut` to what Rust keeps behind something else: in a `Box`, in an
//! atomic, or in a slice that gives its parts away.
use crate::exprs::{Cx, atom, is_literal, split_slice};
use crate::tr::{R, no, unsuffixed};
use rustc_middle::thir::{ExprId, ExprKind};
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

const SPLITS: &[&str] = &["slice::split_off_mut", "slice::split_off_first_mut", "slice::split_off_last_mut"];

impl<'tcx> Cx<'_, 'tcx> {
    /// What the boxes on the way to a place hold, the last one first.
    fn boxed(&self, e: ExprId) -> Vec<Ty<'tcx>> {
        let (mut e, mut found) = (self.peel(e), Vec::new());
        loop {
            e = self.peel(match &self.thir[e].kind {
                ExprKind::Field { lhs, .. } | ExprKind::Index { lhs, .. } => *lhs,
                ExprKind::Borrow { arg, .. } => *arg,
                ExprKind::Deref { arg } => {
                    found.extend(self.et(*arg).boxed_ty().filter(|of| !of.is_slice() && !of.is_str()));
                    *arg
                }
                _ => return found,
            });
        }
    }

    /// A place in a box, to change: Blood lends no such place, so the value
    /// is taken out, and goes back when the `&mut` ends.
    pub fn out_of_box(&mut self, e: ExprId, mut place: String, span: Span) -> R<String> {
        if self.reading || !place.contains(".view()") {
            return Ok(place);
        }
        let boxes = self.boxed(e);
        if place.matches(".view()").count() != boxes.len() {
            return no(span, "a `&mut` into a `Box`");
        }
        for of in boxes.into_iter().rev() {
            let (held, rest) = place.split_once(".view()").unwrap();
            let name = self.unboxed(held, of, span)?;
            place = format!("{name}{rest}");
        }
        Ok(place)
    }

    /// The variable with what the box in `held` has, until that goes back.
    pub fn unboxed(&mut self, held: &str, of: Ty<'tcx>, span: Span) -> R<String> {
        let shown = self.tr.ty(of, span)?;
        let held = self.settled_place(held)?;
        let name = self.temp("inner", &shown, &format!("std.Box.take(mut {held})"));
        let back = format!("std.Box.set(mut {held}, {})", self.passed(&name, of));
        self.found_in.insert(back.clone(), vec![held]);
        self.refills.push((self.loops.len(), back));
        Ok(name)
    }

    /// `x.get_mut()` of an atomic. Nothing else can see it, so any order will do.
    pub fn atomic_place(&mut self, arg: ExprId, span: Span) -> R<String> {
        let place = self.mut_place(arg)?;
        let place = self.settled_place(&place)?;
        let ty::Adt(_, args) = self.et(arg).peel_refs().kind() else { unreachable!() };
        let shown = self.tr.ty(args.type_at(0), span)?;
        // An item of a list needs a function, as a view does.
        let own = !place.contains('[');
        let load = if own { "std.sync.Atomic.load".to_owned() } else { self.atomic_function("load", &shown)? };
        let name = self.temp("inner", &shown, &format!("{load}({place}, .Relaxed)"));
        if !self.reading {
            let store = if own { "std.sync.Atomic.store".to_owned() } else { self.atomic_function("store", &shown)? };
            let back = format!("{store}({place}, {name}, .Relaxed)");
            self.found_in.insert(back.clone(), vec![place]);
            self.refills.push((self.loops.len(), back));
        }
        Ok(name)
    }

    pub fn is_split_off(&self, e: ExprId) -> bool {
        self.lookup_call(e).is_some_and(|(name, _)| SPLITS.contains(&name.as_str()))
    }

    /// The part that a slice gives away, and whether it has one. What is left moves at once.
    pub fn split_off(&mut self, e: ExprId, span: Span) -> R<(String, String)> {
        let (name, args) = self.lookup_call(e).unwrap();
        let place = self.mut_place(args[0])?;
        let Some((from, to)) = self.windows.get(&place).cloned() else {
            return no(span, "a slice that gives parts away, and is not in a variable");
        };
        let (base, ..) = split_slice(&place).unwrap();
        if name != "slice::split_off_mut" {
            let fits = self.temp("fits", "bool", &format!("{from} < {to}"));
            let (at, moved) = match name.as_str() {
                "slice::split_off_first_mut" => (self.temp("at", "u64", &from), format!("{from} += 1")),
                _ => (self.temp("at", "u64", &format!("{to} - 1")), format!("{to} -= 1")),
            };
            self.push(format!("if {fits} {{ {moved} }}"));
            return Ok((fits, format!("{base}[{at}]")));
        }
        let (low, high) = self.bounds(args[1], span)?;
        let (count, front) = match (low.as_str(), high.as_str()) {
            ("", count) if !count.is_empty() => (count, true),
            (count, "") if !count.is_empty() => (count, false),
            _ => return no(span, "the range of `split_off_mut`"),
        };
        let count = if is_literal(count) { unsuffixed(count) } else { self.temp("count", "u64", count) };
        let fits = self.temp("fits", "bool", &format!("{count} <= {to} - {from}"));
        let old = self.temp("at", "u64", if front { &from } else { &to });
        let middle = format!("{} + {}", atom(&from), atom(&count));
        self.push(format!("if {fits} {{ {} = {middle} }}", if front { &from } else { &to }));
        Ok((fits, if front { format!("{base}[{old}..{from}]") } else { format!("{base}[{to}..{old}]") }))
    }
}
