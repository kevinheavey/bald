//! A function that calls itself with `Some(&x)`, where `x` is a variable of its own.
//!
//! Rust knows from the lifetimes that this reference gets into nothing the function is lent. Blood
//! has no way to say so, and takes it that `x` is kept after its end. So the function gets a copy.
use crate::exprs::{Cx, inner};
use crate::tr::{R, Tr};
use rustc_hir::def_id::DefId;
use rustc_middle::mir::BorrowKind;
use rustc_middle::thir::{ExprId, ExprKind, Thir};
use rustc_middle::ty::{self, Ty, TypeVisitableExt};
use rustc_span::Span;

impl<'tcx> Tr<'tcx> {
    /// `T`, if this parameter is an `Option<&T>` that such a function gets a copy for.
    pub fn owned_option(&mut self, def: DefId, sig: &ty::FnSig<'tcx>, i: usize) -> Option<Ty<'tcx>> {
        let t = sig.inputs()[i];
        let ty::Ref(_, of, ty::Mutability::Not) = *t.walk().nth(1)?.as_type()?.kind() else { return None };
        let own = matches!(of.kind(), ty::Adt(..)) && !self.refers(of) && self.adt_is(t, "Option");
        if !own || !def.is_local() || !self.stores_views(sig.inputs()) || !self.recurs(def) {
            return None;
        }
        // The lifetime must be this parameter's alone.
        let plain = self.tcx.fn_sig(def).instantiate_identity().skip_norm_wip().skip_binder();
        let regions = |t: Ty<'tcx>| t.walk().filter_map(|a| a.as_region()).collect::<Vec<_>>();
        let [region] = regions(plain.inputs()[i])[..] else { return None };
        let others = plain.inputs().iter().enumerate().filter(|(at, _)| *at != i).map(|(_, t)| *t);
        if region.is_static() || others.chain([plain.output()]).any(|t| regions(t).contains(&region)) {
            return None;
        }
        let thir = self.tcx.thir_body(def.expect_local()).ok()?.0.borrow();
        let calls_itself = thir.exprs.iter().any(|e| match &e.kind {
            ExprKind::Call { ty, args, .. } => {
                matches!(ty.kind(), ty::FnDef(of, _) if *of == def) && gives_own(&thir, args[i])
            }
            _ => false,
        });
        (calls_itself && !of.has_escaping_bound_vars()).then_some(of)
    }
}

/// Whether this is `Some(&x)` with a variable that is no reference.
fn gives_own(thir: &Thir<'_>, mut e: ExprId) -> bool {
    while let ExprKind::Scope { value, .. } = thir[e].kind {
        e = value;
    }
    let ExprKind::Adt(adt) = &thir[e].kind else { return false };
    let [field] = &*adt.fields else { return false };
    let mut borrowed = false;
    let mut e = field.expr;
    loop {
        match thir[e].kind {
            ExprKind::Scope { value, .. } => e = value,
            ExprKind::Deref { arg } => e = arg,
            ExprKind::Borrow { arg, borrow_kind: BorrowKind::Shared } => (e, borrowed) = (arg, true),
            _ => break,
        }
    }
    borrowed && !thir[inner(thir, e)].ty.is_ref() && matches!(thir[e].kind, ExprKind::VarRef { .. })
}

impl<'tcx> Cx<'_, 'tcx> {
    /// Such a parameter in the function itself: its type, and a variable that is the `Option<&T>`.
    pub fn owned_param(&mut self, name: &str, of: Ty<'tcx>, t: Ty<'tcx>, span: Span) -> R<(String, String)> {
        let (own, lent) = (format!("Option<{}>", self.tr.ty(of, span)?), self.tr.ty(t, span)?);
        let text = format!("match {name} {{\n.Some(v) => .Some(v)\n.None => .None\n}}");
        let shown = self.temp(name, &lent, &text);
        self.see_view(&format!("{shown}?"));
        self.fixed.insert(shown.clone());
        Ok((own, shown))
    }

    /// Such an argument, whose text is that of an `Option<&T>`.
    pub fn owned_argument(&mut self, text: &str, of: Ty<'tcx>, span: Span) -> R<String> {
        if text == ".None" {
            return Ok(text.to_owned());
        }
        if let Some(x) = text.strip_prefix(".Some(").and_then(|x| x.strip_suffix(')')) {
            return Ok(format!(".Some({})", self.clone_text(x, of, span)?));
        }
        let shown = format!("Option<{}>", self.tr.ty(of, span)?);
        let v = self.fresh("v");
        self.see_view(&v);
        let copy = self.clone_text(&v, of, span)?;
        let text = format!("match {text} {{\n.Some({v}) => .Some({copy})\n.None => .None\n}}");
        Ok(format!("move {}", self.temp("own", &shown, &text)))
    }
}
