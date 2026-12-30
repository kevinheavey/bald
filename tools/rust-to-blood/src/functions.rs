//! Functions that are lent as values: `&dyn Fn` as a parameter means what a
//! generic one does, a closure that Blood lends to the function.
use crate::exprs::{Clo, Cx, Var, is_name};
use crate::tr::{R, Tr, no};
use rustc_middle::thir::ExprId;
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

/// Stands for a function that an expanded closure is given, until its parameter is bound.
const LENT: &str = "function#";

impl<'tcx> Tr<'tcx> {
    /// Whether this is a function, a closure or a reference to one.
    pub fn is_fn(&self, t: Ty<'tcx>) -> bool {
        matches!(t.peel_refs().kind(), ty::Closure(..) | ty::FnDef(..)) || self.dyn_fn(t).is_some()
    }

    /// What a `&dyn Fn` takes and gives.
    pub fn dyn_fn(&self, t: Ty<'tcx>) -> Option<(Vec<Ty<'tcx>>, Ty<'tcx>)> {
        let ty::Dynamic(bounds, _) = t.peel_refs().kind() else { return None };
        let of = bounds.principal().filter(|p| self.tcx.is_fn_trait(p.def_id()))?;
        let given = bounds.projection_bounds().next()?;
        let of = self.tcx.instantiate_bound_regions_with_erased(of);
        let given = self.tcx.instantiate_bound_regions_with_erased(given);
        let ty::Tuple(inputs) = of.args.type_at(0).kind() else { return None };
        Some((self.messages(inputs.to_vec()), self.messages(given.term.expect_type())))
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// A function as an argument of a closure that is written out at its call.
    pub fn lent_function(&mut self, e: ExprId) -> R<String> {
        let clo = self.closure_of(e)?;
        if let Clo::Param { name, .. } = &clo {
            return Ok(name.clone());
        }
        self.lent_functions.push(clo);
        Ok(format!("{LENT}{}", self.lent_functions.len() - 1))
    }

    /// Let a variable stand for a function that was given as an argument.
    pub fn bind_function(&mut self, var: rustc_hir::HirId, text: &str, t: Ty<'tcx>, span: Span) -> R<()> {
        let clo = match text.strip_prefix(LENT) {
            Some(at) => self.lent_functions[at.parse::<usize>().unwrap()].clone(),
            None if is_name(text) => self.closure_type(t.peel_refs(), text.to_owned(), span)?,
            None => return no(span, "a function in a variable"),
        };
        self.vars.insert(var, Var::Closure(clo));
        Ok(())
    }
}
