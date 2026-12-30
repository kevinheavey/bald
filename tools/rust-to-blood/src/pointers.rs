//! A function pointer in a variable where a closure is wanted, as in `items.for_each(run)`.
//!
//! Blood takes its `fn` values for closures too. Where a call through a pointer needs more than
//! its arguments (see `call_pointer`), it is refused here.
use crate::dynamic::Signature;
use crate::exprs::{Clo, Cx, Var};
use crate::tr::{R, Tr, no};
use rustc_hir::HirId;
use rustc_middle::thir::ExprId;
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

impl<'tcx> Tr<'tcx> {
    /// The parameters and result of the function that a field of a struct of the crate has: a `&dyn Fn`, a
    /// `Box` of one, or a closure of a known type. Each is passed beside the struct.
    pub fn field_function(&self, t: Ty<'tcx>) -> Option<Signature<'tcx>> {
        match t.kind() {
            ty::Closure(_, args) => {
                let sig = self.tcx.instantiate_bound_regions_with_erased(args.as_closure().sig());
                Some((sig.inputs()[0].tuple_fields().to_vec(), sig.output()))
            }
            ty::FnDef(def, args) => {
                let sig = self.signature(*def, args.no_bound_vars()?);
                Some((sig.inputs().to_vec(), sig.output()))
            }
            _ => self.function_ref(t),
        }
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    pub fn pointer_var(&mut self, e: ExprId, id: HirId, span: Span) -> R<Clo<'tcx>> {
        let t = self.et(e).peel_refs();
        let Some(Var::Text(text)) = self.vars.get(&id).filter(|_| t.is_fn_ptr()).cloned() else {
            return self.closure_var(id, span);
        };
        let sig = self.tr.tcx.instantiate_bound_regions_with_erased(t.fn_sig(self.tr.tcx));
        let inputs = sig.inputs().to_vec();
        let more = |(i, &of): (usize, _)| {
            self.tr.pointer_looks(t, i) || self.tr.pointer_moves(&inputs, of) || !self.tr.lent_fields(of).is_empty()
        };
        if inputs.iter().enumerate().any(more) || self.tr.gives_range(sig.output()) {
            return no(span, "a function pointer of this type as a closure");
        }
        let shown = self.tr.ty(t, span)?;
        // The variable can get another function while the closure is used.
        let name = if self.is_path(&text) && !self.is_mutable(id) { text } else { self.temp("run", &shown, &text) };
        Ok(Clo::Param { name, inputs, output: sig.output() })
    }
}
