//! Compiler evidence for calls that borrow a byte slice or string.
use super::{TyCtxt, TypeckResults, hir, ty};

pub(super) fn whole_text<'tcx>(
    tcx: TyCtxt<'tcx>,
    ck: &TypeckResults<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
    source: &'tcx hir::Expr<'tcx>,
) -> Option<()> {
    let ty::Adt(string, _) = *ck.expr_ty(source).kind() else { return None };
    let method = ck.type_dependent_def_id(e.hir_id)?;
    if string.did().krate != tcx.get_diagnostic_item(rustc_span::sym::Vec)?.krate
        || tcx.def_path(string.did()).to_string_no_crate_verbose() != "::string::String"
        || !tcx.inherent_impls(string.did()).contains(&tcx.inherent_impl_of_assoc(method)?)
        || tcx.item_name(method).as_str() != "as_mut_str"
        || !matches!(*ck.expr_ty(e).kind(), ty::Ref(_, ty, hir::Mutability::Mut) if ty.is_str())
    {
        return None;
    }
    Some(())
}
