//! Unsafe code that only gives a value or a reference another lifetime.
//!
//! `transmute::<T<'a>, T<'b>>(x)`, `&*ptr::from_ref(x).cast::<T<'b>>()` and the same with `mut`
//! are `x`. Blood has no lifetimes to name, and checks itself how long a view is used.
use rustc_middle::thir::{BlockSafety, ExprId, ExprKind, Thir};
use rustc_middle::ty::{self, Ty, TyCtxt};

/// Put the value in the place of each such change.
pub fn without_lifetimes<'tcx>(tcx: TyCtxt<'tcx>, thir: &mut Thir<'tcx>) {
    let same = |a: Ty<'tcx>, b: Ty<'tcx>| tcx.erase_and_anonymize_regions(a) == tcx.erase_and_anonymize_regions(b);
    let mut found = Vec::new();
    for e in thir.exprs.indices() {
        let from = match &thir[e].kind {
            ExprKind::Call { .. } => argument(tcx, thir, e, &["std::mem::transmute", "std::intrinsics::transmute"]),
            ExprKind::Borrow { arg, .. } => match &thir[peeled(thir, *arg)].kind {
                ExprKind::Deref { arg } => {
                    let casts =
                        ["std::ptr::const_ptr::<impl *const T>::cast", "std::ptr::mut_ptr::<impl *mut T>::cast"];
                    argument(tcx, thir, peeled(thir, *arg), &casts)
                        .and_then(|p| argument(tcx, thir, p, &["std::ptr::from_ref", "std::ptr::from_mut"]))
                }
                _ => None,
            },
            _ => None,
        };
        if let Some(from) = from.filter(|&from| same(thir[from].ty, thir[e].ty)) {
            found.push((e, from));
        }
    }
    for &(e, source) in &found {
        thir.exprs[e].kind = ExprKind::ValueExpr { source };
    }
    for block in thir.blocks.indices() {
        // The value may be borrowed again on its way out.
        let mut end = thir[block].expr;
        let only = loop {
            let Some(e) = end else { break false };
            if found.iter().any(|f| f.0 == e) {
                break true;
            }
            end = match thir[e].kind {
                ExprKind::Scope { value: of, .. } | ExprKind::Borrow { arg: of, .. } => Some(of),
                ExprKind::Deref { arg: of } if !thir[of].ty.is_raw_ptr() => Some(of),
                _ => None,
            };
        };
        if only && thir[block].stmts.is_empty() {
            thir.blocks[block].safety_mode = BlockSafety::Safe;
        }
    }
}

/// The one argument of a call of one of these functions.
fn argument<'tcx>(tcx: TyCtxt<'tcx>, thir: &Thir<'tcx>, e: ExprId, names: &[&str]) -> Option<ExprId> {
    let ExprKind::Call { fun, args, .. } = &thir[e].kind else { return None };
    let ty::FnDef(def, _) = thir[*fun].ty.kind() else { return None };
    let [arg] = **args else { return None };
    (!def.is_local() && names.contains(&tcx.def_path_str(*def).as_str())).then(|| peeled(thir, arg))
}

fn peeled(thir: &Thir<'_>, mut e: ExprId) -> ExprId {
    while let ExprKind::Scope { value, .. } = thir[e].kind {
        e = value;
    }
    e
}
