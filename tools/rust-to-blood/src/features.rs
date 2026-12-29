//! What Bald does on a CPU without the instructions that it asks for.
//!
//! Blood has no way to call such instructions, so each question about them is
//! answered with no and the code behind a yes is left out. Rust takes the same
//! way on such a CPU.
use rustc_middle::mir::UnOp;
use rustc_middle::thir::{ExprId, ExprKind, LogicalOp, Thir};
use rustc_middle::ty::{self, TyCtxt};

/// Leave out what only runs on a CPU that has more.
pub fn without_features<'tcx>(tcx: TyCtxt<'tcx>, thir: &mut Thir<'tcx>) {
    let asked: Vec<ExprId> = thir.exprs.indices().filter(|&e| asks(tcx, thir, e)).collect();
    if asked.is_empty() {
        return;
    }
    for e in thir.exprs.indices() {
        let kind = match thir[e].kind {
            ExprKind::If { cond, then, else_opt, .. } => match (known(thir, &asked, cond), else_opt) {
                (Some(true), _) => ExprKind::ValueExpr { source: then },
                (Some(false), Some(other)) => ExprKind::ValueExpr { source: other },
                (Some(false), None) => ExprKind::Tuple { fields: Box::new([]) },
                (None, _) => continue,
            },
            _ => continue,
        };
        thir.exprs[e].kind = kind;
    }
    for e in asked {
        let lit = rustc_span::respan(thir[e].span, rustc_ast::LitKind::Bool(false));
        thir.exprs[e].kind = ExprKind::Literal { lit, neg: false };
    }
}

/// Whether this calls a function that asks for a feature.
fn asks<'tcx>(tcx: TyCtxt<'tcx>, thir: &Thir<'tcx>, e: ExprId) -> bool {
    let ExprKind::Call { fun, args, .. } = &thir[e].kind else { return false };
    let ty::FnDef(def, _) = thir[*fun].ty.kind() else { return false };
    let of = tcx.crate_name(def.krate);
    let named = of.as_str() == "std_detect"
        || of.as_str() == "std" && tcx.def_path_str(*def).contains("is_feature_detected")
        || of.as_str() == "bald_x86_features" && tcx.item_name(*def).as_str().starts_with("has_");
    named && args.is_empty()
}

/// The value of a condition that such a question decides. What comes before the question may do something.
fn known(thir: &Thir<'_>, asked: &[ExprId], e: ExprId) -> Option<bool> {
    if asked.contains(&e) {
        return Some(false);
    }
    match &thir[e].kind {
        ExprKind::Scope { value: of, .. } | ExprKind::ValueExpr { source: of } => known(thir, asked, *of),
        ExprKind::Unary { op: UnOp::Not, arg } => known(thir, asked, *arg).map(|x| !x),
        ExprKind::LogicalOp { op, lhs, rhs } => {
            let decides = matches!(op, LogicalOp::Or);
            match known(thir, asked, *lhs) {
                Some(left) if left == decides => Some(decides),
                Some(_) => known(thir, asked, *rhs),
                None if known(thir, asked, *rhs) == Some(decides) && quiet(thir, *lhs) => Some(decides),
                None => None,
            }
        }
        // `cfg!(target_feature = "..")`, which a macro puts before the question.
        ExprKind::Literal { lit, .. } => match lit.node {
            rustc_ast::LitKind::Bool(value) => Some(value),
            _ => None,
        },
        _ => None,
    }
}

/// Whether this only looks: comparisons of numbers and lengths.
fn quiet(thir: &Thir<'_>, e: ExprId) -> bool {
    match &thir[e].kind {
        ExprKind::Scope { value: of, .. }
        | ExprKind::ValueExpr { source: of }
        | ExprKind::Borrow { arg: of, .. }
        | ExprKind::Deref { arg: of }
        | ExprKind::Field { lhs: of, .. } => quiet(thir, *of),
        ExprKind::Index { lhs, index } => {
            matches!(thir[*lhs].ty.kind(), ty::Array(..))
                && matches!(thir[peeled(thir, *index)].kind, ExprKind::Literal { .. })
                && quiet(thir, *lhs)
        }
        ExprKind::VarRef { .. }
        | ExprKind::UpvarRef { .. }
        | ExprKind::Literal { .. }
        | ExprKind::NamedConst { .. } => true,
        ExprKind::Binary { op, lhs, rhs } => {
            use rustc_middle::mir::BinOp;
            // A shift doesn't panic in a release build.
            !matches!(op, BinOp::Div | BinOp::Rem) && quiet(thir, *lhs) && quiet(thir, *rhs)
        }
        ExprKind::Call { fun, args, .. } => {
            let len = matches!(thir[*fun].ty.kind(), ty::FnDef(def, _)
                if ty::tls::with(|tcx| tcx.item_name(*def).as_str() == "len" && !def.is_local()));
            len && args.iter().all(|&a| quiet(thir, a))
        }
        _ => false,
    }
}

fn peeled(thir: &Thir<'_>, mut e: ExprId) -> ExprId {
    while let ExprKind::Scope { value, .. } = thir[e].kind {
        e = value;
    }
    e
}
