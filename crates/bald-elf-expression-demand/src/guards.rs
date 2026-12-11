use bald_script_expr::Expr;
/// Only GNU extraction predicates enter here; input-dependent tests stay dynamic.
#[expect(clippy::wildcard_enum_match_arm)]
pub(super) fn freeze(expr: &mut Expr, prior: &impl Fn(&[u8]) -> bool) {
    match expr {
        Expr::Defined(name) if prior(name.as_bytes()) => *expr = Expr::Num(1),
        _ => {
            for child in expr.children_mut() {
                freeze(child, prior);
            }
        }
    }
}
