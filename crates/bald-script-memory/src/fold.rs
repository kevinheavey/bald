//! MEMORY field/symbol cursor phases, without changing ordinary evaluation.
use anyhow::Result;
use bald_script_env::Env;
use bald_script_expr::Expr;

#[expect(clippy::wildcard_enum_match_arm)]
pub(super) fn evaluate(expression: &Expr, env: &dyn Env, symbol: bool, cursor: u64) -> Result<u64> {
    let lld = env.lld();
    let dot = !lld || symbol;
    if expression.any(&|expression| match expression {
        Expr::Dot => dot,
        Expr::Align(None, _) => lld,
        _ => false,
    }) {
        let mut expression = expression.clone();
        fold(&mut expression, dot, lld.then_some(if symbol { 0 } else { cursor }));
        bald_script_expr::eval(&expression, env).map_err(Into::into)
    } else {
        bald_script_expr::eval(expression, env).map_err(Into::into)
    }
}
#[expect(clippy::wildcard_enum_match_arm)]
fn fold(expression: &mut Expr, dot: bool, implicit_align: Option<u64>) {
    match expression {
        Expr::Dot if dot => *expression = Expr::Num(0),
        Expr::Align(value @ None, alignment) => {
            *value = implicit_align.map(|cursor| Box::new(Expr::Num(cursor)));
            fold(alignment, dot, implicit_align);
        }
        Expr::CommandLine(_) => {}
        _ => {
            for child in expression.children_mut() {
                fold(child, dot, implicit_align);
            }
        }
    }
}
