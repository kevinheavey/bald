use bald_script_expr::Expr;
use bald_script_fold::fold_constants_for;
use bald_script_operators::BinOp;

#[test]
fn left_associative_chains_collapse_only_the_leading_constants() {
    let start = Expr::Num(12);
    let sub = (BinOp::Sub, Expr::Num(2));
    let x = (BinOp::Sub, Expr::Sym("x".into()));
    for lld in [false, true] {
        let fold = |tail| fold_constants_for(Expr::chain(start.clone(), tail), lld).unwrap();
        assert_eq!(fold(vec![]), start);
        assert_eq!(fold(vec![sub.clone(), sub.clone()]), Expr::Num(8));
        assert_eq!(
            fold(vec![sub.clone(), x.clone()]),
            Expr::Bin(BinOp::Sub, Box::new(Expr::Num(10)), Box::new(x.1.clone()))
        );
        assert_eq!(
            fold(vec![sub.clone(), x.clone(), sub.clone()]),
            Expr::Chain(Box::new(Expr::Num(10)), vec![x.clone(), sub.clone()])
        );
    }
}
