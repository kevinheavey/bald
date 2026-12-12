mod text_section;
use bald_script_expr::Expr;
use bald_script_expr::eval::{SymbolSection, eval_in};
use bald_script_operators::BinOp;
use text_section::TextSection;

fn context(lld: bool, base: u64) -> TextSection {
    TextSection { lld, vma: base, dot: base + 16, owner: Some(".text") }
}
fn abs(e: Expr) -> Expr {
    Expr::Absolute(Box::new(e))
}
fn sub(a: Expr, b: Expr) -> Expr {
    Expr::Bin(BinOp::Sub, Box::new(a), Box::new(b))
}

#[test]
fn forced_absolute_subtraction_recovers_underlying_section() {
    for lld in [false, true] {
        for base in [0x400000, 0x800000] {
            let env = context(lld, base);
            let section = if lld { SymbolSection::Section(".text".into()) } else { SymbolSection::Absolute };
            for lhs in [abs(Expr::Sym("start".into())), abs(abs(Expr::Sym("start".into())))] {
                for rhs in [Expr::Num(2), Expr::Sym("start".into()), abs(Expr::Sym("start".into()))] {
                    let expected = if matches!(rhs, Expr::Num(_)) { base - 2 } else { 0 };
                    // `ABSOLUTE(a) - ABSOLUTE(b)` is a plain number, as in GNU ld
                    // (gold PR 16389), not LLD's section-relative value.
                    let section =
                        if matches!(rhs, Expr::Absolute(_)) { SymbolSection::Absolute } else { section.clone() };
                    let expression = sub(lhs.clone(), rhs);
                    assert_eq!(bald_script_expr::eval(&expression, &env).unwrap(), expected);
                    assert_eq!(eval_in(&expression, &env, None).unwrap(), (expected, section));
                    assert_eq!(eval_in(&abs(expression), &env, None).unwrap(), (expected, SymbolSection::Absolute));
                }
            }
        }
    }
}

#[test]
fn lld_dot_arithmetic_and_two_section_validation() {
    let env = context(true, 0x400000);
    let section = SymbolSection::BodyDot(".text".into());
    assert_eq!(eval_in(&sub(Expr::Dot, Expr::Num(2)), &env, None).unwrap(), (0x40000e, section));
    assert_eq!(
        eval_in(&sub(Expr::Sym("start".into()), Expr::Dot), &env, None).unwrap(),
        (u64::MAX - 15, SymbolSection::Absolute)
    );
    for op in [BinOp::Add, BinOp::And, BinOp::Or, BinOp::Xor] {
        let expression = Expr::Bin(op, Box::new(Expr::Dot), Box::new(Expr::Sym("start".into())));
        assert!(eval_in(&expression, &env, None).is_err());
        assert!(bald_script_expr::eval(&expression, &env).is_err());
    }
}

#[test]
fn gnu_data_segment_end_evaluates_operand_before_returning_body_zero() {
    let env = context(false, 0x400000);
    let end = |e| Expr::DataSegmentEnd(Box::new(e));
    assert_eq!(eval_in(&end(Expr::Dot), &env, Some(".text")).unwrap(), (0, SymbolSection::Absolute));
    let invalid = Expr::Bin(BinOp::Div, Box::new(Expr::Num(1)), Box::new(Expr::Num(0)));
    assert!(eval_in(&end(invalid), &env, Some(".text")).is_err());
}

#[test]
fn lld_dot_origin_survives_arithmetic_alignment_and_selected_branches() {
    let env = context(true, 0x400000);
    let add = |a, b| Expr::Bin(BinOp::Add, Box::new(a), Box::new(b));
    for expression in [
        Expr::Dot,
        add(Expr::Dot, Expr::Num(0)),
        add(Expr::Num(0), Expr::Dot),
        Expr::Align(Some(Box::new(Expr::Dot)), Box::new(Expr::Num(16))),
        Expr::Cond(Box::new(Expr::Num(1)), Box::new(Expr::Dot), Box::new(Expr::Sym("start".into()))),
    ] {
        assert_eq!(
            eval_in(&expression, &env, Some(".text")).unwrap(),
            (0x400010, SymbolSection::BodyDot(".text".into()))
        );
    }
    for expression in [
        Expr::Sym("start".into()),
        Expr::Addr(".text".into()),
        Expr::Cond(Box::new(Expr::Num(0)), Box::new(Expr::Dot), Box::new(Expr::Sym("start".into()))),
    ] {
        assert_eq!(
            eval_in(&expression, &env, Some(".text")).unwrap(),
            (0x400000, SymbolSection::Section(".text".into()))
        );
    }
}

#[test]
fn lld_aliases_preserve_dot_origin_without_changing_their_address_or_section() {
    let env = context(true, 0x400000);
    for expression in [
        Expr::Sym("dot_alias".into()),
        Expr::Bin(BinOp::Add, Box::new(Expr::Sym("dot_alias".into())), Box::new(Expr::Num(0))),
    ] {
        assert_eq!(
            eval_in(&expression, &env, Some(".text")).unwrap(),
            (0x400000, SymbolSection::BodyDot(".text".into()))
        );
    }
}
