use bald_pe_command_symbols::absolute::{Assignments, command_line_assignments, wide_values};
use bald_script_expr::{Assign, AssignId, Expr};
use bald_script_sections::{Command, Sections};
fn assignments(values: Vec<(&str, Expr)>) -> Sections {
    Sections::from_parsed(
        values
            .into_iter()
            .map(|(name, expr)| {
                Command::Assign(Assign {
                    wrapped_name: None,
                    id: AssignId::from_u32(0),
                    name: name.into(),
                    expr,
                    overlay_boundary: false,
                    provide: false,
                    hidden: false,
                })
            })
            .collect(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
    )
}
#[test]
fn numeric_reassignments_keep_last_full_value_and_fold_negative_literals() {
    let sections = assignments(vec![
        ("target", Expr::Num(1 << 40)),
        ("other", Expr::Neg(Box::new(Expr::Num(1)))),
        ("target", Expr::Num((1 << 40) + 7)),
    ]);
    let values = command_line_assignments(&sections).unwrap().values;
    assert_eq!(values, [("target".into(), (1 << 40) + 7), ("other".into(), u64::MAX)]);
    let negated = Expr::Neg(Box::new(Expr::Sym("input".into())));
    assert!(command_line_assignments(&assignments(vec![("target", negated)])).is_none());
}
#[test]
fn symbol_assignments_are_aliases_and_the_last_assignment_wins() {
    let sections = assignments(vec![
        ("g", Expr::Sym("f".into())),
        ("abs", Expr::Num(0x1234)),
        ("abs", Expr::Num(0x99)),
        ("flip", Expr::Sym("f".into())),
        ("flip", Expr::Num(7)),
        ("flop", Expr::Num(7)),
        ("flop", Expr::Sym("f".into())),
        ("g", Expr::Sym("f".into())),
    ]);
    assert_eq!(
        command_line_assignments(&sections).unwrap(),
        Assignments {
            values: vec![("abs".into(), 0x99), ("flip".into(), 7)],
            aliases: vec![("g".into(), "f".into()), ("flop".into(), "f".into())],
        }
    );
}
#[test]
fn ordinary_values_need_no_parallel_value_allocation() {
    assert!(wide_values(&[("low".into(), u32::MAX as u64)]).is_empty());
    assert_eq!(wide_values(&[("low".into(), 7), ("high".into(), u64::MAX)]), [7, u64::MAX]);
}
