mod text_section;
use bald_script_env::BaseEnv;
use bald_script_expr::Expr;
use bald_script_expr::eval::{SymbolSection, eval_in};
use text_section::TextSection;

fn context(lld: bool, vma: u64, offset: u64) -> TextSection {
    TextSection { lld, vma, dot: vma.wrapping_add(offset), owner: None }
}

#[test]
fn section_truth_uses_addresses_only_in_lld_and_keeps_branch_provenance() {
    for lld in [false, true] {
        for vma in [0, 0x400000, u64::MAX] {
            for offset in [0, 1, 7] {
                let env = context(lld, vma, offset);
                let truth = if lld { vma.wrapping_add(offset) != 0 } else { offset != 0 };
                let condition = Expr::Cond(Box::new(Expr::Dot), Box::new(Expr::Dot), Box::new(Expr::Num(22)));
                let selected = eval_in(&condition, &env, Some(".text")).unwrap();
                if truth {
                    assert_eq!(
                        selected,
                        (
                            vma.wrapping_add(offset),
                            if lld {
                                SymbolSection::BodyDot(env.section_identity(b".text"))
                            } else {
                                SymbolSection::Section(env.section_identity(b".text"))
                            }
                        )
                    );
                } else {
                    assert_eq!(selected.0, if lld { 22 } else { vma.wrapping_add(22) });
                }
                let assertion = Expr::Assert(Box::new(Expr::Dot), "truth".into());
                assert_eq!(eval_in(&assertion, &env, Some(".text")).is_ok(), truth);
            }
        }
    }
}

#[test]
fn lld_unary_alignment_matches_explicit_absolute_alignment() {
    for vma in [0, 0x1000, 0x400000] {
        for offset in [0, 1, 7, 0x1000] {
            let env = context(true, vma, offset);
            for align in [Expr::Dot, Expr::Addr(".text".into())] {
                let unary = Expr::Align(None, Box::new(align.clone()));
                let explicit = Expr::Align(None, Box::new(Expr::Absolute(Box::new(align))));
                assert_eq!(
                    eval_in(&unary, &env, Some(".text")).map_err(|e| e.to_string()),
                    eval_in(&explicit, &env, Some(".text")).map_err(|e| e.to_string())
                );
            }
        }
    }
}

#[test]
fn alignment_power_policy_is_lld_only_and_zero_is_allowed() {
    for lld in [false, true] {
        let env = context(lld, 0x600000, 1);
        for align in [Expr::Num(0), Expr::Num(1), Expr::Num(3), Expr::Num(16), Expr::Addr(".text".into())] {
            let valid = !matches!(align, Expr::Num(3) | Expr::Addr(_));
            for value in [None, Some(Box::new(Expr::Dot))] {
                let expr = Expr::Align(value, Box::new(align.clone()));
                assert_eq!(eval_in(&expr, &env, Some(".text")).is_ok(), !lld || valid);
            }
        }
    }
}
