use bald_version_script_lex::{Tok, tokenize_for};
#[test]
fn single_colons_remain_grammar_inside_unquoted_brackets() {
    for pattern in ["f[[:alpha:]]", "f[:]"] {
        let input = format!("V {{ global: {pattern}; }};");
        let gnu = tokenize_for(&input, false).unwrap();
        assert_eq!(gnu.iter().filter(|tok| **tok == Tok::Colon).count(), if pattern == "f[:]" { 2 } else { 3 });
        let llvm = tokenize_for(&input, true).unwrap();
        assert_eq!(llvm, gnu);
    }
    for pattern in ["f[::]", "ns::name", "\"f[:]\""] {
        let input = format!("V {{ global: {pattern}; }};");
        let gnu = tokenize_for(&input, false).unwrap();
        assert_eq!(gnu.iter().filter(|tok| **tok == Tok::Colon).count(), 1);
    }
}
