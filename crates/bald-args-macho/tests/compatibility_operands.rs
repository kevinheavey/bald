use bald_args_macho::{obsolete, option_policy};

#[test]
fn ignored_options_consume_the_operand_count_in_the_macho_grammar() {
    // ld64 warnings still own their operands, including values that happen to
    // look like another switch. The generic syntax leaves six names to GNU.
    let grammar = include_str!("../../bald-driver-options/src/macho.txt");
    let mut collisions = Vec::new();
    for line in grammar.lines().filter(|line| !line.starts_with('#')) {
        let (kind, word) = line.split_once(' ').unwrap();
        let ld64 = obsolete::ignored(word, true);
        let generic = obsolete::ignored(word, false);
        if generic != ld64 {
            assert!(generic.is_none());
            collisions.push(word);
        }
        for count in [ld64, generic, option_policy::ignored(word).map(|(n, _)| n)].into_iter().flatten() {
            let expected = match kind {
                "0" | "2" => 0,
                "1" | "3" => 1,
                "6" => 2,
                "7" => 3,
                "8" => 4,
                _ => panic!("unknown option form {kind}"),
            };
            assert_eq!(count, expected, "{word}");
        }
    }
    collisions.sort_unstable();
    assert_eq!(collisions, ["-A", "-M", "-X", "-Y", "-b", "-m"]);
}
