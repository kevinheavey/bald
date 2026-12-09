use bald_elf_replace_demand::order::eager_positions;

#[test]
fn repeated_archives_keep_the_first_position_not_the_last() {
    let inputs = [("main.o", 0), ("libp.a", 2), ("user.o", 4), ("libp.a", 5)];
    let positions = eager_positions(inputs.into_iter().map(|(name, at)| (name.to_owned(), at)));
    assert_eq!(positions["libp.a"], 2);
    assert!(positions["user.o"] > positions["libp.a"]);
}
