use bald_driver_options_trie::sorted::{Row, find, name};

#[test]
fn a_match_returns_the_stored_bit_and_a_miss_identifies_the_prefix_candidate() {
    let names = "abasebase-fileé字";
    let rows: &[Row] = &[
        (0, 1, false),
        (1, 4, true),
        (5, 9, false),
        (14, 2, true),
        (16, 3, false),
    ];
    assert_eq!(find("", &[], ""), Err(0));
    assert_eq!(find(names, rows, ""), Err(0));
    assert_eq!(find(names, rows, "a"), Ok(false));
    assert_eq!(find(names, rows, "base"), Ok(true));
    assert_eq!(find(names, rows, "base-"), Err(2));
    assert_eq!(name(names, rows[2]), "base-file");
    assert_eq!(find(names, rows, "base-file"), Ok(false));
    assert_eq!(find(names, rows, "base-file\0"), Err(3));
    assert_eq!(find(names, rows, "é"), Ok(true));
    assert_eq!(find(names, rows, "字"), Ok(false));
    assert_eq!(find(names, rows, "🦀"), Err(rows.len()));
}
