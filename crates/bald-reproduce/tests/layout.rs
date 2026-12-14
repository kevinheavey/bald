#[test]
fn a_nested_layout_switch_reaches_replay_after_ordinary_inputs() {
    let dir = std::env::temp_dir().join(format!("bald-replay-layout-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let outer = dir.join("outer.rsp");
    let inner = dir.join("inner file.rsp");
    std::fs::write(&outer, format!(r#"second.o "@{}" last.o"#, inner.display())).unwrap();
    for (switch, layout) in [("--incremental", true), ("--no-incremental", false)] {
        std::fs::write(&inner, switch).unwrap();
        let args =
            bald_response::Arguments::from_lld_link_options(&["first.o", &format!("@{}", outer.display())]).unwrap();
        let expanded: Vec<_> = args.iter().collect();
        assert_eq!(expanded, ["first.o", "second.o", switch, "last.o"]);
        assert_eq!(bald_reproduce::replay_response(&expanded, Some(layout), false), "@response.txt");
    }
    std::fs::remove_dir_all(dir).unwrap();
}
