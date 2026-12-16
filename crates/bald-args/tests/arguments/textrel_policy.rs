use std::ops::ControlFlow;

#[test]
fn textrel_default_stays_unresolved_until_the_input_architecture_is_known() {
    for (options, expected) in [
        (vec![], None),
        (vec!["-z", "notext"], None),
        (vec!["--warn-textrel"], Some(true)),
        (vec!["--no-warn-textrel"], Some(false)),
        (vec!["--warn-textrel", "--no-warn-textrel"], Some(false)),
        (vec!["--no-warn-textrel", "--warn-textrel"], Some(true)),
    ] {
        let args = options.iter().copied().chain(["input.o"]);
        let ControlFlow::Continue(parsed) = bald_test_support_par::par(|par| bald_args::parse(par, args)).unwrap()
        else {
            panic!("expected link")
        };
        assert_eq!(parsed.elf.diagnostics.warn_textrel, expected, "{options:?}");
    }
}

/// GNU ld keeps one text-relocation policy, so the last of `-z text`,
/// `-z notext` and `--warn-textrel` wins: GNU ld 2.44
/// `ld -shared -z text --warn-textrel` links with a DT_TEXTREL warning, and
/// `--warn-textrel -z notext` links silently. Bald refused the first and
/// warned for the second. gold keeps the two settings apart.
#[test]
fn gnu_textrel_policy_is_last_wins() {
    let parsed = |program: &str, options: &[&'static str]| {
        let args = options.iter().copied().chain(["-shared", "input.o"]);
        let ControlFlow::Continue(parsed) = crate::support::driver(program, args).unwrap() else {
            panic!("expected link")
        };
        (parsed.elf.linking.z_flags.notext, parsed.elf.diagnostics.warn_textrel)
    };
    for (options, expected) in [
        (&["-z", "text", "--warn-textrel"][..], (None, Some(true))),
        (&["--warn-textrel", "-z", "text"], (Some(false), None)),
        (&["--warn-textrel", "-z", "notext"], (Some(true), None)),
        (&["-z", "notext", "--warn-textrel"], (Some(true), Some(true))),
    ] {
        assert_eq!(parsed("ld.bfd", options), expected, "ld.bfd {options:?}");
    }
    assert_eq!(parsed("ld.gold", &["--warn-textrel", "-z", "notext"]), (Some(true), Some(true)));
}
