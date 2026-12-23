use bald_lto_control::native::{needs_module_list, options};

fn decoded<'a>(words: &[&'a str]) -> Vec<(&'a str, Option<&'a str>)> {
    options(words.iter().copied()).map(|option| (option.name, option.value)).collect()
}

#[test]
fn a_prefix_takes_only_the_companion_after_it() {
    let name = "thinlto-prefix-replace";
    assert_eq!(
        decoded(&["thinlto-prefix-replace=a;b", "bald-thinlto-native-prefix=a;b;c", "thinlto-prefix-replace=d;e"]),
        [(name, Some("a;b;c")), (name, Some("d;e"))]
    );
    assert_eq!(
        decoded(&["thinlto-prefix-replace=a;b", "O2", "x=y=z"]),
        [(name, Some("a;b")), ("O2", None), ("x", Some("y=z"))]
    );
}

#[test]
fn only_a_nonempty_third_field_needs_a_list() {
    for (prefix, needed) in
        [("", false), ("a;b", false), ("a;b;", false), (";;", false), (";;c", true), ("a;b;;", true)]
    {
        assert_eq!(needs_module_list(prefix.as_bytes()), needed, "{prefix}");
    }
}
