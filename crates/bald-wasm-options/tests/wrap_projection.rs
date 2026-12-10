use bald_wasm_names::wrapping::WrapNames;
use bald_wasm_options::Options;
use std::borrow::Cow;

#[test]
fn only_resolved_names_are_visible_to_later_link_stages() {
    for order in [["d", "a"], ["a", "d"]] {
        for mask in 0..4 {
            let mut opts = Options::default();
            for name in [order[0], order[1], order[0]] {
                opts.wrap.insert(name);
            }
            assert_eq!(opts.wrap.names(), &order);
            let mut decisions = opts.wrap.resolve();
            while decisions.next(|s| if s == "a" { mask & 1 != 0 } else { mask & 2 != 0 }) {}
            let resolved = decisions.finish();
            let effective = opts.with_resolved_wraps(&resolved);
            assert_eq!(matches!(effective, Cow::Borrowed(_)), mask == 3);
            assert_eq!(effective.wrap.names(), resolved.names());
            for (name, bit) in [("a", 1), ("d", 2)] {
                for spelling in [name.to_owned(), format!("__wrap_{name}"), format!("__real_{name}")] {
                    assert_eq!(effective.wrap.visible_to_lto(&spelling), mask & bit != 0);
                }
            }
            assert!(!effective.wrap.visible_to_lto("__real___wrap_a"));
            assert!(!effective.wrap.visible_to_lto("__wrapa"));
            // Equal lengths alone cannot justify borrowing another option set.
            let mut other = Options::default();
            other.wrap.insert("unrelated");
            assert_eq!(other.with_resolved_wraps(&resolved).wrap.names(), resolved.names());
        }
    }
    let opts = Options::default();
    assert!(matches!(opts.with_resolved_wraps(&opts.wrap.resolve().finish()), Cow::Borrowed(_)));
}

#[test]
fn first_occurrences_determine_membership_and_order() {
    let alphabet = ["", "d", "a", "__wrap_a"];
    for mut history in 0..4usize.pow(4) {
        let mut requests = WrapNames::default();
        let mut expected = Vec::new();
        for _ in 0..4 {
            let name = alphabet[history % 4];
            history /= 4;
            requests.insert(name);
            if !expected.contains(&name) {
                expected.push(name);
            }
            assert_eq!(requests.names(), &expected);
            for key in alphabet {
                assert_eq!(requests.contains(key), expected.contains(&key));
            }
        }
    }
}

#[test]
fn lto_can_preserve_an_empty_or_already_prefixed_original() {
    let mut names = WrapNames::default();
    names.insert("");
    names.insert("__wrap_λ");
    for name in ["", "__real_", "__wrap_", "__wrap_λ", "__real___wrap_λ", "__wrap___wrap_λ"] {
        assert!(names.visible_to_lto(name), "{name:?}");
    }
    for name in ["λ", "__real_λ", "__real___real___wrap_λ"] {
        assert!(!names.visible_to_lto(name), "{name:?}");
    }
}
