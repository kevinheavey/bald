use bald_version_script::{ExportVersion, VersionScript};

const V: Option<ExportVersion> = Some(ExportVersion::Node(0));
const W: Option<ExportVersion> = Some(ExportVersion::Node(1));
const BASE: Option<ExportVersion> = Some(ExportVersion::Base);

fn scope(label: &str, rules: &[(bool, &str)]) -> String {
    let patterns: String = rules.iter().filter_map(|&(hit, pattern)| hit.then_some(pattern)).collect();
    if patterns.is_empty() { patterns } else { format!("{label}: {patterns}") }
}

// The expected results below are ordered tables. A matching hidden rule
// terminates the search just as a matching export does.
fn winner(rules: &[(bool, Option<ExportVersion>)]) -> Option<ExportVersion> {
    rules.iter().find(|&&(hit, _)| hit).map_or(BASE, |&(_, version)| version)
}

#[test]
fn all_rule_subsets_in_both_modes() {
    for bits in 0..256 {
        let [eg, el, g, l, sg, sl, later, lld] = std::array::from_fn(|i| bits & (1 << i) != 0);
        let globals = scope("global", &[(eg, "n;"), (g, "n*;"), (sg, "*;")]);
        let locals = scope("local", &[(el, "n;"), (l, "*n;"), (sl, "*;")]);
        let other = scope("local", &[(later, "*n*;")]);
        let text = format!("V {{ {globals} {locals} }}; W {{ {other} }};");
        let script = VersionScript::parse_with(&text, lld).unwrap();
        let plain =
            winner(&[(eg, V), (el, None), (lld && later, None), (g, V), (l || later, None), (sg, V), (sl, None)]);
        // The full spelling starts with n but no longer ends with n.
        let full = winner(&[(lld && later, None), (g, V), (later, None), (sg, V), (sl, None)]);
        let named = winner(&[(eg, V), (el, None), (g, V), (!lld && sg, V), (l, None), (sg, V), (sl, None), (true, V)]);
        assert_eq!(script.classify(b"n"), plain, "{text} lld={lld}");
        assert_eq!(script.classify_full(b"n"), plain, "{text} lld={lld}");
        for accelerate in [false, true] {
            let explicit = plain.filter(|version| *version != ExportVersion::Base);
            assert_eq!(script.classify_explicit(b"n", accelerate), explicit, "{text} lld={lld}");
            assert_eq!(
                VersionScript::decode_class(script.class_code(b"n", accelerate)),
                Some(plain),
                "{text} lld={lld}"
            );
        }
        for default in [false, true] {
            let at = if default { "@@" } else { "@" };
            let (v, w) = if default && lld {
                (if el { None } else { V }, if el { None } else { W })
            } else {
                (named, if later { None } else { W })
            };
            for (tag, direct) in [("V", Some(v)), ("W", Some(w)), ("Missing", None)] {
                let name = format!("n{at}{tag}");
                let context = format!("{text} {name} lld={lld}");
                assert_eq!(script.classify_versioned(b"n", tag.as_bytes(), default), direct, "{context}");
                let expected = direct.unwrap_or(BASE);
                assert_eq!(script.classify(name.as_bytes()), expected, "{context}");
                assert_eq!(script.classify_full(name.as_bytes()), full, "{context}");
                for accelerate in [false, true] {
                    assert_eq!(script.classify_explicit(name.as_bytes(), accelerate), expected, "{context}");
                    let code = script.class_code(name.as_bytes(), accelerate);
                    assert_eq!(VersionScript::decode_class(code), Some(expected), "{context}");
                }
            }
        }
    }
}

#[test]
fn cross_node_precedence_and_default_bit() {
    for lld in [false, true] {
        let text = "V { global: pl*; n*; }; W { local: p*; n; };";
        let script = VersionScript::parse_with(text, lld).unwrap();
        assert_eq!(script.classify(b"plain"), if lld { None } else { V });
        assert_eq!(script.classify(b"n"), None);
        assert_eq!(script.classify(b"n@V"), V);
        assert_eq!(script.classify(b"n@@V"), if lld { None } else { V });
        assert_eq!(script.classify(b"n@W"), None);
        assert_eq!(script.classify(b"n@Missing"), BASE);
    }
}

#[test]
fn unknown_versions_try_the_full_exact_spelling_before_base() {
    for lld in [false, true] {
        let text = r#"V { }; W { global: "n@Unknown"; local: "n@@Unknown"; "n@V"; n*; };"#;
        let script = VersionScript::parse_with(text, lld).unwrap();
        assert_eq!(script.classify(b"n@V"), V);
        assert_eq!(script.classify_full(b"n@V"), None);
        assert_eq!(script.classify(b"n@Unknown"), W);
        assert_eq!(script.classify(b"n@@Unknown"), None);
        let script = script.with_default_version("Default");
        assert_eq!(script.classify(b"other"), Some(ExportVersion::Node(0)));
        assert_eq!(script.classify_explicit(b"other", false), None);
        assert_eq!(script.classify(b"n@Missing"), BASE);
        assert_eq!(script.classify(b"n@Unknown"), Some(ExportVersion::Node(2)));
    }
}
