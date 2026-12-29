use super::*;

#[test]
fn filter_preserves_matches_for_every_two_byte_prefix() {
    for patterns in [
        vec!["Py*", "_Py*", "__Z*", "_init", "*"],
        vec!["x*", "ab*", "xy*"],
        vec!["a?", "[[:alpha:]]*", "*tail"],
        vec!["begin*middle*end", "literal", "*"],
        vec!["é*", "a\\*b"],
        vec!["*abc*", "*bcd*", "*cde*", "*def*", "*ghi*", "*ijk*", "*klm*", "*xyz*", "literal", "*"],
        vec![""],
        vec![],
    ] {
        let patterns: Vec<_> = patterns.into_iter().map(Pattern::parse).collect();
        let filter = Wildcards::new(&patterns);
        let check = |name: &[u8]| {
            let specific = patterns
                .iter()
                .any(|pattern| !matches!(pattern, Pattern::Any | Pattern::Exact(_)) && pattern.matches(name));
            let star = patterns.iter().any(|p| matches!(p, Pattern::Any));
            let actual = filter.matches(&patterns, name, true);
            assert_eq!(actual, (specific, star), "{name:?}");
        };
        check(b"");
        for first in 0..=255u8 {
            check(&[first]);
            for second in 0..=255u8 {
                check(&[first, second]);
                check(&[first, second, b'm', b'i', b'd', b't', b'a', b'i', b'l']);
            }
        }
        for name in "éclair|begin middle end|xy|Py_Initialize|abcdef|literal|a xyz b".split('|') {
            check(name.as_bytes());
        }
    }
}

#[test]
fn indexed_globs_match_as_each_does() {
    let mut texts: Vec<String> = (0..300).map(|i| format!("*name{i}*tail*")).collect();
    texts.extend((0..300).map(|i| format!("pre{i}*mid?dle*")));
    texts
        .extend(["ab?", "*x[0-9]long_text", "[ab]cdefgh*z", "*esc\\*aped*", "*lead?ing[[:digit:]]*"].map(String::from));
    let patterns: Vec<_> = texts.iter().map(|text| Pattern::parse(text)).collect();
    let (filter, each) = (Wildcards::new(&patterns), |name: &[u8]| patterns.iter().any(|p| p.matches(name)));
    let names = (0..700).flat_map(|i| {
        [format!("a_name{i}_tail"), format!("name{i}"), format!("pre{i}_mid_dle"), format!("xpre{i}mid.dle")]
    });
    let extra =
        ["", "abc", "ab", "qx7long_text", "bcdefghz", "cdefghz", "an_esc*aped", "esc_aped", "lead.ing4", "leading"];
    let mut found = 0;
    for name in names.chain(extra.map(String::from)) {
        let name = name.as_bytes();
        for accelerate in [false, true] {
            assert_eq!(filter.matches(&patterns, name, accelerate), (each(name), false), "{name:?}");
        }
        found += usize::from(each(name));
    }
    assert!(found > 600);
}

#[test]
fn many_globs_over_many_names_take_no_product_of_both() {
    let patterns: Vec<_> = (0..20_000).map(|i| Pattern::parse(&format!("*key{i}x*end?"))).collect();
    let filter = Wildcards::new(&patterns);
    let found = (0..200_000).filter(|i| filter.matches(&patterns, format!("a_key{i}x_end1").as_bytes(), true).0);
    assert_eq!(found.count(), 20_000);
}
