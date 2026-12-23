use bald_symbol_pattern::Pattern;
use bald_version_wildcards::any::AnyPattern;

/// Every string of up to `len` letters of `abz`.
fn names(len: usize) -> Vec<String> {
    let mut all = vec![String::new()];
    let mut from = 0;
    for _ in 0..len {
        let until = all.len();
        for at in from..until {
            all.extend(["a", "b", "z"].map(|letter| format!("{}{letter}", all[at])));
        }
        from = until;
    }
    all
}

#[test]
fn many_patterns_match_what_each_matches() {
    let words = names(3);
    let long = "ab".repeat(100);
    let probes: Vec<String> =
        names(5).into_iter().chain([long.clone(), format!("{long}z"), format!("z{long}")]).collect();
    let mut seed = 5u64;
    let mut next = |below: usize| {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (seed >> 33) as usize % below
    };
    for round in 0..300 {
        let mut text: Vec<String> = (0..next(9))
            .map(|_| {
                let word = &words[next(words.len())];
                match next(5) {
                    0 | 1 => format!("{word}*"),
                    2 | 3 => format!("*{word}"),
                    _ => format!("a?{word}*b"),
                }
            })
            .collect();
        if round % 10 == 0 {
            text.push(format!("*{long}"));
        }
        let patterns: Vec<Pattern> = text.iter().map(|text| Pattern::parse(text)).collect();
        let any: AnyPattern = patterns.iter().cloned().collect();
        for name in &probes {
            let expected = patterns.iter().any(|pattern| pattern.matches(name.as_bytes()));
            assert_eq!(any.matches(name.as_bytes()), expected, "{text:?} on {name}");
        }
    }
}
