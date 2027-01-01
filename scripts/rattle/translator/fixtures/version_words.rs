//! Check quoted policy and the token-to-name handoff independently of
//! version validation. Include both classification and run thresholds.
use bald_symbol_pattern::{Pattern, set::StarSet, text::Text};
use bald_version_collating::{needed_bytes, normalize};
use bald_version_script_exact::{ExactWords, Word};
use bald_version_script_lex::{Tok, tokenize_bytes_for};
use bald_version_script_parse::{ParseError, Parser};
use bald_version_script_quoted::{matches_cpp, node_name_bytes, pattern_bytes};
use bald_version_wildcards::Wildcards;

fn parse(script: &[u8], lld: bool) {
    let mut words = match tokenize_bytes_for(script, lld) {
        Ok(words) => words,
        Err(error) => {
            println!("lex {error:?}");
            return;
        }
    };
    if !lld && needed_bytes(script) {
        normalize(&mut words);
    }
    let mut p = Parser::new(ExactWords::new(&mut words, lld), false, lld);
    match p.node() {
        Ok(node) => println!("node {node:?} {:?}", p.peek()),
        Err(ParseError::Malformed(text)) => println!("malformed {text:?}"),
        Err(ParseError::Unsupported(text)) => println!("unsupported {text:?}"),
    }
}

fn quoted(word: &[u8], lld: bool) {
    let name = node_name_bytes(word);
    let pattern = match pattern_bytes(word, lld) {
        Ok(pattern) => pattern,
        Err(error) => {
            println!("quoted {name:?} error {error:?}");
            return;
        }
    };
    let exact = pattern.exact_name();
    if !lld {
        assert_eq!(exact, Some(word));
    }
    let patterns = std::slice::from_ref(&pattern);
    let cpp = matches_cpp(patterns, b"_Z3foov", lld);
    println!("quoted {name:?} {exact:?} {cpp} {} {}", pattern.matches(word), pattern.matches(b"foo"));
}

fn thresholds(tokens: usize, count: usize, lld: bool) {
    let mut input = Vec::new();
    let mut original = Vec::new();
    for i in 0..count {
        let text = Text::from(format!("name{i}").as_str());
        original.push(text.as_ptr());
        input.push(Tok::Word(text));
        input.push(Tok::Semi);
    }
    input.push(Tok::Word(Text::from(b"x\xff".as_slice())));
    input.push(Tok::Semi);
    input.push(Tok::Word(Text::from("tail")));
    while input.len() < tokens {
        input.push(Tok::Semi);
    }
    let mut words = ExactWords::new(&mut input, lld);
    let run = words.take_run(0);
    assert_eq!(run.is_some(), tokens >= 65536 && count >= 4096);
    if let Some((patterns, len)) = run {
        assert_eq!(len, count * 2);
        for (i, p) in patterns.iter().enumerate() {
            let bytes = p.exact_name().unwrap();
            assert_eq!(bytes, format!("name{i}").as_bytes());
            assert_eq!(bytes.as_ptr(), original[i]);
        }
        assert!(matches!(words.get(0), Some(Tok::Word(t)) if t.is_empty()));
    }
    let raw = words.take_word(2 * count).unwrap();
    assert!(matches!(raw, Word::Other(t) if t.as_slice() == b"x\xff"));
    let exact = matches!(words.take_word(2 * count + 2), Some(Word::Exact(_)));
    assert_eq!(exact, tokens >= 65536);
    println!("threshold {tokens} {count} {lld} {exact}");
}

fn accelerated() {
    let mut patterns = vec![Pattern::parse("*"), Pattern::parse("p*"), Pattern::parse("a?b"), Pattern::parse("abc")];
    for s in ["alpha", "beta", "foo", "bar", "xx", "ab", "yy", "quux"] {
        patterns.push(Pattern::parse(&format!("*{s}*")));
    }
    // Enough globs to try constructing a searcher, too few long
    // needles to succeed. The second list reaches eight long needles.
    let short = patterns.clone();
    assert!(StarSet::new(&short).is_none());
    let fallback = Wildcards::new(&short);
    for s in ["long", "needle", "more"] {
        patterns.push(Pattern::parse(&format!("*{s}*")));
    }
    let packed = StarSet::new(&patterns).expect("packed byte searcher");
    let filter = Wildcards::new(&patterns);
    let anchors = [Pattern::parse("gg*"), Pattern::parse("h*"), Pattern::parse("a")];
    let anchor_filter = Wildcards::new(&anchors);
    assert!(!filter.has_shared_searcher());
    assert!(!fallback.has_shared_searcher());
    for prefix in 0..=255u8 {
        let mut name = vec![prefix; usize::from(prefix % 64) + 1];
        name.extend_from_slice(match prefix % 6 {
            0 => b"needle",
            1 => b"foo",
            2 => b"ab",
            3 => b"missing",
            4 => b"\xff\0",
            _ => b"quux",
        });
        name.push(prefix);
        let ordinary = filter.matches(&patterns, &name, false);
        assert_eq!(ordinary, filter.matches(&patterns, &name, true));
        assert_eq!(ordinary, (packed.matches(&name), true));
        let plain = fallback.matches(&short, &name, false);
        assert_eq!(plain, fallback.matches(&short, &name, true));
        let anchor = anchor_filter.matches(&anchors, &[prefix, b'g'], true);
        assert_eq!(anchor, (prefix == b'g' || prefix == b'h', false));
        println!("wild {prefix} {ordinary:?} {plain:?} {anchor:?}");
    }
    assert!(filter.has_shared_searcher());
    assert!(fallback.has_shared_searcher());
    assert!(!anchor_filter.has_shared_searcher());
}

fn main() {
    for lld in [false, true] {
        for ch in 0..=255u8 {
            let raw = [b'a', ch, b'z'];
            quoted(&raw, lld);
            parse(&[b"V { global: ".as_slice(), &raw, b"; };"].concat(), lld);
            parse(&[b"V { global: \"".as_slice(), &raw, b"\"; };"].concat(), lld);
            parse(&[b"V { global: [[.".as_slice(), &[ch], b".]]; [[=", &[ch], b"=]]; };"].concat(), lld);
        }
        for word in
            [b"".as_slice(), b"foo()", b"foo*", b"a\\*z", b"[z-a]", b"x[", b"\\", b"?\\?", b"*\0*", b"\xf0\x90\x80"]
        {
            quoted(word, lld);
        }
        for (tokens, count) in [(65535, 4096), (65536, 4095), (65536, 4096), (65537, 4097)] {
            thresholds(tokens, count, lld);
        }
    }
    accelerated();
}
