//! Differential driver. Each row includes a lossless bitmap of the match
//! decisions in input order. An error is observable even if no name matches.
use bald_symbol_pattern::{Pattern, character_class_len, set::StarSet, text::Text};
use std::borrow::Cow;

fn names() -> Vec<Vec<u8>> {
    let mut all = vec![Vec::new()];
    for b in 0..=255u8 {
        all.push(vec![b]);
    }
    for &x in b"a*?[\\\xff\0" {
        for &y in b"ab*?[]\\\xfe\0" {
            all.push(vec![x, y]);
            all.push(vec![x, b'a', y]);
        }
    }
    for word in [
        b"foo".as_slice(),
        b"fo\\o",
        b"a*b",
        b"abcabc",
        b"ababa",
        b"aaaab",
        b"alpha",
        b"xprefix",
        b"prefix!",
        b"abc\0def",
        b"z\xffxx",
        b"\xef\xbf\xbd",
        b"\xc3\xa9",
        b"\xe2\x82",
        b"[]",
        b"[a-",
        b"[[:digit:]]",
        b"*literal*",
    ] {
        all.push(word.to_vec());
    }
    all
}

fn check(expr: &[u8], names: &[Vec<u8>]) {
    let text = Text::from(expr);
    println!("input {:?} {:?} {:?}", expr, text, character_class_len(expr));
    assert_eq!(text.into_vec(), expr);
    for lld in [false, true] {
        for section in [false, true] {
            let parsed =
                if section { Pattern::parse_section_bytes(expr, lld) } else { Pattern::parse_bytes(expr, lld) };
            let p = match parsed {
                Ok(p) => p,
                Err(e) => {
                    println!("err {e}");
                    continue;
                }
            };
            let original = p.expression_bytes();
            let owned = matches!(original, Cow::Owned(_));
            let mut bitmap = vec![0u8; names.len().div_ceil(8)];
            for (i, name) in names.iter().enumerate() {
                if p.matches(name) {
                    bitmap[i / 8] |= 1 << (i % 8);
                }
            }
            println!("ok {:?} {:?} {:?} {} {:?}", p.exact_name(), &*original, p.text().as_bytes(), owned, bitmap);
            assert_eq!(p.is_wildcard(), p.exact_name().is_none());
            assert_eq!(p.clone().into_exact().ok().as_deref(), p.exact_name());
        }
    }
}

fn packed() {
    let mut patterns = vec![Pattern::parse("prefix*"), Pattern::parse("a?b")];
    for token in ["foo", "bar", "baz", "abc", "aaa", "def", "xyz", "quux"] {
        patterns.push(Pattern::parse(&format!("*{token}*")));
    }
    assert!(StarSet::new(&patterns[..9]).is_none());
    let Some(set) = StarSet::new(&patterns) else {
        println!("no packed searcher");
        return;
    };
    for size in [0, 1, 15, 16, 17, 31, 32, 63, 64, 127] {
        for token in [b"foo".as_slice(), b"quux", b"prefix", b"a\xffb", b"baz", b"miss"] {
            let mut name = vec![0xff; size];
            name.extend_from_slice(token);
            let result = set.matches(&name);
            assert_eq!(result, patterns.iter().any(|p| p.matches(&name)));
            println!("packed {size} {:?} {result}", token);
        }
    }
}

fn main() {
    let names = names();
    let fixed: &[&[u8]] = &[
        b"",
        b"*",
        b"?",
        b"**",
        b"*ab*ab*",
        b"a**b*",
        b"*abc",
        b"abc*",
        b"abc\0def",
        b"[a-c]",
        b"[!a]",
        b"[^a]",
        b"[!]",
        b"[^]",
        b"[]a]",
        b"[-a]",
        b"[a-]",
        b"[[]",
        b"[[.a.]]",
        b"[[=a=]]",
        b"[[.ab.]]",
        b"[[:unknown:]]",
        b"[a[:bad:]]",
        b"[[:digit:]]",
        b"[a-",
        b"[z-a]",
        b"[]",
        b"[!",
        b"[\\]",
        b"[a\\",
        b"[",
        b"*[",
        b"*\\",
        b"\\",
        b"fo\\o",
        b"a\\*b",
        b"\\[",
        b"\\?",
        b"a\\**",
        b"a\\?*",
        b"*\\x",
        b"\\a*\\b",
        b"\xff",
        b"\xff*",
        b"*\xff?",
        b"[\x80-\xff]",
        b"[\xff-a]",
        b"\xff\\*",
        b"\0",
        b"\xc3\xa9",
        b"\xed\xa0\x80",
        b"\xf0\x90\x80",
        b"\xef\xbf\xbd",
        b"\xe2\x82x",
    ];
    for &expr in fixed {
        check(expr, &names);
    }
    for class in
        ["alnum", "alpha", "blank", "cntrl", "digit", "graph", "lower", "print", "punct", "space", "upper", "xdigit"]
    {
        check(format!("[[:{class}:]]").as_bytes(), &names);
        check(format!("[![:{class}:]]").as_bytes(), &names);
    }
    let alphabet = b"a*?[]\\-\xff";
    for &a in alphabet {
        for &b in alphabet {
            for &c in alphabet {
                check(&[a, b, c], &names);
            }
        }
    }
    packed();
}
