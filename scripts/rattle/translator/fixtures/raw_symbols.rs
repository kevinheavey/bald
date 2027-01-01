//! Force the raw pattern representation even when the metacharacters are
//! all ASCII. In particular a nested POSIX class has a different length
//! in the two grammars, which changes what must match after the class.
use bald_symbol_pattern::{Pattern, text::Text};

type Decision = Result<bool, &'static str>;

fn check(section: bool, expr: &[u8], name: &[u8], gnu: Decision, llvm: Decision) {
    for (lld, expected) in [(false, gnu), (true, llvm)] {
        let mut input = expr.to_vec();
        let parsed =
            if section { Pattern::parse_section_bytes(&input, lld) } else { Pattern::parse_bytes(&input, lld) };
        input.fill(0);
        drop(input);
        let text = Text::from(expr);
        let result = match parsed {
            Ok(p) => {
                assert!(matches!(p, Pattern::Raw(_)));
                let matched = p.matches(name);
                let bytes = p.expression_bytes();
                assert_eq!(p.text(), String::from_utf8_lossy(&bytes));
                assert_ne!(bytes.as_ref(), p.text().as_bytes());
                if let Some(exact) = p.exact_name() {
                    assert_eq!(exact, &*bytes);
                    assert_eq!(matched, exact == name);
                }
                println!("{text:?} {section} {lld} {bytes:?} {name:?} {} {matched}", p.is_wildcard());
                Ok(matched)
            }
            Err(reason) => {
                println!("{text:?} {section} {lld} {reason}");
                Err(reason)
            }
        };
        assert_eq!(result, expected);
    }
}

fn main() {
    let yes = Ok(true);
    let no = Ok(false);
    let trailing = Err("invalid glob pattern: trailing backslash");
    let unclosed = Err("invalid glob pattern: unmatched '['");
    let reversed = Err("invalid glob pattern: reversed character range");
    check(false, b"\xff", b"\xef\xbf\xbd", no, no);
    check(false, b"\xff\0q", b"\xff\0q", yes, yes);
    check(false, b"\xff?", b"\xff\xc3\xa9", no, no);
    check(false, b"\xff??", b"\xff\xc3\xa9", yes, yes);
    check(false, b"\xff[[:digit:]]", b"\xff7", yes, no);
    check(false, b"\xff[[:digit:]]", b"\xffg]", no, yes);
    check(false, b"\xff[!]", b"\xff\x80", no, yes);
    check(false, b"\xff[\x80-\xff]", b"\xff\x80", yes, yes);
    check(false, b"\xff[\xff-\x80]", b"\xff\x80", no, reversed);
    check(false, b"\xff[", b"\xff[", yes, unclosed);
    check(false, b"\xff[a-", b"\xff[a-", no, unclosed);
    check(false, b"\xff*\\", b"\xff\\", no, trailing);
    check(false, b"\xffa\\z", b"\xffaz", yes, no);
    check(true, b"\xffa\\z", b"\xffaz", no, yes);
    check(false, b"\xff\\", b"\xff\\", yes, yes);
    check(true, b"\xff\\", b"\xff\\", yes, trailing);
    check(false, b"\xff\\*", b"\xff*", yes, yes);
    check(true, b"\xff\\*", b"\xff*", no, yes);
}
