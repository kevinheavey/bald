//! Direct coverage of quoted version names, independent of the lexer.
use bald_symbol_pattern::Pattern;
use bald_version_script_quoted::{matches_cpp, node_name_bytes, pattern_bytes};

fn quoted(lld: bool, word: &[u8]) {
    // A node includes the quote bytes. The policy for a pattern is
    // separate. Neither value may retain the parser's temporary input.
    let (node, parsed) = {
        let tmp = word.to_vec();
        (node_name_bytes(&tmp), pattern_bytes(&tmp, lld))
    };
    assert_eq!(node.len(), word.len() + 2);
    assert_eq!(node[0], b'"');
    assert_eq!(&node[1..node.len() - 1], word);
    assert_eq!(node[node.len() - 1], b'"');
    let pattern = match parsed {
        Ok(pattern) => pattern,
        Err(e) => {
            assert!(lld);
            println!("error {node:?} {e:?}");
            return;
        }
    };
    if !lld {
        assert_eq!(pattern.exact_name(), Some(word));
        assert!(pattern.matches(word));
    }
    let list = [Pattern::exact_bytes(b"unrelated"), pattern];
    let cpp = matches_cpp(&list, b"_Z3foov", lld);
    if word == b"foo*" || word == b"f[o]o()" {
        assert_eq!(cpp, lld);
    }
    let raw = matches_cpp(&list, word, lld);
    let other = matches_cpp(&list, b"x\xef\xbf\xbdy", lld);
    if word.len() == 3 && word[1] >= 128 {
        assert!(raw);
        assert!(!other);
    }
    println!("word {lld} {node:?} {:?} {cpp} {raw} {other}", list[1].exact_name());
}

fn expect(lld: bool, raw: &[u8], name: &[u8]) {
    // A failed demangle falls back to the original bytes. A successful
    // demangle must not try the raw spelling again on a mismatch.
    assert!(!matches_cpp(&[], raw, lld));
    let patterns = [Pattern::exact_bytes(b""), Pattern::exact_bytes(name)];
    assert!(matches_cpp(&patterns, raw, lld));
    let literal = matches_cpp(&[Pattern::exact_bytes(raw)], raw, lld);
    assert_eq!(literal, name == raw);
    println!("cpp {lld} {raw:?} {name:?} {literal}");
}

fn main() {
    for lld in [false, true] {
        for word in [b"".as_slice(), b"foo*", b"f[o]o()", b"foo()", b"[a-", b"[]", b"\\*", b"\\", b"\"", b"\0", b"\xff"]
        {
            quoted(lld, word);
        }
        for (raw, gnu, llvm) in [
            (b"_Z3foov".as_slice(), b"foo()".as_slice(), b"foo()".as_slice()),
            (b"__Z3foov", b"__Z3foov", b"foo()"),
            (b"._Z3foov", b".foo()", b".foo()"),
            (b"_Z3fooi", b"foo(int)", b"foo(int)"),
            (b"_ZN1A1fEv", b"A::f()", b"A::f()"),
            (b"_Z3foov@@V", b"foo()@@V", b"_Z3foov@@V"),
            (b"?foo@@YAXXZ", b"?foo@@YAXXZ", b"void __cdecl foo(void)"),
            (b"_Z3foo\xff", b"_Z3foo\xff", b"_Z3foo\xff"),
            (b"_Z3foov\0", b"_Z3foov\0", b"_Z3foov\0"),
        ] {
            expect(lld, raw, if lld { llvm } else { gnu });
        }
        for byte in 0..=255u8 {
            quoted(lld, &[b'x', byte, b'y']);
            let mut raw = b"_Z3foov@".to_vec();
            raw.push(byte);
            // GNU puts the version suffix back as text. LLVM rejects
            // this spelling and so the fallback retains the raw byte.
            let mut gnu = b"foo()@".to_vec();
            if byte >= 128 {
                gnu.extend_from_slice(b"\xef\xbf\xbd");
            } else {
                gnu.push(byte);
            }
            expect(lld, &raw, if lld { &raw } else { &gnu });
        }
    }
}
