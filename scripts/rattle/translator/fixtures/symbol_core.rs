//! Retain every decision in a fixed order. This driver is also used on
//! the dependency-free GNU matcher and LLVM grammar items in isolation.
use bald_llvm_glob as llvm;
use bald_symbol_pattern as gnu;

fn grammar(p: &[u8]) -> u32 {
    let g = gnu::character_class_len(p).unwrap_or(0);
    let l = match llvm::class_len(p) {
        Ok(value) => value.unwrap_or(0),
        Err(error) => {
            assert_eq!(error, "invalid glob pattern: reversed character range");
            31
        }
    };
    assert!(g <= p.len() && g < 31);
    assert!(l == 31 || (l <= p.len() && l < 31));
    g as u32 | ((l as u32) << 5) | (u32::from(llvm::has_wildcards(p)) << 10)
}

fn flags(p: &[u8]) -> u32 {
    let mut outcome = grammar(p);
    let names: [&[u8]; 17] = [
        b"", b"\0", b"\xff", b"*", b"?", b"[", b"]", b"\\", b"a", b"b", b"ab", b"ba", b"a\0b", b"a\xffb", b"[[",
        b"\xff\\", b"abababa",
    ];
    let spelling = std::str::from_utf8(p).ok();
    for (i, name) in names.iter().enumerate() {
        let hit = gnu::matches_glob_bytes(p, name);
        assert_eq!(gnu::matches_wildcard_bytes(p, name), hit);
        if let Some(text) = spelling {
            assert_eq!(gnu::matches_glob(text, name), hit);
        }
        if hit {
            outcome |= 1 << (11 + i);
        }
    }
    outcome
}

fn short_patterns() {
    let alphabet = b"\0\xff*?[]!^ab-\\";
    let mut buf = [0u8; 5];
    let mut count = 1;
    let mut total = 0;
    let mut results = Vec::new();
    for len in 0..=buf.len() {
        for index in 0..count {
            let mut value = index;
            for byte in &mut buf[..len] {
                *byte = alphabet[value % alphabet.len()];
                value /= alphabet.len();
            }
            results.push(flags(&buf[..len]));
            total += 1;
            if results.len() == 256 {
                println!("{total} {results:?}");
                results.clear();
            }
        }
        count *= alphabet.len();
    }
    assert_eq!(total, 271453);
    println!("{total} {results:?}");
}

fn members(p: &[u8], out: &mut Vec<u32>) {
    out.push(grammar(p));
    for chunk in 0..8u8 {
        let mut mask = 0u32;
        for bit in 0..32u8 {
            if gnu::matches_glob_bytes(p, &[chunk * 32 + bit]) {
                mask |= 1 << bit;
            }
        }
        out.push(mask);
    }
}

fn main() {
    short_patterns();
    let mut sets = Vec::new();
    for kind in [
        "alnum",
        "alpha",
        "blank",
        "cntrl",
        "digit",
        "graph",
        "lower",
        "print",
        "punct",
        "space",
        "upper",
        "xdigit",
        "unknown",
        "ALPHA",
        "",
        "digit:][:alpha",
    ] {
        for prefix in ["", "!", "^", "a"] {
            let expr = format!("[{prefix}[:{kind}:]]");
            members(expr.as_bytes(), &mut sets);
        }
    }
    println!("named {sets:?}");
    for byte in 0..=255u8 {
        let mut out = Vec::new();
        for mark in [b'.', b'='] {
            let group = [b'[', b'[', mark, byte, mark, b']', b']'];
            for len in 0..=group.len() {
                members(&group[..len], &mut out);
            }
        }
        members(&[b'[', b'\\', byte, b']'], &mut out);
        members(&[b'[', b']', b'-', byte, b']'], &mut out);
        members(&[b'[', b'!', byte, b'-', b']'], &mut out);
        let padded = [byte, 11, 0, 11, byte];
        let trimmed = gnu::bytes::trim_list_space(&padded);
        println!("{byte} {out:?} {trimmed:?}");
    }
    let mut long = vec![b'a'; 4096];
    let mut decisions = Vec::new();
    for tail in [b'b', b'a', 0, 255] {
        long.push(tail);
        for p in [b"*aa*aa*a?b".as_slice(), b"*[!a]*", b"*a[[:alpha:]]", b"**\\*", b"*a[", b"*aa[.-"] {
            decisions.push(gnu::matches_glob_bytes(p, &long));
        }
        long.pop();
    }
    println!("backtracking {decisions:?}");
}
