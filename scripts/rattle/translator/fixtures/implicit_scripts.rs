//! A VERSION clause can be tokenized when an input is opened, transferred
//! to the driver, then merged after the bytes of the input are gone.
use bald_input_script::{directives, parse_for};
use bald_script_pattern_order::specs;
use bald_version_script::VersionScript;
use bald_version_script_lex::ImplicitVersion;

fn outcome(slot: &Option<VersionScript>) -> String {
    let Some(script) = slot else { return String::from("none") };
    let names: &[&[u8]] = &[b"a", b"b", b"a*", b"a1", b"a\xff", b"hidden", b"root", b"\xff"];
    let mut out = format!("{} {} {:?}", script.lld(), script.nodes().len(), script.default_node());
    for node in script.nodes() {
        out.push_str(&format!(" {:?}/{:?}", node.name(), node.parents));
    }
    for (name, version, first) in script.exact_globals() {
        out.push_str(&format!(" {name:?}/{version:?}/{first}"));
    }
    for name in names {
        out.push_str(&format!(
            " {:?}/{:?}/{:?}",
            script.first_exact_version(name),
            script.classify(name),
            script.classify_versioned(name, b"V", true)
        ));
    }
    out
}

fn check_tokens(body: ImplicitVersion, existing: Option<bool>, lld: bool) -> String {
    let initial = || existing.map(|mode| VersionScript::parse_with("BASE { global: root; };", mode).unwrap());
    let mut got = initial();
    let mut direct = initial();
    let raw = body.text().to_vec();
    // With an existing script the stored dialect wins. A GNU scan
    // must be redone if the existing script was read in LLVM mode.
    let merged = VersionScript::merge_implicit(&mut got, body, lld).map_err(|e| e.to_string());
    let replay = match &mut direct {
        Some(script) => script.append_bytes(&raw),
        None => VersionScript::parse_bytes_with(&raw, lld).map(|script| direct = Some(script)),
    }
    .map_err(|e| e.to_string());
    drop(raw);
    assert_eq!(merged, replay);
    // An error during validation can leave the new node in the index.
    let result = outcome(&got);
    assert_eq!(result, outcome(&direct));
    format!("{merged:?} {result}")
}

fn version(text: Vec<u8>, lld: bool) -> String {
    let mut parsed = match parse_for(&text, None, lld) {
        Ok(Some(script)) => script,
        Ok(None) => return "not-script".to_owned(),
        Err(error) => return format!("parse {error}"),
    };
    drop(text);
    let script = directives("input.ld", &mut parsed);
    assert!(parsed.version.is_empty() && parsed.implicit_version.is_none());
    drop(parsed);
    let versions = script.version.join(&b'\n');
    let mut result = format!("{} {:?} {:?}", script.has_directives(), script.entry, versions);
    if let Some(tokens) = script.implicit_version {
        assert!(!lld);
        assert_eq!(tokens.text(), versions);
        result.push_str(&check_tokens(*tokens, None, false));
        for dialect in [false, true] {
            let more = ImplicitVersion::gnu(versions.clone()).unwrap();
            result.push_str(&check_tokens(more, Some(dialect), !dialect));
        }
    } else if !script.version.is_empty() {
        assert!(lld);
        let parsed = VersionScript::parse_bytes_with(&versions, true).map_err(|e| e.to_string());
        match parsed {
            Ok(value) => result.push_str(&outcome(&Some(value))),
            Err(error) => result.push_str(&format!(" {error:?}")),
        }
    }
    result
}

fn selectors(pattern: &[u8], lld: bool, alignment: bool) -> String {
    let mut text = b"SECTIONS { .x : { *(".to_vec();
    text.extend_from_slice(pattern);
    text.extend_from_slice(b") } }");
    let mut script = match parse_for(&text, None, lld) {
        Ok(Some(script)) => script,
        Ok(None) => return "not-script".to_owned(),
        Err(error) => return format!("parse {error}"),
    };
    let mut sections = directives("implicit.ld", &mut script).sections.unwrap();
    drop(script);
    drop(text);
    let mut out = String::new();
    for update in [false, true] {
        if update {
            bald_script_sort_section::apply(&mut sections, alignment);
        }
        for spec in specs(&sections).into_iter().flatten() {
            out.push_str(&format!(" {:?} {:?}", spec.sort, spec.pattern_sorts()));
            for pat in spec.sections() {
                for name in [b".init".as_slice(), b".fini", b".init.a", b".init\xff", b".text"] {
                    out.push(if pat.matches(name) { '1' } else { '0' });
                }
            }
        }
    }
    out
}

fn main() {
    let inputs: &[&[u8]] = &[
        b"",
        b"\x7fELF",
        b"ENTRY(a)\0",
        b"ENTRY(a) VERSION { V { global: a; local: hidden; }; }",
        b"VERSION { V { global: a[0-9]; }; } VERSION { W { global: b; } V; }",
        b"VERSION { V { global: a*; local: hidden; } BASE; }",
        b"VERSION { V { global: a\\*; }; }",
        b"VERSION { V { global: \"a*\"; }; }",
        b"VERSION { V { global: a[z-a]; }; }",
        b"VERSION { V { global: a[; }; }",
        b"VERSION { V { global: a; } MISSING; }",
        b"VERSION { V { global: \"a; }; }",
        b"VERSION { V { global: a;",
        b"VERSION { V { global: a\xff; }; }",
        b"VERSION { /* head */ V { global: a; # newline\n  local: *; }; }",
    ];
    let patterns: &[&[u8]] = &[
        b".init .fini .text",
        b".init* .fini? .text",
        b".init\xff .fini\xff",
        b"\".init\xff\"",
        b"EXCLUDE_FILE(a\xff.o) .init",
        b"EXCLUDE_FILE(\"a\xff.o\") .init*",
        b"SORT_BY_NAME(.text) SORT_BY_ALIGNMENT(.init*)",
        b"SORT_NONE(.text) .init .fini",
        b"SORT_BY_INIT_PRIORITY(.init_array.*)",
        b"REVERSE(SORT_BY_NAME(.init*))",
        b"SORT_BY_NAME(SORT_BY_ALIGNMENT(.text))",
        b".init[a-z]",
        b".init[z-a]",
        b".init[",
    ];
    for lld in [false, true] {
        for input in inputs {
            println!("{lld} {:?}", version(input.to_vec(), lld));
        }
        for byte in 0..=255u8 {
            let mut input = b"VERSION { V { global: \"a".to_vec();
            input.push(byte);
            input.extend_from_slice(b"\"; }; }");
            println!("{lld} {byte} {:?}", version(input, lld));
        }
        for pattern in patterns {
            for alignment in [false, true] {
                println!("{lld} {alignment} {:?}", selectors(pattern, lld, alignment));
            }
        }
    }
}
