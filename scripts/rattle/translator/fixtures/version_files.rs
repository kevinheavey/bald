//! GNU joins version files before validation. LLVM checks each file and
//! appends its nodes. A cached parse can come from either grammar.
use bald_args_implicit_directives::version_files;
use bald_version_script::VersionScript;

fn details(script: &VersionScript) -> String {
    let mut inventory = format!("{} {:?}", script.lld(), script.default_node());
    for node in script.nodes() {
        inventory.push_str(&format!(" {:?} {:?}", node.name(), node.parents));
    }
    for (name, version, first) in script.exact_globals() {
        inventory.push_str(&format!(" {name:?} {version:?} {first}"));
    }
    for name in [b"".as_slice(), b"foo", b"foo*", b"foo2", b"bar", b"raw\xff", b"raw\xfe", b"x", b"y"] {
        let fast = script.classify_explicit(name, true);
        assert_eq!(fast, script.classify_explicit(name, false));
        inventory.push_str(&format!(
            " {fast:?} {:?} {:?} {:?}",
            script.first_exact_version(name),
            script.classify_versioned(name, b"A", true),
            script.classify_versioned(name, b"B", false)
        ));
    }
    inventory
}

fn load(inputs: &[&[u8]], read_lld: bool, merge_lld: bool) -> Result<String, String> {
    let mut pending = Vec::new();
    for (i, &text) in inputs.iter().enumerate() {
        let source = text.to_vec();
        let original = source.as_ptr();
        let file = VersionScript::check_syntax_owned(source, read_lld).map_err(|e| format!("file {i} {e}"))?;
        assert_eq!(file.bytes(), text);
        assert_eq!(file.bytes().as_ptr(), original);
        pending.push(file);
    }
    let saved = pending.clone();
    let result = version_files(pending, merge_lld).map(|v| details(&v)).map_err(|e| format!("merge {e}"));
    // Consuming a cloned CheckedText must not mutate a shared index.
    for (file, &original) in saved.iter().zip(inputs) {
        assert_eq!(file.bytes(), original);
    }
    let second = version_files(saved, merge_lld).map(|v| details(&v)).map_err(|e| format!("merge {e}"));
    assert_eq!(result, second);
    if !merge_lld {
        let full = inputs.join(&b'\n');
        let once = VersionScript::parse_bytes_with(&full, false).map(|v| details(&v)).map_err(|e| format!("merge {e}"));
        assert_eq!(result, once);
    }
    result
}

fn check(inputs: &[&[u8]]) {
    for lld in [false, true] {
        let local = load(inputs, lld, lld);
        let other = load(inputs, !lld, lld);
        assert_eq!(local, other);
        println!("{lld} {local:?}");
    }
}

fn main() {
    let inputs: &[&[u8]] = &[
        b"",
        b"/* empty */",
        b"A {global: foo;};",
        b"A {global: foo*; local: *;};",
        b"B {global: bar; } A;",
        b"A {global: y; } B;",
        b"B {local: foo;};",
        b"B {global: \"raw\xff\"; \"raw\xfe\"; };",
        b"B {global: raw\xff; };",
        b"B {global: \"foo*\"; };",
        b"B {global: foo\\*; };",
        b"B {global: foo[[:digit:]]; };",
        b"B {global: [z-a]; };",
        b"B {global: foo[; };",
        b"B {global: \"foo; };",
        b"{ global: x; local: *; };",
        b"X { global: x; } MISSING;",
        b"X {global: y; }",
        b"X {global: y; }; # trailing comment",
    ];
    check(&[]);
    for &first in inputs {
        check(&[first]);
        for &second in inputs {
            check(&[first, second]);
        }
    }
    check(&[b"A {};", b"B {} A;", b"C {} B A;"]);
    check(&[b"B {} A;", b"A {};", b"C {} B A;"]);
}
