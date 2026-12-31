//! Exercise lexer, ownership transfer, grammar and validation together.
use bald_version_script::{DynamicList, VersionScript};
use bald_version_script_lex::{ImplicitVersion, tokenize_bytes_for};

fn check(src: &[u8], lld: bool) {
    println!("case {lld} {:?}", src);
    println!("tokens {:?}", tokenize_bytes_for(src, lld));
    match ImplicitVersion::gnu(src.to_vec()) {
        Ok(scan) => println!("implicit {:?}", scan.into_parts_for(lld)),
        Err(error) => println!("implicit error {error}"),
    }
    let names: &[&[u8]] = &[
        b"", b"a", b"foo", b"foo1", b"foo*", b"foobar", b"foo\0", b"foo\xff", b"bar", b"x", b"*", b"z", b"0",
        b"_Z3foov", b"\xff",
    ];
    let mut list = DynamicList::default();
    match list.add_bytes_for(src, lld) {
        Ok(()) => {
            for name in names {
                println!("dynamic {}", list.matches(name, false));
            }
        }
        Err(error) => println!("dynamic error {error}"),
    }
    let parsed = match VersionScript::parse_bytes_with(src, lld) {
        Ok(script) => script,
        Err(error) => {
            println!("script error {error}");
            return;
        }
    };
    println!("script {} {:?}", parsed.nodes().len(), parsed.default_node());
    for node in parsed.nodes() {
        println!("node {:?} {:?}", node.name(), node.parents);
        for cpp in [false, true] {
            for local in [false, true] {
                for pattern in node.patterns(cpp, local) {
                    println!("{cpp} {local} {:?} {:?}", &*pattern.expression_bytes(), pattern.exact_name());
                }
            }
        }
    }
    for (name, tag, first) in parsed.exact_globals() {
        println!("exact {:?} {:?} {first}", name, tag);
    }
    for &name in names {
        println!(
            "match {:?} {:?} {:?} {:?} {:?}",
            parsed.first_exact_version(name),
            parsed.classify(name),
            parsed.classify_full(name),
            parsed.classify_versioned(name, b"V1", true),
            parsed.classify_versioned(name, b"V2", false)
        );
    }
}

fn main() {
    let cases: &[&[u8]] = &[
        b"",
        b"{ };",
        b"{ foo; bar; };",
        b"{ foo; \"bar\"; foo*; };",
        b"{ global: foo; local: *; };",
        b"V1 { global: foo; }; V2 { global: foo*; } V1;",
        b"V1 { global: foo; }; V1 { global: bar; };",
        b"V1 {} V2; V2 {};",
        b"V1 {}; V2 {} V1; V3 {} V1 V2;",
        b"V1 {}; { global: foo; };",
        b"V1 { local: foo; }; V2 { global: foo; };",
        b"V1 {global: foo;}; V2 {global: foo;};",
        b"V1 { global: foo[[:digit:]]; [[.x.]]; [[=a=]]; local: *; };",
        b"V1 { global: \"foo*\"; foo\\*; \"foo\xff\"; \"\xff\"; };",
        b"\"V1\" { global: \"*\"; };",
        b"V1 {global: \"foo\0\"; local: ?;};",
        b"V1 { extern \"C++\" { \"foo()\"; }; };",
        b"V1 { extern \"Rust\" { foo; }; };",
        b"/* head */ V1 { # comment\n global: f*; local: bar; };",
        b"V1 { global: [z-a]; };",
        b"V1 { global: [a; };",
        b"V1 { global: foo; }",
        b"V1 { foo; ",
        b"V1 {global: \"foo;};",
        b"V1 {global: /* foo; };",
        b"V1 {global: foo*\\;};",
        b"V1 { local: x; global: a; };",
        b"V1 {global: foo; local: *; }; V2 {} MISSING;",
    ];
    for &src in cases {
        for lld in [false, true] {
            check(src, lld);
        }
    }
}
