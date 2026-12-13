//! Exercise indices on both sides of 127 and a disconnected recursive pair.
use super::{compile, contradiction, link};
use bald_validate_wasm::{Coverage, Runtime, validate};
use std::fmt::Write;
use wasmparser::{Operator, Parser, Payload};

const CYCLE: &str = r#"
int cycleB(int);
__attribute__((noinline)) int cycleA(int x) { return x ? cycleB(x-1) : 11; }
__attribute__((noinline)) int cycleB(int x) { return x ? cycleA(x-1) : 13; }
"#;

// Two helpers of the same type and body size cross the one-byte index
// boundary. The first adds 1 and the last doubles its argument.
fn permute(inputs: &[&[u8]], image: &[u8], gc: bool, runtime: Runtime, original: Coverage) {
    let mut calls = Vec::new();
    let mut bodies = Vec::new();
    let mut names = 0..0;
    for payload in Parser::new(0).parse_all(image) {
        let payload = payload.unwrap();
        if let Payload::CodeSectionEntry(b) = payload {
            bodies.push(b.range().start as usize..b.range().end as usize);
            let mut reader = b.get_operators_reader().unwrap();
            while !reader.eof() {
                let (op, at) = reader.read_with_offset().unwrap();
                if let Operator::Call { function_index } = op {
                    calls.push((at as usize + 1, function_index as usize));
                }
            }
        } else if let Payload::CustomSection(c) = payload
            && c.name() == "name"
        {
            names = c.data_offset() as usize..c.range().end as usize;
        }
    }
    let mut changed = image.to_vec();
    let (a, first) = calls[0];
    let (b, last) = calls[129];
    assert!(first < 128 && last >= 128);
    changed[a..a + 5].copy_from_slice(&image[b..b + 5]);
    changed[b..b + 5].copy_from_slice(&image[a..a + 5]);
    contradiction(inputs, &changed, gc, runtime, "wrong call");

    // Also swap the names. The fields and names now agree, but these
    // are still the wrong implementations for their input definitions.
    for (from, to) in [(b"f000", b"f129"), (b"f129", b"f000")] {
        let start = names.start + image[names.clone()].windows(4).position(|w| w == from).unwrap();
        changed[start..start + 4].copy_from_slice(to);
    }
    contradiction(inputs, &changed, gc, runtime, "ordinary");

    // Swapping both bodies as well is a valid alternative placement.
    changed[bodies[first].clone()].copy_from_slice(&image[bodies[last].clone()]);
    changed[bodies[last].clone()].copy_from_slice(&image[bodies[first].clone()]);
    assert_eq!(validate(inputs, &changed, "entry", gc, runtime).unwrap(), original);
}

#[test]
#[ignore = "requires clang --target=wasm32, Node and Bald"]
fn wide_indices_and_recursive_components() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let mut decls = String::new();
    let mut defs = String::new();
    let mut entry = String::from("int entry(void) { int x=4;");
    for i in 0..130 {
        let operation = if i == 129 { "x*2" } else { "x+1" };
        writeln!(decls, "int f{i:03}(int);").unwrap();
        writeln!(defs, "int f{i:03}(int x) {{ return {operation}; }}").unwrap();
        writeln!(entry, "x = f{i:03}(x);").unwrap();
    }
    let app = compile(dir, "app", &(decls + &entry + "return x;}"));
    let lib = compile(dir, "lib", &(defs + CYCLE));
    let inputs = [app.as_slice(), lib.as_slice()];
    for (gc, runtime) in [(true, Runtime::Bald), (false, Runtime::BaldIncremental)] {
        let (image, _) = link(dir, runtime, gc, 266);
        let got = validate(&inputs, &image, "entry", gc, runtime).unwrap();
        assert_eq!((got.functions, got.fields, got.discarded), if gc { (131, 130, 2) } else { (133, 132, 0) });
        permute(&inputs, &image, gc, runtime, got);
    }
    let app = compile(dir, "app", "int cycleA(int); int entry(void) {return cycleA(3);}");
    let (image, _) = link(dir, Runtime::Bald, true, 13);
    let got = validate(&[&app, &lib], &image, "entry", true, Runtime::Bald).unwrap();
    assert_eq!((got.functions, got.fields, got.discarded), (3, 3, 130));
}
