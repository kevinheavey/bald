//! Compile real Wasm objects, then check the unmodified linked modules.
//! Only the linker's original publications are executed in Node.
#![forbid(unsafe_code)]
#![cfg(not(kani))]

use bald_validate_wasm::{Coverage, Error, Runtime, validate};
use std::fs;
use std::path::Path;
use std::process::Command;
use wasmparser::{Operator, Parser, Payload, Validator};

mod memory64;
mod wide;

const APP: &str = r#"
extern int left(int), right(int);
int entry(void) { return left(4) + right(7); }
int unused(void) { return right(3); }
"#;
const LIB: &str = r#"
int left(int x) { return x + 3; }
int right(int x) { return x * 2; }
int spare(int x) { return x - 1; }
"#;

fn run(command: &mut Command) -> String {
    let output = command.output().unwrap_or_else(|e| panic!("{command:?}: {e}"));
    let log = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{command:?}: {log}");
    log.into_owned()
}

fn compile(dir: &Path, name: &str, source: &str) -> Vec<u8> {
    compile_for(dir, name, source, "--target=wasm32")
}

fn compile_for(dir: &Path, name: &str, source: &str, target: &str) -> Vec<u8> {
    let file = format!("{name}.c");
    fs::write(dir.join(&file), source).unwrap();
    run(Command::new("clang").current_dir(dir).args([target, "-O2", "-ffreestanding", "-c", &file]));
    fs::read(dir.join(format!("{name}.o"))).unwrap()
}

fn link(dir: &Path, runtime: Runtime, gc: bool, expected: i32) -> (Vec<u8>, String) {
    link_for(dir, runtime, gc, expected, false)
}

fn link_for(dir: &Path, runtime: Runtime, gc: bool, expected: i32, memory64: bool) -> (Vec<u8>, String) {
    let mut ld = if runtime == Runtime::Lld {
        Command::new("wasm-ld")
    } else {
        let linker = std::env::var_os("BALD_TEST_LINKER").expect("set BALD_TEST_LINKER to Bald");
        let mut ld = Command::new(fs::canonicalize(linker).unwrap());
        ld.args(["-flavor", "wasm", "--stats"]);
        if runtime == Runtime::BaldIncremental {
            ld.args(["--incremental", "--cache=cache"]);
        } else {
            ld.arg("--no-incremental");
        }
        ld
    };
    if memory64 {
        ld.arg("-mwasm64");
    }
    let log = run(ld
        .current_dir(dir)
        .args(["--no-entry", "--export=entry"])
        .arg(if gc { "--gc-sections" } else { "--no-gc-sections" })
        .args(["-o", "out.wasm", "app.o", "lib.o"]));
    let js = r#"
        const m = new WebAssembly.Module(require('fs').readFileSync('out.wasm'));
        const value = new WebAssembly.Instance(m).exports.entry();
        if (value !== Number(process.argv[1])) throw new Error('entry returned ' + value);
    "#;
    run(Command::new("node").current_dir(dir).args(["-e", js]).arg(expected.to_string()));
    (fs::read(dir.join("out.wasm")).unwrap(), log)
}

// Keep the changed image syntactically valid and well typed. A structural
// Wasm validator alone must not reject any of these controls.
fn contradiction(inputs: &[&[u8]], image: &[u8], gc: bool, runtime: Runtime, reason: &str) {
    Validator::new().validate_all(image).unwrap();
    let result = validate(inputs, image, "entry", gc, runtime);
    assert!(matches!(&result,Err(Error::Contradiction(s)) if s.contains(reason)), "expected {reason}: {result:?}");
}

fn wrong_target(inputs: &[&[u8]], image: &[u8], gc: bool, runtime: Runtime) {
    let mut fields = Vec::new();
    for payload in Parser::new(0).parse_all(image) {
        if let Payload::CodeSectionEntry(body) = payload.unwrap() {
            let mut reader = body.get_operators_reader().unwrap();
            while !reader.eof() {
                let (op, at) = reader.read_with_offset().unwrap();
                if let Operator::Call { function_index } = op {
                    assert_eq!(reader.original_position(), at + 6);
                    fields.push((at as usize + 1, function_index));
                }
            }
        }
    }
    assert_eq!(fields.len(), if gc { 2 } else { 3 });
    assert_ne!(fields[0].1, fields[1].1);
    // Both targets have i32 -> i32 type. Copy a complete, otherwise
    // valid field from one call to the other.
    let mut wrong = image.to_vec();
    wrong.copy_within(fields[1].0..fields[1].0 + 5, fields[0].0);
    contradiction(inputs, &wrong, gc, runtime, "wrong call");
    // When GC is disabled the uncalled function also needs checking.
    if !gc {
        wrong.copy_from_slice(image);
        wrong.copy_within(fields[0].0..fields[0].0 + 5, fields[2].0);
        contradiction(inputs, &wrong, gc, runtime, "wrong call");
    }
}

fn object_controls(app: &[u8], lib: &[u8], image: &[u8], runtime: Runtime) {
    let mut end = 8;
    for payload in Parser::new(0).parse_all(app) {
        let item = payload.unwrap();
        let Some((_, range)) = item.as_section() else { continue };
        if let Payload::CustomSection(c) = item
            && c.name() == "reloc.CODE"
        {
            // The three function-index relocations have one-byte
            // offsets and symbol indices in this small fixture.
            assert!(matches!(c.data(), [_, 3, 0, _, _, 0, _, _, 0, _, _]));
            let start = c.data_offset() as usize;
            let reject = |bad: &[u8], why: &str| {
                Validator::new().validate_all(bad).unwrap();
                let result = validate(&[bad, lib], image, "entry", true, runtime);
                assert!(matches!(&result,Err(Error::Unsupported(s)) if s.contains(why)), "expected {why}: {result:?}");
            };
            let mut wrong = app.to_vec();
            wrong[start + 6] = wrong[start + 3];
            reject(&wrong, "duplicate");
            wrong.copy_from_slice(app);
            wrong[start + 4] = 127;
            reject(&wrong, "outside symbol table");
            wrong.copy_from_slice(app);
            wrong[start + 9] = 127; // Even the discarded caller must be well formed.
            reject(&wrong, "call relocation");
            wrong.drain(end..range.end as usize);
            reject(&wrong, "missing");
            return;
        }
        end = range.end as usize;
    }
    panic!("missing reloc.CODE in Clang object");
}

fn cold(runtime: Runtime) {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let app = compile(dir, "app", APP);
    let lib = compile(dir, "lib", LIB);
    let inputs = [app.as_slice(), lib.as_slice()];
    for gc in [true, false] {
        let (image, _) = link(dir, runtime, gc, 21);
        // No-GC includes a synthetic __wasm_call_ctors which must be
        // checked but is excluded from input function and byte counts.
        let expected = if gc {
            Coverage { functions: 3, fields: 2, bytes: 33, discarded: 2 }
        } else {
            Coverage { functions: 5, fields: 3, bytes: 50, discarded: 0 }
        };
        assert_eq!(validate(&inputs, &image, "entry", gc, runtime).unwrap(), expected);
        wrong_target(&inputs, &image, gc, runtime);
        let other = if runtime == Runtime::Lld { Runtime::Bald } else { Runtime::Lld };
        contradiction(&inputs, &image, gc, other, "memory");
        let mut bad = image.clone();
        let exports = Parser::new(0)
            .parse_all(&image)
            .find_map(|p| if let Payload::ExportSection(s) = p.unwrap() { Some(s.range()) } else { None })
            .unwrap();
        let bytes = &mut bad[exports.start as usize..exports.end as usize];
        let at = bytes.windows(5).position(|w| w == b"entry").unwrap();
        bytes[at..at + 5].copy_from_slice(b"other");
        contradiction(&inputs, &bad, gc, runtime, "export");
        if gc {
            object_controls(&app, &lib, &image, runtime);
        }
    }
    let old = fs::read(dir.join("out.wasm")).unwrap();
    let leaf = compile(dir, "lib", &LIB.replace("x + 3", "x + 5"));
    let (fresh, _) = link(dir, runtime, false, 23);
    let changed = [app.as_slice(), leaf.as_slice()];
    assert_eq!(validate(&changed, &fresh, "entry", false, runtime).unwrap().fields, 3);
    contradiction(&changed, &old, false, runtime, "ordinary");
}

#[test]
#[ignore = "requires clang --target=wasm32, Node and Bald"]
fn bald_direct_calls_and_collection() {
    cold(Runtime::Bald)
}

#[test]
#[ignore = "requires clang --target=wasm32, Node and wasm-ld"]
fn lld_direct_calls_and_collection() {
    cold(Runtime::Lld)
}

fn reservation_controls(inputs: &[&[u8]], image: &[u8]) {
    let reject = |wrong: &[u8], why: &str| contradiction(inputs, wrong, true, Runtime::BaldIncremental, why);
    let mut rooms = Vec::new();
    let mut bodies = Vec::new();
    let (mut code, mut data) = (0, 0);
    for payload in Parser::new(0).parse_all(image) {
        #[expect(clippy::wildcard_enum_match_arm, reason = "only collect the positions needed for these mutations")]
        match payload.unwrap() {
            Payload::CustomSection(c) if c.name() == "bald.room" => {
                let start = c.data_offset() as usize;
                rooms.push(start..start + c.data().len());
            }
            Payload::CodeSectionStart { range, .. } => code = range.start as usize,
            Payload::CodeSectionEntry(b) => bodies.push(b.range().start as usize..b.range().end as usize),
            Payload::DataSection(d) => data = d.range().start as usize,
            _ => {}
        }
    }
    assert_eq!(rooms.len(), 3);
    for room in &rooms {
        for offset in [room.start, room.end - 1] {
            let mut bad = image.to_vec();
            bad[offset] = 1;
            reject(&bad, "invalid bald.room");
        }
    }
    let mut bad = image.to_vec();
    bad[rooms[0].start - 9] = b'x';
    reject(&bad, "unexpected custom");
    // All three custom sections have six header bytes and ten name bytes.
    let first = rooms[0].start - 16..rooms[0].end;
    let mut bad = image.to_vec();
    bad.drain(first.clone());
    reject(&bad, "layout");
    let mut bad = image.to_vec();
    bad.splice(first.start..first.start, image[first].iter().copied());
    reject(&bad, "layout");
    // Empty data count encoded as a single byte instead of its reserved five.
    let mut bad = image.to_vec();
    bad[data - 5] -= 4;
    bad.drain(data..data + 4);
    reject(&bad, "empty Wasm data count");
    // A valid but live unreachable opcode in the middle of a NOP run.
    for b in &bodies {
        let mut bad = image.to_vec();
        assert_eq!(bad[b.end - 2], 1);
        bad[b.end - 2] = 0;
        reject(&bad, "padding");
    }
    // Move sixteen bytes from code-section reserve into first-body
    // padding. Total length, end of code span and every opcode stay valid.
    let mut bad = image.to_vec();
    let b = &bodies[0];
    bad[b.start - 1] += 16;
    bad[code - 5] += 16;
    bad[rooms[1].start - 15] -= 16;
    bad.drain(rooms[1].start..rooms[1].start + 16);
    bad.splice(b.end - 1..b.end - 1, [1; 16]);
    reject(&bad, "body length");
    // Change only the section span, retaining each body slot.
    let mut bad = image.to_vec();
    bad[rooms[1].start - 15] -= 16;
    bad.drain(rooms[1].start..rooms[1].start + 16);
    reject(&bad, "invalid bald.room");
}

#[test]
#[ignore = "requires clang --target=wasm32, Node and Bald"]
fn incremental_publications_and_reservations() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let runtime = Runtime::BaldIncremental;
    let app = compile(dir, "app", APP);
    let lib = compile(dir, "lib", LIB);
    let inputs = [app.as_slice(), lib.as_slice()];
    let publish = |inputs: &[&[u8]], value, mode: &str, functions| {
        let (image, log) = link(dir, runtime, true, value);
        assert!(log.contains(mode), "expected {mode} in {log}");
        let bytes = if functions == 3 { 33 } else { 26 };
        let coverage = Coverage { functions, bytes, fields: 2, discarded: 5 - functions };
        assert_eq!(validate(inputs, &image, "entry", true, runtime).unwrap(), coverage);
        image
    };
    let cold = publish(&inputs, 21, "wasm-inputs:", 3);
    wrong_target(&inputs, &cold, true, runtime);
    reservation_controls(&inputs, &cold);
    assert_eq!(publish(&inputs, 21, "null-link:", 3), cold);
    let lib = compile(dir, "lib", &LIB.replace("x + 3", "x + 5"));
    let changed = [app.as_slice(), lib.as_slice()];
    let patch = publish(&changed, 23, "patch-link:", 3);
    contradiction(&changed, &cold, true, runtime, "ordinary");
    let app = compile(dir, "app", &APP.replace("left(4)", "right(4)"));
    let changed = [app.as_slice(), lib.as_slice()];
    let full = publish(&changed, 22, "wasm-inputs:", 2);
    contradiction(&changed, &patch, true, runtime, "live function count");
    assert_eq!(publish(&changed, 22, "null-link:", 2), full);
}

#[test]
#[ignore = "requires clang --target=wasm32, Node and Bald"]
fn incremental_without_collection() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let runtime = Runtime::BaldIncremental;
    let app = compile(dir, "app", APP);
    let lib = compile(dir, "lib", LIB);
    let inputs = [app.as_slice(), lib.as_slice()];
    let (image, _) = link(dir, runtime, false, 21);
    let expected = Coverage { functions: 5, fields: 3, bytes: 50, discarded: 0 };
    assert_eq!(validate(&inputs, &image, "entry", false, runtime).unwrap(), expected);
    wrong_target(&inputs, &image, false, runtime);
    let end = Parser::new(0)
        .parse_all(&image)
        .find_map(|p| if let Payload::GlobalSection(s) = p.unwrap() { Some(s.range().end as usize) } else { None })
        .unwrap();
    let mut bad = image.clone();
    assert_eq!(&bad[end - 4..end], &[0x80, 0x80, 4, 0x0b]);
    bad[end - 4] = 0x81;
    contradiction(&inputs, &bad, false, runtime, "stack");
}
