//! Links with tens of thousands of wraps, exports, mismatched signatures,
//! bounded sections, debug sections, stub symbols and archive members. A
//! search through all symbols for each of them makes these links very slow.
use bald_wasm_binary::binary::{blob, name, section, uint};
use std::path::Path;

const MANY: usize = 60_000;

fn text(s: &str) -> Vec<u8> {
    let mut out = Vec::new();
    name(&mut out, s);
    out
}

fn counted(items: impl ExactSizeIterator<Item = Vec<u8>>) -> Vec<u8> {
    let mut out = Vec::new();
    uint(&mut out, items.len() as u32);
    items.for_each(|item| out.extend(item));
    out
}

fn numbers(values: &[u32]) -> Vec<u8> {
    let mut out = Vec::new();
    values.iter().for_each(|&value| uint(&mut out, value));
    out
}

/// A function type with `inputs` i32, for each.
fn plain(inputs: &[usize]) -> Vec<Vec<u8>> {
    inputs.iter().map(|&n| [vec![0x60], numbers(&[n as u32]), vec![0x7f; n], vec![0]].concat()).collect()
}

/// An object's undefined functions (name, type), its functions (name, type
/// and the symbols it calls), a data segment of each name, and constructors
/// (symbols). Symbols are numbered in that order.
#[derive(Default)]
struct Input {
    types: Vec<Vec<u8>>,
    undefined: Vec<(String, u32)>,
    functions: Vec<(String, u32, Vec<u32>)>,
    data: Vec<String>,
    constructors: Vec<u32>,
    /// Whether the functions are weak.
    weak: bool,
}

impl Input {
    fn bytes(&self) -> Vec<u8> {
        let mut out = b"\0asm\x01\0\0\0".to_vec();
        let mut put = |id, payload: Vec<u8>| section(&mut out, id, &payload);
        put(1, counted(self.types.iter().cloned()));
        let memory = [text("env"), text("__linear_memory"), vec![2, 0, 0]].concat();
        let functions = self.undefined.iter().map(|(n, ty)| [text("env"), text(n), vec![0], numbers(&[*ty])].concat());
        put(2, counted([memory].into_iter().chain(functions).collect::<Vec<_>>().into_iter()));
        put(3, counted(self.functions.iter().map(|(_, ty, _)| numbers(&[*ty]))));
        let mut code = numbers(&[self.functions.len() as u32]);
        let mut relocs = Vec::new();
        for (_, _, calls) in &self.functions {
            uint(&mut code, 2 + 6 * calls.len() as u32);
            code.push(0);
            for &callee in calls {
                code.push(0x10);
                relocs.push(numbers(&[0, code.len() as u32, callee]));
                code.extend([0x80, 0x80, 0x80, 0x80, 0]);
            }
            code.push(0x0b);
        }
        put(10, code);
        let segment = |_| [vec![0, 0x41, 0, 0x0b], numbers(&[4]), vec![1; 4]].concat();
        put(11, counted(self.data.iter().map(segment)));
        let undefined = (0..self.undefined.len()).map(|i| numbers(&[0, 0x10, i as u32]));
        let functions = self.functions.iter().enumerate().map(|(i, (n, _, _))| {
            [numbers(&[0, self.weak.into(), (self.undefined.len() + i) as u32]), text(n)].concat()
        });
        let data = self.data.iter().enumerate();
        let data = data.map(|(i, n)| [vec![1, 0], text(&format!("in {n}")), numbers(&[i as u32, 0, 4])].concat());
        let symbols = counted(undefined.chain(functions).chain(data).collect::<Vec<_>>().into_iter());
        let segments = counted(self.data.iter().map(|n| [text(n), vec![2, 0]].concat()));
        let constructors = counted(self.constructors.iter().map(|&symbol| numbers(&[65535, symbol])));
        let mut linking = [text("linking"), vec![2]].concat();
        for (id, table) in [(8, symbols), (5, segments), (6, constructors)] {
            linking.push(id);
            blob(&mut linking, &table);
        }
        put(0, linking);
        put(0, [text("reloc.CODE"), numbers(&[3]), counted(relocs.into_iter())].concat());
        out
    }
}

fn each(prefix: &str) -> impl Iterator<Item = String> {
    (0..MANY).map(move |i| format!("{prefix}{i}"))
}

fn calls(symbols: std::ops::Range<usize>) -> Vec<u32> {
    symbols.map(|symbol| symbol as u32).collect()
}

/// Link with `args`, then an option made of `option` and each number.
fn link(dir: &Path, args: &[&str], option: Option<&str>) -> anyhow::Result<Vec<u8>> {
    let output = dir.join("out.wasm");
    let options: Vec<String> = option.into_iter().flat_map(each).collect();
    let mut args = [args, &["--no-warnings", "-o", output.to_str().unwrap()]].concat();
    args.extend(options.iter().map(String::as_str));
    bald_test_support_par::par(|par| bald_wasm_frontend::run_impl(par, &args, false, false, None))?;
    Ok(std::fs::read(&output)?)
}

/// Names after which a function import's or export's type or index follows.
fn has(module: &[u8], name: &str) -> bool {
    memchr::memmem::find(module, &text(name)).is_some()
}

fn save(dir: &Path, name: &str, bytes: impl AsRef<[u8]>) -> String {
    let path = dir.join(name);
    std::fs::write(&path, bytes).unwrap();
    path.to_str().unwrap().to_owned()
}

/// `_start` calling each of `MANY` undefined functions.
fn caller(prefix: &str) -> Input {
    Input {
        types: plain(&[0]),
        undefined: each(prefix).map(|n| (n, 0)).collect(),
        functions: vec![("_start".into(), 0, calls(0..MANY))],
        ..Input::default()
    }
}

#[test]
fn wraps_of_undefined_functions() {
    let dir = tempfile::tempdir().unwrap();
    let a = save(dir.path(), "a.o", caller("f").bytes());
    // Half of the wrappers exist.
    let functions = each("__wrap_f").step_by(2).map(|n| (n, 0, vec![])).collect();
    let b = save(dir.path(), "b.o", Input { types: plain(&[0]), functions, ..Input::default() }.bytes());
    let module = link(dir.path(), &[&a, &b, "--allow-undefined", "--strip-all"], Some("--wrap=f")).unwrap();
    assert!(!has(&module, "f0") && !has(&module, "f1") && !has(&module, "__wrap_f0"));
    assert!(has(&module, "__wrap_f1") && has(&module, &format!("__wrap_f{}", MANY - 1)));
}

#[test]
fn missing_wrappers_of_functions_with_many_types() {
    let dir = tempfile::tempdir().unwrap();
    // Types of up to 16 parameters, each i32 or i64.
    let types = (0..MANY).map(|i| {
        let parameters = (0..16).map(|bit| 0x7f - (i >> bit & 1) as u8);
        [vec![0x60, 16], parameters.collect(), vec![0]].concat()
    });
    let mut functions: Vec<_> = each("f").enumerate().map(|(i, n)| (n, i as u32, vec![])).collect();
    functions.push(("_start".into(), MANY as u32, vec![]));
    let types = types.chain(plain(&[0])).collect();
    let a = save(dir.path(), "a.o", Input { types, functions, ..Input::default() }.bytes());
    link(dir.path(), &[&a, "--allow-undefined", "--export-all"], Some("--wrap=f")).unwrap();
}

#[test]
fn exports_of_a_command_with_a_constructor() {
    let dir = tempfile::tempdir().unwrap();
    let mut functions: Vec<_> = each("f").map(|n| (n, 0, vec![])).collect();
    functions.push(("_start".into(), 0, vec![]));
    let input = Input { types: plain(&[0]), functions, constructors: vec![0], ..Input::default() };
    let a = save(dir.path(), "a.o", input.bytes());
    let module = link(dir.path(), &[&a, "--export-dynamic"], None).unwrap();
    assert!(has(&module, &format!("f{}", MANY - 1)));
}

#[test]
fn exports_that_no_input_defines() {
    let dir = tempfile::tempdir().unwrap();
    let functions = each("f").map(|n| (n, 0, vec![])).chain([("_start".into(), 0, vec![])]).collect();
    let a = save(dir.path(), "a.o", Input { types: plain(&[0]), functions, ..Input::default() }.bytes());
    let module = link(dir.path(), &[&a, "--unresolved-symbols=ignore-all"], Some("--export=missing")).unwrap();
    assert!(has(&module, "_start") && !has(&module, "missing0"));
}

#[test]
fn calls_of_another_type() {
    let dir = tempfile::tempdir().unwrap();
    let a = save(dir.path(), "a.o", caller("f").bytes());
    let functions = each("f").map(|n| (n, 0, vec![])).collect();
    let b = save(dir.path(), "b.o", Input { types: plain(&[1]), functions, ..Input::default() }.bytes());
    let module = link(dir.path(), &[&a, &b], None).unwrap();
    assert!(has(&module, "signature_mismatch:f0"));
    assert!(has(&module, &format!("signature_mismatch:f{}", MANY - 1)));
}

#[test]
fn bounds_of_every_section() {
    let dir = tempfile::tempdir().unwrap();
    let functions = vec![("_start".into(), 0, vec![])];
    let input = Input { types: plain(&[0]), functions, data: each("sec").collect(), ..Input::default() };
    let a = save(dir.path(), "a.o", input.bytes());
    let module = link(dir.path(), &[&a, "--export-all", "--no-gc-sections"], None).unwrap();
    assert!(has(&module, "__start_sec0") && has(&module, &format!("__stop_sec{}", MANY - 1)));
}

#[test]
fn stub_symbols_that_depend_on_each_other() {
    let dir = tempfile::tempdir().unwrap();
    let input = Input {
        types: plain(&[0]),
        undefined: vec![("s0".into(), 0)],
        functions: vec![("_start".into(), 0, vec![0]), ("last".into(), 0, vec![])],
        ..Input::default()
    };
    let a = save(dir.path(), "a.o", input.bytes());
    let mut stubs = String::from("#STUB\n");
    for i in 0..MANY {
        let next = if i + 1 < MANY { format!("s{}", i + 1) } else { "last".into() };
        stubs += &format!("s{i}: {next}\n");
    }
    let stubs = save(dir.path(), "stubs.so", stubs);
    // The dependencies nothing defines are stub symbols themselves.
    let error = link(dir.path(), &[&a, &stubs], None).unwrap_err().to_string();
    let first = format!("{}: undefined symbol: s1. Required by s0\n", stubs);
    assert!(error.starts_with(&first), "{error}");
    assert!(error.ends_with(&format!("to see all {} more)", MANY - 1 - 20)), "{error}");
}

#[test]
fn one_missing_dependency_of_many_stub_symbols() {
    let dir = tempfile::tempdir().unwrap();
    let a = save(dir.path(), "a.o", caller("s").bytes());
    // The stub symbols are used in the reverse of the library's order.
    let functions = each("n").filter(|n| !["n7", "n9"].contains(&n.as_str())).map(|n| (n, 0, vec![])).collect();
    let b = save(dir.path(), "b.o", Input { types: plain(&[0]), functions, ..Input::default() }.bytes());
    let mut lines: Vec<String> = (0..MANY).rev().map(|i| format!("s{i}: n{i}")).collect();
    lines.extend(["unused: n7".into(), "s1: n7, n9, n7".into(), "s1: n9".into()]);
    let stubs = save(dir.path(), "stubs.so", format!("#STUB\n{}\n", lines.join("\n")));
    let error = link(dir.path(), &[&a, &b, &stubs], None).unwrap_err().to_string();
    let required = [("n9", "s9"), ("n7", "s7"), ("n7", "s1"), ("n9", "s1"), ("n7", "s1"), ("n9", "s1")];
    let errors = required.map(|(name, by)| format!("{stubs}: undefined symbol: {name}. Required by {by}"));
    assert_eq!(error, errors.join("\n\n"));
}

/// Each member's constructor calls into the next member, so each is live only
/// after the walk has followed the one before it.
#[test]
fn members_whose_constructors_reach_the_next() {
    let dir = tempfile::tempdir().unwrap();
    let last = MANY / 2;
    let mut archive = b"!<arch>\n".to_vec();
    for i in 0..=last {
        let member = Input {
            types: plain(&[0]),
            undefined: vec![(format!("m{}", (i + 1).min(last - 1)), 0)],
            functions: vec![(format!("m{i}"), 0, vec![]), (format!("c{i}"), 0, vec![0])],
            constructors: vec![2],
            ..Input::default()
        };
        let mut bytes = member.bytes();
        archive.extend(format!("{:<16}{:<24}{:<8}{:<10}`\n", format!("{i}.o/"), "0", "644", bytes.len()).bytes());
        if bytes.len() % 2 == 1 {
            bytes.push(b'\n');
        }
        archive.extend(bytes);
    }
    let archive = save(dir.path(), "l.a", archive);
    let start = Input {
        types: plain(&[0]),
        undefined: vec![("m0".into(), 0)],
        functions: vec![("_start".into(), 0, vec![0])],
        ..Input::default()
    };
    let a = save(dir.path(), "a.o", start.bytes());
    let module = link(dir.path(), &[&a, &archive], None).unwrap();
    assert!(has(&module, "c0") && has(&module, &format!("c{}", last - 1)));
    assert!(!has(&module, &format!("c{last}")));
}

#[test]
fn functions_defined_with_two_types() {
    let dir = tempfile::tempdir().unwrap();
    let object = |file: &str, inputs, start: Option<&str>| {
        let functions = each("f").chain(start.map(str::to_owned)).map(|n| (n, 0, vec![])).collect();
        save(dir.path(), file, Input { types: plain(&[inputs]), functions, weak: true, ..Input::default() }.bytes())
    };
    let (a, b) = (object("a.o", 0, Some("_start")), object("b.o", 1, None));
    let module = link(dir.path(), &[&a, &b, "--export-all"], None).unwrap();
    // As in wasm-ld, a definition that loses its name is not exported.
    assert!(has(&module, "_start") && !has(&module, "f0"));
    let module = link(dir.path(), &[&a, &b, "-r"], None).unwrap();
    assert!(has(&module, &format!("signature_mismatch:f{}", MANY - 1)));
}

#[test]
fn exports_of_reserved_names_with_relocations() {
    let dir = tempfile::tempdir().unwrap();
    let functions = each("__f").map(|n| (n, 0, vec![])).collect();
    let a = save(dir.path(), "a.o", Input { types: plain(&[0]), functions, ..Input::default() }.bytes());
    let args = [&a, "--no-entry", "--emit-relocs", "--export=__wasm_call_ctors"];
    let module = link(dir.path(), &args, Some("--export=__f")).unwrap();
    assert!(has(&module, "__f0") && has(&module, &format!("__f{}", MANY - 1)));
}

/// Debug sections in COMDAT groups of their own, as DWARF type units are,
/// and a section with the offset of each.
#[test]
fn debug_sections_in_groups() {
    let dir = tempfile::tempdir().unwrap();
    let mut object = b"\0asm\x01\0\0\0".to_vec();
    let mut put = |payload: &[Vec<u8>]| section(&mut object, 0, &payload.concat());
    (0..MANY).for_each(|i| put(&[text(".debug_info"), (i as u32).to_le_bytes().to_vec()]));
    put(&[text(".debug_units"), vec![0; 4 * MANY]]);
    let symbols = counted((0..MANY as u32).map(|i| numbers(&[3, 2, i])));
    let groups = counted((0..MANY as u32).map(|i| [text(&format!("group{i}")), numbers(&[0, 1, 5, i])].concat()));
    let mut linking = [text("linking"), vec![2]].concat();
    for (id, table) in [(8, symbols), (7, groups)] {
        linking.push(id);
        blob(&mut linking, &table);
    }
    put(&[linking]);
    let relocs = counted((0..MANY as u32).map(|i| numbers(&[9, 4 * i, i, 0])));
    put(&[text("reloc..debug_units"), numbers(&[MANY as u32]), relocs]);
    let (a, b) = (save(dir.path(), "a.o", &object), save(dir.path(), "b.o", &object));
    let last = [(MANY as u32 - 2).to_le_bytes(), (MANY as u32 - 1).to_le_bytes()].concat();
    // -r keeps each group's section apart.
    for (args, joined) in [(&["--no-entry"][..], true), (&["--no-entry", "--emit-relocs"], true), (&["-r"], false)] {
        let module = link(dir.path(), &[&[a.as_str(), &b], args].concat(), None).unwrap();
        assert_eq!(memchr::memmem::find_iter(&module, &last).count(), usize::from(joined), "{args:?}");
        assert!(has(&module, ".debug_units"));
    }
}
