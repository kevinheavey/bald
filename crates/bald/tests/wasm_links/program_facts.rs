//! Random programs that state facts about themselves: where each datum must
//! be found, what it holds, how it is aligned, which data is retained though
//! nothing refers to it, what bounds a section, and in which order the
//! constructors run. Each program is linked in several ways, by bald and by
//! the reference wasm-ld, and Node checks every fact on both modules.
//!
//! `BALD_WASM_FACT_SEEDS` (default 36) and `BALD_WASM_FACT_FIRST_SEED`
//! (default 0) select the programs; a failure names its seed and link.

use crate::support::{archive, compile, setup_with};
use bald_test_support_drivers::{CheckedCommand, write_fixture};
use bald_test_support_relink_rng::Rng;
use bald_test_support_wasm_objects::wasm_linker;
use serde_json::{Map, Value, json};
use std::fmt::Write;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Loads each `[module, facts]` pair of the manifest named by its argument, runs
/// it, and prints one JSON line per module: the constructors that ran, and every
/// stated fact that does not hold.
const RUNNER: &str = r#"
const fs = require('fs');

/** The memory and table needs in a `dylink.0` section, or null without one. */
function dylink(module) {
  const [section] = WebAssembly.Module.customSections(module, 'dylink.0');
  if (!section) return null;
  const bytes = new Uint8Array(section);
  let at = 0;
  const leb = () => {
    let value = 0;
    for (let shift = 0; ; shift += 7) {
      const byte = bytes[at++];
      value |= (byte & 127) << shift;
      if (byte < 128) return value >>> 0;
    }
  };
  while (at < bytes.length) {
    const kind = bytes[at++];
    const end = leb() + at;
    if (kind === 1) return {size: leb(), align: leb(), tableSize: leb(), tableAlign: leb()};
    at = end;
  }
  return {size: 0, align: 0, tableSize: 0, tableAlign: 0};
}

function run(path, facts) {
  const module = new WebAssembly.Module(fs.readFileSync(path));
  const problems = [];
  const seen = new Map();
  const ranges = [];
  const constructors = [];
  let memory;
  const env = {
    at: (id, address) => {
      if (seen.has(id)) problems.push(`fact ${id} is stated twice`);
      seen.set(id, address >>> 0);
    },
    range: (section, start, end) => ranges.push([facts.sections[section], start >>> 0, end >>> 0]),
    ctor: id => constructors.push(id),
  };
  const got = [];
  const imports = {env, 'GOT.mem': {}, 'GOT.func': {}};
  const needs = dylink(module);
  let base = 0;
  let from = 0;
  let to;
  if (needs) {
    // The weakest place the module accepts: no more aligned than it asks for.
    const align = 2 ** needs.align;
    base = align * (2 * Math.ceil(4096 / align) + 1);
    const tableAlign = 2 ** needs.tableAlign;
    const stack = base + needs.size + 65536;
    [from, to] = [base, base + needs.size];
    memory = new WebAssembly.Memory({initial: Math.ceil(stack / 65536) + 1});
    env.memory = memory;
    env.__memory_base = new WebAssembly.Global({value: 'i32'}, base);
    env.__table_base = new WebAssembly.Global({value: 'i32'}, tableAlign * 3);
    env.__stack_pointer = new WebAssembly.Global({value: 'i32', mutable: true}, stack & ~15);
    env.__indirect_function_table =
      new WebAssembly.Table({initial: tableAlign * 3 + needs.tableSize, element: 'anyfunc'});
    for (const {module: from, name} of WebAssembly.Module.imports(module)) {
      if (from !== 'GOT.mem' && from !== 'GOT.func') continue;
      const global = new WebAssembly.Global({value: 'i32', mutable: true}, 0);
      imports[from][name] = global;
      got.push([from, name, global]);
    }
  }
  const {exports} = new WebAssembly.Instance(module, imports);
  memory ??= exports.memory;
  for (const [from, name, global] of got) {
    if (name.startsWith('hidden_')) problems.push(`asks the loader for ${name}`);
    if (from === 'GOT.mem' && exports[name]) global.value = exports[name].value + base;
  }
  exports.__wasm_apply_data_relocs?.();
  exports.__wasm_call_ctors?.();
  exports.run();

  const bytes = Buffer.from(memory.buffer);
  const placed = [];
  for (const [id, fact] of Object.entries(facts.data)) {
    const address = seen.get(Number(id));
    if (address === undefined) {
      problems.push(`fact ${id} is missing`);
    } else if (fact.absent) {
      if (address !== 0) problems.push(`${fact.name} is at ${address}, not absent`);
    } else {
      const expected = Buffer.from(fact.bytes, 'hex');
      if (address < Math.max(from, 1) || address + expected.length > (to ?? bytes.length)) {
        problems.push(`${fact.name} is outside the module's memory`);
      }
      const found = bytes.subarray(address, address + expected.length);
      if (!found.equals(expected)) problems.push(`${fact.name} holds ${found.toString('hex')}, not ${fact.bytes}`);
      if (address % fact.align) problems.push(`${fact.name} is at ${address}, not ${fact.align}-aligned`);
      placed.push([fact.name, fact.section, address, address + expected.length]);
    }
  }
  for (const {name, section, bytes: content} of facts.retained) {
    const at = bytes.indexOf(Buffer.from(content, 'hex'));
    if (at >= 0) placed.push([name, section, at, at + content.length / 2]);
    else problems.push(`${name} is retained but not in memory`);
  }
  for (const [section, start, end] of ranges) {
    const members = placed.filter(([, home]) => home === section);
    if (start !== Math.min(...members.map(([, , low]) => low)) || end !== Math.max(...members.map(([, , , high]) => high))) {
      problems.push(`${section} is bounded by ${start}..${end}, not its contents ${JSON.stringify(members)}`);
    }
    for (const [name, home, low, high] of placed) {
      if (home !== section && low < end && high > start) problems.push(`${name} is inside the bounds of ${section}`);
    }
  }
  return {constructors, problems};
}

for (const [path, facts] of JSON.parse(fs.readFileSync(process.argv[2]))) {
  let result;
  try {
    result = run(path, facts);
  } catch (error) {
    result = {constructors: [], problems: [String(error)]};
  }
  console.log(JSON.stringify(result));
}
"#;

const PRELUDE: &str = r#"
#define IMPORT(name) __attribute__((import_module("env"), import_name(name)))
#define ALIGNED(n) __attribute__((aligned(n)))
#define HIDDEN_WEAK __attribute__((weak, visibility("hidden")))
IMPORT("at") void at(int, const void *);
IMPORT("range") void range(int, const void *, const void *);
IMPORT("ctor") void ctor(int);
"#;

/// Sections whose bounds the programs may ask for.
const SECTIONS: [&str; 5] = ["meta", "table", "notes", "more", "rodata"];

/// What a program is compiled for.
#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Plain,
    /// Position-independent code, in output that is so or not.
    Pic,
    /// A shared memory, and data of each thread.
    Threads,
}

/// A program's C sources and what it states.
struct Program {
    sources: Vec<String>,
    data: Map<String, Value>,
    retained: Vec<Value>,
    /// (priority, object, id) of each constructor.
    constructors: Vec<(u32, usize, usize)>,
    /// The objects and sections whose segments are to be retained.
    segments: Vec<(usize, &'static str)>,
}

impl Program {
    /// States that fact `id` finds `bytes` at a multiple of `align`.
    fn state(&mut self, id: usize, name: &str, section: &str, bytes: &[u8], align: usize) {
        let fact = json!({"name": name, "section": section, "bytes": hex(bytes), "align": align});
        self.data.insert(id.to_string(), fact);
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

fn c_bytes(bytes: &[u8]) -> String {
    let list: Vec<String> = bytes.iter().map(u8::to_string).collect();
    format!("{{{}}}", list.join(","))
}

/// Words that repeat between objects and end in one another.
fn word(rng: &mut Rng) -> String {
    let text = ["", "x", "tail", "long tail", "overlong tail", "no relation", "a nul\0tail"];
    let base = *rng.pick(&text);
    if rng.chance(30) { format!("{} {base}", rng.below(4)) } else { base.to_owned() }
}

fn program(rng: &mut Rng, mode: Mode) -> Program {
    let objects = 2 + rng.below(4);
    let mut out = Program {
        sources: Vec::new(),
        data: Map::new(),
        retained: Vec::new(),
        constructors: Vec::new(),
        segments: Vec::new(),
    };
    let mut id = 0;
    // Few constructors usually; sometimes enough for a sort to leave its
    // small-input path.
    let many = rng.chance(40);
    // Whether the program asks for the bounds of its sections.
    let bounds = rng.chance(50);
    let mut stated = [false; SECTIONS.len() - 1];
    // Whether all read-only data is strings of bytes, which are pooled.
    let only_strings = rng.chance(30);
    // Zero-filled and other data may each be the more aligned.
    let (data_align, zero_align) = (1 + rng.below(8), 1 + rng.below(8));
    for object in 0..objects {
        let mut decls = String::from(PRELUDE);
        let mut body = String::new();
        let flagged: Vec<&str> = SECTIONS[..stated.len()].iter().filter(|_| rng.chance(40)).copied().collect();
        for item in 0..4 + rng.below(12) {
            id += 1;
            let align = 1usize << rng.below(data_align);
            let content: Vec<u8> = (0..16).map(|_| rng.next_u64() as u8).collect();
            let init = c_bytes(&content);
            let kind = if item == 0 && !bounds { 8 } else { rng.below(18) };
            match kind {
                _ if (12..15).contains(&kind) || kind < 3 || only_strings && kind < 5 => {
                    let text = word(rng);
                    let (prefix, width) =
                        *rng.pick(&[("", 1), ("", 1), ("u", 2), ("U", 4)][..if only_strings { 2 } else { 4 }]);
                    let literal = text.replace('\0', "\\0");
                    let units = text.bytes().chain([0]);
                    let bytes: Vec<u8> =
                        units.flat_map(|unit| (0..width).map(move |i| if i == 0 { unit } else { 0 })).collect();
                    writeln!(body, "at({id}, {prefix}\"{literal}\");").unwrap();
                    out.state(id, &format!("literal {id}"), "rodata", &bytes, width);
                }
                3 => {
                    let text = word(rng).replace('\0', "");
                    writeln!(decls, "static const ALIGNED({align}) char d{id}[] = \"{text}\";").unwrap();
                    writeln!(body, "at({id}, d{id});").unwrap();
                    let bytes: Vec<u8> = text.bytes().chain([0]).collect();
                    out.state(id, &format!("d{id}"), "rodata", &bytes, align);
                }
                4 => {
                    writeln!(decls, "extern const char d{id}[];\nconst ALIGNED({align}) char d{id}[] = {init};")
                        .unwrap();
                    writeln!(body, "at({id}, d{id});").unwrap();
                    out.state(id, &format!("d{id}"), "rodata", &content, align);
                }
                5 => {
                    let storage = if mode == Mode::Threads { "static _Thread_local " } else { "" };
                    writeln!(decls, "{storage}ALIGNED({align}) char d{id}[16] = {init};").unwrap();
                    writeln!(body, "at({id}, d{id});").unwrap();
                    out.state(id, &format!("d{id}"), "data", &content, align);
                }
                6 => {
                    let (size, align) = (1 + rng.below(200), 1usize << rng.below(zero_align));
                    let thread = mode == Mode::Threads && rng.chance(50);
                    let storage = if thread { "static _Thread_local " } else { "" };
                    writeln!(decls, "{storage}ALIGNED({align}) char d{id}[{size}];").unwrap();
                    writeln!(body, "at({id}, d{id});").unwrap();
                    out.state(id, &format!("d{id}"), "bss", &vec![0; size], align);
                }
                7 => {
                    // A pointer into data, stored in data: a data relocation.
                    let offset = rng.below(16);
                    writeln!(decls, "static ALIGNED({align}) char d{id}[16] = {init};").unwrap();
                    writeln!(decls, "char *volatile p{id}[2] = {{0, &d{id}[{offset}]}};").unwrap();
                    writeln!(body, "at({id}, p{id}[1]);").unwrap();
                    out.state(id, &format!("p{id}[1]"), "data", &content[offset..], 1);
                }
                8 | 9 | 15.. => {
                    // Its symbol is retained, or code refers to it, or else it
                    // may go, and the bounds of its section are not known.
                    let section = if item == 0 { stated.len() - 1 } else { rng.below(stated.len()) };
                    let name = SECTIONS[section];
                    let whole = flagged.contains(&name);
                    let purpose = match name {
                        // Without bounds, nothing refers to this section.
                        "more" if !bounds => 2,
                        _ => rng.below(if bounds && !whole { 2 } else { 3 }),
                    };
                    let retain = if purpose == 0 { "retain, " } else { "" };
                    writeln!(
                        decls,
                        "__attribute__(({retain}section(\"{name}\"))) ALIGNED({align}) char d{id}[16] = {init};"
                    )
                    .unwrap();
                    if purpose == 0 || purpose == 2 && whole {
                        out.retained.push(json!({"name": format!("d{id}"), "section": name, "bytes": hex(&content)}));
                    } else if purpose == 1 {
                        writeln!(body, "at({id}, d{id});").unwrap();
                        out.state(id, &format!("d{id}"), name, &content, align);
                    }
                    stated[section] = true;
                    if whole && !out.segments.contains(&(object, name)) {
                        out.segments.push((object, name));
                    }
                }
                _ => {
                    let name = format!("hidden_{id}");
                    if kind == 10 {
                        writeln!(decls, "extern int {name} HIDDEN_WEAK;\n").unwrap();
                        writeln!(body, "at({id}, &{name});").unwrap();
                    } else {
                        writeln!(decls, "HIDDEN_WEAK int {name}(void);\n").unwrap();
                        writeln!(body, "at({id}, (const void *){name});").unwrap();
                    }
                    out.data.insert(id.to_string(), json!({"name": name, "absent": true}));
                }
            }
        }
        for _ in 0..if many { rng.below(40) } else { rng.below(4).saturating_sub(2) } {
            id += 1;
            let priority = if rng.chance(85) { 65535 } else { 101 + rng.range(0, 3) };
            let place = if priority == 65535 { String::new() } else { format!("({priority})") };
            writeln!(decls, "__attribute__((constructor{place})) static void c{id}(void) {{ ctor({id}); }}").unwrap();
            out.constructors.push((priority, object, id));
        }
        out.sources.push(format!("{decls}void check_{object}(void) {{\n{body}}}\n"));
    }
    let mut main = String::new();
    let mut calls = String::new();
    for object in 0..objects {
        writeln!(main, "void check_{object}(void);").unwrap();
        writeln!(calls, "check_{object}();").unwrap();
    }
    // A shared library has no such bounds of its own.
    if mode != Mode::Pic {
        for (index, section) in SECTIONS.iter().enumerate() {
            let (start, end) = match stated.get(index) {
                Some(true) if bounds => (format!("__start_{section}"), format!("__stop_{section}")),
                Some(_) => continue,
                None if out.data.values().any(|fact| fact["section"] == "rodata") => {
                    ("__rodata_start".to_owned(), "__rodata_end".to_owned())
                }
                None => continue,
            };
            writeln!(main, "extern const char {start}[], {end}[];").unwrap();
            writeln!(calls, "range({index}, {start}, {end});").unwrap();
        }
    }
    write!(out.sources[0], "{main}__attribute__((export_name(\"run\"))) void run(void) {{\n{calls}}}\n").unwrap();
    out
}

/// Sets the retain flag, which only newer compilers do, on `object`'s
/// segments `name`: their names, alignments and flags are in its `linking`
/// section.
fn retain_segment(object: &Path, name: &str) {
    let mut bytes = std::fs::read(object).unwrap();
    let key = [&[name.len() as u8], name.as_bytes()].concat();
    let mut found = false;
    for at in 0..bytes.len() - key.len() - 1 {
        let (align, flags) = (at + key.len(), at + key.len() + 1);
        if bytes[at..].starts_with(&key) && bytes[align] < 8 && matches!(bytes[flags], 0 | 4) {
            bytes[flags] = 4;
            found = true;
        }
    }
    assert!(found, "{} has no segment {name}", object.display());
    std::fs::write(object, bytes).unwrap();
}

/// One way to link a program's objects.
#[derive(Debug)]
struct Plan {
    /// How the objects reach the final link.
    inputs: &'static str,
    kind: &'static [&'static str],
    /// Whether the output is a shared library or position-independent.
    dynamic: bool,
    flags: Vec<&'static str>,
}

fn plan(rng: &mut Rng, mode: Mode, inputs: &'static str) -> Plan {
    let kind = match mode {
        Mode::Plain => &[],
        Mode::Pic => *rng.pick(&[&["--shared"][..], &["--pie"], &[]]),
        Mode::Threads => &["--shared-memory", "--max-memory=1048576"],
    };
    let dynamic = mode == Mode::Pic && !kind.is_empty();
    let options = [
        &["-O0"][..],
        &["-O2"],
        &["--no-gc-sections"],
        &["--no-merge-data-segments"],
        &["--compress-relocations", "--strip-debug"],
        &["--emit-relocs"],
        &["--global-base=70000"],
        &["--threads=1"],
    ];
    let mut flags = Vec::new();
    for option in options {
        if rng.chance(20) && !(option[0].starts_with("--global-base") && dynamic) {
            flags.extend(option);
        }
    }
    Plan { inputs, kind, dynamic, flags }
}

/// Runs the plan with one linker and gives the module, or what the linker said.
fn link(dir: &Path, reference: bool, objects: &[PathBuf], plan: &Plan, stem: &str) -> Result<PathBuf, String> {
    let run = |args: &[&str], inputs: &[PathBuf], out: &Path| {
        let output = wasm_linker(reference).args(args).args(inputs).arg("-o").arg(out).output().unwrap();
        if output.status.success() { Ok(()) } else { Err(String::from_utf8_lossy(&output.stderr).into_owned()) }
    };
    let partial = |name: &str, inputs: &[PathBuf]| {
        let out = dir.join(format!("{stem}.{name}.o"));
        run(&["-r"], inputs, &out).map(|()| out)
    };
    let inputs = match plan.inputs {
        "objects" => objects.to_vec(),
        "archive" => {
            let library = format!("{stem}.a");
            vec![objects[0].clone(), archive(dir, &library, &objects[1..])]
        }
        "partial" => vec![partial("all", objects)?],
        _ => {
            let (left, right) = objects.split_at(objects.len() / 2);
            vec![partial("left", left)?, partial("right", right)?]
        }
    };
    let out = dir.join(format!("{stem}.wasm"));
    let mut args = vec!["--no-entry", "--export=__wasm_call_ctors"];
    if plan.dynamic {
        args.extend(["--experimental-pic", "--import-memory", "--unresolved-symbols=import-dynamic"]);
    }
    args.extend(plan.kind);
    args.extend(&plan.flags);
    run(&args, &inputs, &out).map(|()| out)
}

fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).map_or(default, |value| value.parse().unwrap())
}

#[test]
fn linked_programs_keep_their_stated_facts() {
    let Some(temp) = setup_with(&["clang", "llvm-ar", "node"]) else { return };
    let first = setting("BALD_WASM_FACT_FIRST_SEED", 0);
    let mut manifest = Vec::new();
    let mut cases = Vec::new();
    let mut failures = Vec::new();
    for seed in first..first + setting("BALD_WASM_FACT_SEEDS", 36) {
        let dir = temp.path().join(seed.to_string());
        std::fs::create_dir(&dir).unwrap();
        let mut rng = Rng::new(seed);
        let mode = [Mode::Plain, Mode::Pic, Mode::Threads][(seed % 3) as usize];
        let mut program = program(&mut rng, mode);
        program.constructors.sort();
        let order: Vec<usize> = program.constructors.iter().map(|&(_, _, id)| id).collect();
        let facts = json!({"data": program.data, "retained": program.retained, "sections": SECTIONS});
        let flags = match mode {
            Mode::Plain => &["-O1", "-Wno-everything"][..],
            Mode::Pic => &["-O1", "-Wno-everything", "-fPIC"],
            Mode::Threads => &["-O1", "-Wno-everything", "-matomics", "-mbulk-memory"],
        };
        let objects: Vec<PathBuf> =
            program.sources.iter().enumerate().map(|(i, c)| compile(&dir, &format!("o{i}"), c, flags)).collect();
        for &(object, name) in &program.segments {
            retain_segment(&objects[object], name);
        }
        for (number, inputs) in ["objects", "archive", "partial", "partials"].into_iter().enumerate() {
            let plan = plan(&mut rng, mode, inputs);
            for (reference, linker) in [(true, "wasm-ld"), (false, "bald")] {
                // wasm-ld 23 -r gives a segment the flags of its first part
                // only. In position-independent output it crashes on the
                // address of an undefined hidden weak function, and with
                // --no-merge-data-segments misplaces strings.
                let partial = plan.inputs.starts_with("partial") && !program.segments.is_empty();
                if reference && (partial || plan.dynamic) {
                    continue;
                }
                let label = format!("seed {seed}, link {number} by {linker}, {plan:?}");
                match link(&dir, reference, &objects, &plan, &format!("{number}-{linker}")) {
                    Ok(module) => {
                        manifest.push(json!([module, facts]));
                        cases.push((label, order.clone()));
                    }
                    Err(message) => failures.push(format!("{label}: {message}")),
                }
            }
        }
    }
    let runner = write_fixture(temp.path().join("facts.js"), RUNNER);
    let list = write_fixture(temp.path().join("manifest.json"), Value::from(manifest).to_string());
    let output = Command::new("node").arg(runner).arg(list).checked_output();
    let output = String::from_utf8(output.stdout).unwrap();
    assert_eq!(output.lines().count(), cases.len());
    for (line, (label, order)) in output.lines().zip(cases) {
        let result: Value = serde_json::from_str(line).unwrap();
        for problem in result["problems"].as_array().unwrap() {
            failures.push(format!("{label}: {}", problem.as_str().unwrap()));
        }
        if result["constructors"] != json!(order) {
            failures.push(format!("{label}: constructors run as {}, not {order:?}", result["constructors"]));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
