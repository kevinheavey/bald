//! Compare WebAssembly symbol resolution with wasm-ld at run time. Each
//! case links 2–5 C++ units placed as objects, archive members (some under
//! `--whole-archive`) or `--start-lib` groups. Their strong, weak and weak
//! undefined functions and data, inline functions (COMDATs) and functions
//! declared with another signature (signature variants) decide what each
//! unit's exported `t<unit>` returns, so a different choice of definition,
//! COMDAT copy, variant or archive member shows up as a different value.
use anyhow::{Context, Result, ensure};
use bald_test_support_fuzz::{Case, Rng, checked, ensure_candidate, run, semantic_wasm};
use bald_test_support_lld::{Flavor, reference_lld_path};
use serde_json::json;
use std::process::Output;

const SYMBOLS: [&str; 5] = ["s0", "s1", "s2", "s3", "s4"];
const INLINES: [&str; 2] = ["i0", "i1"];

/// Runs each module given after the script and prints, per module, the
/// result of every `t<unit>` (a value or `trap`), or `invalid` for a module
/// that does not validate. Imported functions return 7.
const RUNNER: &str = r#"
const fs = require('fs');
const units = Number(process.argv[2]);
for (const path of process.argv.slice(3)) {
  const bytes = fs.readFileSync(path);
  if (!WebAssembly.validate(bytes)) { console.log('invalid'); continue; }
  const module = new WebAssembly.Module(bytes);
  const imports = {};
  for (const i of WebAssembly.Module.imports(module)) {
    imports[i.module] = imports[i.module] || {};
    if (i.kind === 'function') imports[i.module][i.name] = () => 7;
    else if (i.kind === 'memory') imports[i.module][i.name] = new WebAssembly.Memory({ initial: 2 });
  }
  const e = new WebAssembly.Instance(module, imports).exports;
  const results = [];
  for (let u = 0; u < units; u++) {
    try { results.push(e['t' + u]()); } catch (x) { results.push('trap'); }
  }
  console.log(JSON.stringify(results));
}
"#;

/// How a unit uses a name in its `t<unit>` expression.
enum Use {
    Call,
    WeakCall,
    Address,
    Data,
    Inline,
}

struct Plan {
    units: usize,
    /// Link arguments before `-o`, relative to the case directory.
    arguments: Vec<String>,
    variants: bool,
    comdats: usize,
}

/// Write and compile the units, archive them, and choose the link line.
/// Every choice is drawn from `rng`, so a seed always regenerates its case.
fn generate(c: &Case, rng: &mut Rng) -> Result<Plan> {
    let units = rng.int(2, 5);
    let (mut variants, mut comdats) = (false, 0);
    // One strong definition per function name: a second would only make
    // both linkers report a duplicate, which duplicate data still covers.
    let mut strong = std::collections::BTreeSet::new();
    for unit in 0..units {
        let value = unit + 1;
        let mut source = vec!["extern \"C\" {".to_owned()];
        let mut uses = Vec::new();
        for name in SYMBOLS {
            let alternate = rng.chance(0.15);
            variants |= alternate;
            let (parameter, argument) = if alternate { ("int", "3") } else { ("void", "") };
            let roll = rng.random();
            let declared = if roll < 0.25 && strong.insert(name) {
                Some((format!("__attribute__((noinline)) int {name}({parameter}){{ return {value}; }}"), Use::Call))
            } else if roll < 0.45 {
                Some((
                    format!("__attribute__((weak,noinline)) int {name}({parameter}){{ return {value}; }}"),
                    Use::Call,
                ))
            } else if roll < 0.55 {
                Some((format!("int {name}({parameter}) __attribute__((weak));"), Use::WeakCall))
            } else if roll < 0.75 {
                Some((format!("int {name}({parameter});"), Use::Call))
            } else if roll < 0.80 {
                Some((format!("int {name}({parameter});"), Use::Address))
            } else {
                None
            };
            if let Some((line, kind)) = declared {
                source.push(line);
                uses.push((name.to_owned(), kind, argument));
            }
            if rng.chance(0.15) {
                let weak = if rng.chance(0.5) { "__attribute__((weak)) " } else { "" };
                source.push(format!("{weak}int d_{name} = {value};"));
            } else if rng.chance(0.15) {
                source.push(format!("extern int d_{name};"));
                uses.push((format!("d_{name}"), Use::Data, ""));
            }
        }
        source.push("}".to_owned());
        for name in INLINES {
            if rng.chance(0.4) {
                comdats += 1;
                source.push(format!("inline __attribute__((noinline)) int {name}(){{ return {}; }}", value * 10));
                uses.push((name.to_owned(), Use::Inline, ""));
            }
        }
        let mut terms: Vec<_> = uses
            .iter()
            .map(|(name, kind, argument)| match kind {
                Use::Call => format!("{name}({argument})"),
                Use::WeakCall => format!("({name} ? {name}({argument}) : 0)"),
                Use::Address => format!("(((long){name})!=0)"),
                Use::Data => name.clone(),
                Use::Inline => format!("{name}()"),
            })
            .collect();
        rng.shuffle(&mut terms);
        let expression: String = terms.iter().map(|term| format!("*100+{term}")).collect();
        source.push(format!("extern \"C\" int t{unit}(void){{ return 0{expression}; }}"));
        let file = format!("m{unit}.cc");
        c.write(&file, source.join("\n") + "\n")?;
        let object = format!("m{unit}.o");
        checked(c.cmd("clang++").args(["--target=wasm32", "-O1", "-c", &file, "-o", &object]), 60, false)?;
    }
    // Each item is one or more consecutive arguments.
    let mut items: Vec<Vec<String>> = Vec::new();
    let mut libraries: Vec<(&str, Vec<String>)> = Vec::new();
    for unit in 0..units {
        let object = format!("m{unit}.o");
        match rng.choice(&["eager", "eager", "lib1", "lib2", "lazy"]) {
            "eager" => items.push(vec![object]),
            "lazy" => items.push(vec!["--start-lib".into(), object, "--end-lib".into()]),
            library => match libraries.iter_mut().find(|(name, _)| *name == library) {
                Some((_, members)) => members.push(object),
                None => libraries.push((library, vec![object])),
            },
        }
    }
    for (library, members) in &mut libraries {
        rng.shuffle(members);
        let archive = format!("{library}.a");
        checked(c.cmd("llvm-ar").arg("rc").arg(&archive).args(members.iter()), 60, false)?;
        let mut item = if rng.chance(0.15) { vec!["--whole-archive".to_owned()] } else { vec![] };
        item.extend([archive, "--no-whole-archive".to_owned()]);
        items.push(item);
    }
    rng.shuffle(&mut items);
    // wasm-ld needs an input file outside any archive or group.
    if !items.iter().any(|item| item.len() == 1) {
        items.insert(0, vec!["m0.o".into()]);
    }
    let mut arguments: Vec<String> = items.concat();
    arguments.push("--no-entry".into());
    arguments.extend((0..units).map(|unit| format!("--export-if-defined=t{unit}")));
    for name in SYMBOLS {
        if rng.chance(0.2) {
            arguments.extend(["-u".to_owned(), name.to_owned()]);
        }
    }
    arguments.push("--allow-undefined".into());
    Ok(Plan { units, arguments, variants, comdats })
}

fn link(c: &Case, candidate: bool, arguments: &[String], out: &str) -> Result<Output> {
    let mut command = if candidate {
        let mut command = c.cmd(&c.bald);
        command.args(["-flavor", "wasm"]).env("BALD_CACHE", "0");
        command
    } else {
        c.cmd(reference_lld_path(Flavor::WasmLd))
    };
    run(command.args(arguments).args(["-o", out]), 60)
}

fn case(c: &Case, rng: &mut Rng) -> Result<()> {
    let plan = generate(c, rng)?;
    let manifest = json!({
        "arguments": plan.arguments,
        "coverage": {
            "variants": plan.variants,
            "comdats": plan.comdats,
            "archives": plan.arguments.iter().any(|a| a.ends_with(".a")),
            "whole_archive": plan.arguments.iter().any(|a| a == "--whole-archive"),
            "lazy": plan.arguments.iter().any(|a| a == "--start-lib"),
        },
    });
    c.write("manifest.json", serde_json::to_vec_pretty(&manifest)?)?;
    let reference = link(c, false, &plan.arguments, "ref.wasm")?;
    let bald = link(c, true, &plan.arguments, "bald.wasm")?;
    let stderr = |output: &Output| String::from_utf8_lossy(&output.stderr).into_owned();
    match (reference.status.success(), bald.status.success()) {
        (false, false) => {
            c.matched_rejection();
            return Ok(());
        }
        (false, true) => {
            return Err(bald_test_support_fuzz::finding(format!(
                "wasm-ld rejects the link and Bald accepts it: {}",
                stderr(&reference)
            )));
        }
        // With signature variants wasm-ld checks a strong definition only
        // against the first, possibly weak, variant and misses the
        // duplicate; Bald reports it.
        (true, false) if plan.variants && stderr(&bald).contains("duplicate symbol") => {
            c.skip();
            return Ok(());
        }
        (true, false) => {
            return Err(bald_test_support_fuzz::finding(format!(
                "Bald rejects a link wasm-ld accepts: {}",
                stderr(&bald)
            )));
        }
        (true, true) => {}
    }
    c.write("run.js", RUNNER)?;
    let output =
        checked(c.cmd("node").arg("run.js").arg(plan.units.to_string()).args(["ref.wasm", "bald.wasm"]), 60, false)?;
    let text = String::from_utf8(output.stdout)?;
    let mut lines = text.lines();
    let (expected, observed) = (lines.next().context("no reference result")?, lines.next().context("no result")?);
    // wasm-ld 23 can emit an invalid module for signature variants.
    if expected == "invalid" {
        c.skip();
        return Ok(());
    }
    // A call that extracts a definition of another signature: wasm-ld 23
    // checks neither and writes a call of the wrong type, Bald warns and
    // traps (crates/bald-wasm/PARITY.md). Results then differ by design.
    if observed != expected && !mismatched(&stderr(&bald)).is_subset(&mismatched(&stderr(&reference))) {
        c.skip();
        return Ok(());
    }
    ensure!(expected.starts_with('['), "unexpected reference result {expected}");
    ensure_candidate(observed == expected, format!("t0.. returned {observed}, wasm-ld {expected}"))
}

/// The names a link warns of a function signature mismatch for.
fn mismatched(stderr: &str) -> std::collections::BTreeSet<String> {
    let names = stderr.lines().filter_map(|line| line.split("function signature mismatch: ").nth(1));
    names.map(|name| name.trim().to_owned()).collect()
}

fn main() {
    semantic_wasm("WebAssembly resolution", &["clang++", "llvm-ar", "node"], case);
}
