//! Compare WebAssembly links under unusual options with wasm-ld. Each case
//! compiles one random program (`program.rs`) and links it with several
//! random option sets (`options.rs`). For each link:
//!
//! - both linkers accept it or both reject it;
//! - the modules need and offer the same things, and every exported test
//!   returns the same number in Node (`runner.js`);
//! - Bald writes the same bytes with one thread, with four, and through a
//!   relink cache that last saw the program linked with other options;
//! - the Lean checkers accept Bald's module, if `LEAN_PATH` names a directory
//!   that has `WasmLinkValidMain` and `WasmLinkMeaningReplay`
//!   (`clanker-docs/wasm-option-fuzzing.md` says how to build them).
mod options;
mod program;

use anyhow::{Context, Result, ensure};
use bald_test_support_fuzz::{Case, Rng, checked, finding, run, semantic_wasm};
use bald_test_support_lld::{Flavor, reference_lld_path};
use options::{Kind, Link};
use program::{Program, Shape};
use serde_json::{Value, json};
use std::collections::BTreeSet;
use std::path::PathBuf;
use std::process::Output;

const LINKS: usize = 8;

fn checker(name: &str) -> Option<PathBuf> {
    let path = PathBuf::from(std::env::var_os("LEAN_PATH")?).join(name);
    path.is_file().then_some(path)
}

fn text(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned() + &String::from_utf8_lossy(&output.stdout)
}

fn bald(c: &Case, arguments: &[String], extra: &[&str], cache: &str) -> Result<Output> {
    let mut command = c.cmd(&c.bald);
    command.args(["-flavor", "wasm"]).args(arguments).args(extra).env("BALD_CACHE", cache);
    run(&mut command, 60)
}

fn lld(c: &Case, arguments: &[String], extra: &[&str]) -> Result<Output> {
    run(c.cmd(reference_lld_path(Flavor::WasmLd)).args(arguments).args(extra), 60)
}

/// Errors of wasm-ld for links that Bald accepts on purpose (`crates/bald-wasm/PARITY.md`).
const PARITY_REJECTIONS: [&str; 2] = [
    // Code for missing hidden data gets a null address, as other code does.
    "R_WASM_MEMORY_ADDR_REL_SLEB is not supported against an undefined symbol",
    "R_WASM_MEMORY_ADDR_REL_SLEB64 is not supported against an undefined symbol",
];

/// Errors of Bald for links that wasm-ld turns into modules that are not valid.
const PARITY_ERRORS: [&str; 2] =
    ["undefined symbol: __cpp_exception", "maximum memory too large, cannot be greater than 4294967295"];

/// Whether both linkers accept a link, or why they disagree.
fn agree(shape: &Shape, arguments: &[String], reference: &Output, candidate: &Output) -> Result<bool> {
    // A fault of this program would otherwise look like a link that both reject.
    ensure!(!text(reference).contains("cannot open"), "{}", text(reference));
    match (reference.status.success(), candidate.status.success()) {
        (true, true) => Ok(true),
        (false, false) => Ok(false),
        (false, true) if PARITY_REJECTIONS.iter().any(|error| text(reference).contains(error)) => Ok(false),
        // Bald does not count debug sections as uses of a missing wrapper.
        (false, true)
            if shape.debug
                && arguments.iter().any(|a| a == "--no-gc-sections")
                && first_error(reference).contains("undefined symbol: __wrap_") =>
        {
            Ok(false)
        }
        (true, false) if PARITY_ERRORS.iter().any(|error| text(candidate).contains(error)) => Ok(false),
        // They look for mismatched signatures at different times.
        _ if shape.variants => Ok(false),
        (theirs, _) => {
            let (by, output) = if theirs { ("Bald", candidate) } else { ("wasm-ld", reference) };
            Err(finding(format!("only {by} rejects: {}\n{:?}", first_error(output), arguments)))
        }
    }
}

/// wasm-ld crashes on a few combinations, which leaves nothing to compare.
fn crashed(output: &Output) -> bool {
    output.status.code().is_none()
}

fn first_error(output: &Output) -> String {
    let text = text(output);
    let line = text.lines().find(|line| line.contains("error:")).or_else(|| text.lines().next()).unwrap_or("no output");
    format!("{line} ({})", output.status)
}

fn case(c: &Case, rng: &mut Rng) -> Result<()> {
    c.write("runner.js", include_str!("runner.js"))?;
    c.write("allowed.txt", "s0\ns1\ns2\nabsent\n")?;
    c.write("empty.c", "")?;
    for directory in ["single", "cached"] {
        std::fs::create_dir(c.dir.join(directory))?;
    }
    let program = program::generate(c, rng)?;
    let target = if program.shape.wide { "--target=wasm64" } else { "--target=wasm32" };
    let empty = ["-c", "empty.c", "-o", "empty.o"];
    checked(c.cmd("clang").arg(target).args(empty), 60, false)?;
    let links: Vec<Link> = (0..LINKS).map(|_| options::choose(rng, &program)).collect();
    let mut coverage = serde_json::Map::new();
    for (feature, count) in &program.shape.features {
        coverage.insert((*feature).to_owned(), json!(count));
    }
    let mut linked = Vec::new();
    for (i, link) in links.iter().enumerate() {
        let log = json!({
            "arguments": link.arguments,
            "partial": link.partial.as_ref().map(options::Partial::json),
            "library": link.library.as_ref().map(options::Partial::json),
        });
        c.write(format!("link{i}.json"), serde_json::to_vec_pretty(&log)?)?;
        if one(c, i, link, &program.shape)? {
            linked.push(i);
            for feature in link.features() {
                coverage.insert(feature.to_owned(), json!(1));
            }
        }
    }
    if linked.is_empty() {
        c.matched_rejection();
    } else {
        for feature in compare(c, &program, &links, &linked)? {
            coverage.insert(feature.to_owned(), json!(1));
        }
    }
    c.write("manifest.json", serde_json::to_vec_pretty(&json!({ "coverage": coverage }))?)
}

/// LLVM and Lean can read the linking data of a file that Bald wrote.
fn readable(c: &Case, file: &str) -> Result<()> {
    let output =
        run(c.cmd(program::llvm_tool("llvm-readobj")).args(["--symbols", "--relocations", "--sections", file]), 60)?;
    if !output.status.success() {
        return Err(finding(format!("LLVM cannot read {file}: {}", text(&output))));
    }
    if file.ends_with(".o")
        && let Some(reader) = checker("WasmLinkReadMain")
    {
        let output = run(c.cmd(reader).arg(file), 60)?;
        if !output.status.success() {
            return Err(finding(format!("Lean cannot read {file}: {}", text(&output))));
        }
    }
    Ok(())
}

/// Link `link` every way. Whether there are modules to compare.
fn one(c: &Case, i: usize, link: &Link, shape: &Shape) -> Result<bool> {
    for (first, mode, name) in [(&link.partial, "-r", "partial.o"), (&link.library, "--shared", "lib.so")] {
        let Some(first) = first else { continue };
        let arguments: Vec<String> = [&[mode.to_owned()], &first.options[..], &first.inputs[..]].concat();
        let reference = lld(c, &arguments, &["-o", &format!("lld-{name}")])?;
        if crashed(&reference) {
            return Ok(false);
        }
        let candidate = bald(c, &arguments, &["-o", &format!("bald-{name}")], "0")?;
        if !agree(shape, &arguments, &reference, &candidate).map_err(|e| e.context(mode))? {
            return Ok(false);
        }
        if mode == "-r" {
            readable(c, "bald-partial.o")?;
        }
        let from = format!("{}-{name}", if first.by_bald { "bald" } else { "lld" });
        std::fs::copy(c.dir.join(&from), c.dir.join(name))?;
        std::fs::copy(c.dir.join(from), c.dir.join(format!("{i}-{name}")))?;
    }
    let response = [format!("@inputs{i}.rsp")];
    let arguments = if link.response {
        c.write(format!("inputs{i}.rsp"), link.arguments.join("\n"))?;
        &response[..]
    } else {
        &link.arguments[..]
    };
    // The name section holds the file name, so only the directories differ.
    for directory in ["bald", "lld"] {
        std::fs::create_dir_all(c.dir.join(format!("{directory}/{i}")))?;
    }
    let (ours, theirs) = (format!("bald/{i}/out.wasm"), format!("lld/{i}/out.wasm"));
    let reference = lld(c, arguments, &["-o", &theirs])?;
    if crashed(&reference) {
        return Ok(false);
    }
    let room = match link.incremental {
        None => &[][..],
        Some(true) => &["--incremental"],
        Some(false) => &["--no-incremental"],
    };
    let candidate = bald(c, arguments, &[&["-o", &ours, "--threads=4"], room].concat(), "0")?;
    if !agree(shape, &link.arguments, &reference, &candidate)? {
        return Ok(false);
    }
    // LLVM expects padded fields, so it cannot read relocations of short ones.
    let has = |option: &str| link.arguments.iter().any(|a| a == option);
    if has("--emit-relocs") && !has("--compress-relocations") {
        readable(c, &ours)?;
    }
    let expected = std::fs::read(c.dir.join(&ours))?;
    // `cached` is one output, linked in turn with each set of options.
    for (name, thread, cache, how) in
        [("single", "--threads=1", "0", "one thread"), ("cached", "--threads=4", "cache", "a cached link")]
    {
        let name = format!("{name}/out.wasm");
        let output = bald(c, arguments, &[&["-o", &name, thread], room].concat(), cache)?;
        if !output.status.success() {
            return Err(finding(format!("{how} fails: {}\n{:?}", first_error(&output), link.arguments)));
        }
        if std::fs::read(c.dir.join(&name))? != expected {
            return Err(finding(format!("{how} writes other bytes than a plain link\nlink {i}: {:?}", link.arguments)));
        }
    }
    Ok(true)
}

/// The parts of a module's description that both linkers must agree on.
fn interface(module: &Value) -> Vec<(&'static str, Value)> {
    let sorted = |value: &Value| {
        let mut items: Vec<String> = value.as_array().into_iter().flatten().map(Value::to_string).collect();
        items.sort();
        json!(items)
    };
    vec![
        ("results", module["results"].clone()),
        ("thread", module["thread"].clone()),
        ("imports", sorted(&module["imports"])),
        ("exports", sorted(&module["exports"])),
        ("tables", sorted(&module["tables"])),
        ("memories", module["memories"].clone()),
        ("custom sections", sorted(&module["customs"])),
        ("needed", module["needed"].clone()),
        ("features", module["features"].clone()),
        ("dylink", json!([module["dylink"]["align"], module["dylink"]["table"], module["dylink"]["tableAlign"]])),
    ]
}

/// Compare the linked modules. What the Lean checkers had to say.
fn compare(c: &Case, program: &Program, links: &[Link], linked: &[usize]) -> Result<BTreeSet<&'static str>> {
    let files: Vec<String> =
        linked.iter().flat_map(|i| [format!("lld/{i}/out.wasm"), format!("bald/{i}/out.wasm")]).collect();
    let programs = files.iter().zip(linked.iter().flat_map(|i| [i, i])).map(|(file, &i)| match &links[i].library {
        Some(_) if links[i].kind != Kind::Executable => format!("{file},{i}-lib.so"),
        _ => file.clone(),
    });
    let output = checked(c.cmd("node").arg("runner.js").args(programs), 60, false)?;
    let modules: Vec<Value> =
        String::from_utf8(output.stdout)?.lines().map(serde_json::from_str).collect::<Result<_, _>>()?;
    ensure!(modules.len() == files.len(), "the runner described {} of {} modules", modules.len(), files.len());
    let verdicts = match checker("WasmLinkValidMain") {
        None => None,
        Some(path) => {
            let output = checked(c.cmd(path).args(files.iter().skip(1).step_by(2)), 120, false)?;
            Some(String::from_utf8(output.stdout)?.lines().map(str::to_owned).collect::<Vec<_>>())
        }
    };
    let meaning = checker("WasmLinkMeaningReplay");
    let mut judged = BTreeSet::new();
    for (n, (&i, pair)) in linked.iter().zip(modules.chunks(2)).enumerate() {
        let (theirs, ours, link) = (&pair[0], &pair[1], &links[i]);
        let at = format!("\nlink {i}: {:?}", link.arguments);
        let theirs_valid = theirs["valid"] == true;
        // wasm-ld's own `-r` output may already call functions with wrong arguments.
        let variants = program.shape.variants;
        if variants && !theirs_valid && link.partial.as_ref().is_some_and(|p| !p.by_bald) {
            continue;
        }
        if ours["valid"] != true && !link.small_pages() {
            return Err(finding(format!("invalid module (wasm-ld's valid: {theirs_valid}): {}{at}", ours["reason"])));
        }
        if let Some(verdict) = verdicts.as_ref().map(|v| v.get(n).context("missing verdict")).transpose()?
            && verdict.starts_with("invalid")
            && !link.small_pages()
        {
            return Err(finding(format!("only Lean calls the module {verdict}{at}")));
        }
        // wasm-ld misses mismatches of calls that extract a definition.
        if variants && link.lazy() {
            continue;
        }
        let (theirs, ours) = (&comparable(theirs, program, link), &comparable(ours, program, link));
        let ours = &roomless(theirs, ours, link);
        let theirs = &needed(theirs, ours, link);
        for ((part, expected), (_, observed)) in interface(theirs).into_iter().zip(interface(ours)) {
            let unclear = ["results", "thread"].contains(&part) && (!theirs_valid || link.starved());
            if unclear || expected == observed {
                continue;
            }
            let mut difference = differing(&expected, &observed);
            if part != "results" {
                difference.clear();
            } else {
                let all = difference.len();
                let hidden = program.hides_data();
                difference.retain(|name| !link.expects(name, &theirs["results"][name], &ours["results"][name], hidden));
                // Its import of missing hidden data needs `__wasm_apply_data_relocs`,
                // and calling that export runs a command's constructors again.
                let dynamic = |a: &String| a == "--unresolved-symbols=import-dynamic";
                let reruns = hidden && link.kind == Kind::Executable && link.arguments.iter().any(dynamic);
                if difference.len() < all || reruns {
                    // A test that traps leaves other values behind, too. Missing data
                    // is at address 0, so a store to it can change `seen`.
                    let state = ["_seen", "_constructor", "_many", "_switch", "_data_store"];
                    difference.retain(|name| !state.iter().any(|feature| name.ends_with(feature)));
                }
                if difference.is_empty() {
                    continue;
                }
            }
            let difference: BTreeSet<&str> =
                difference.into_iter().map(|name| name.splitn(3, '_').nth(2).unwrap_or(name)).collect();
            let difference = difference.into_iter().collect::<Vec<_>>().join(" ");
            return Err(finding(format!("other {part} {difference}{at}\nwasm-ld: {expected}\nBald:    {observed}")));
        }
        if let Some(meaning) = &meaning
            && link.kind == Kind::Executable
            && !program.shape.atomics
            && link.partial.is_none()
            && link.library.is_none()
            && !link.null_data()
        {
            // It refuses options that change nothing in the program.
            let silent =
                ["--emit-relocs", "--print-gc-sections", "--trace", "--Map=", "-Map=", "--build-id", "--why-extract="];
            let arguments = link.arguments.iter().filter(|a| !silent.iter().any(|option| a.starts_with(option)));
            let check = |file: &str| run(c.cmd(meaning).arg(file).args(arguments.clone()), 120);
            let output = check(&format!("bald/{i}/out.wasm"))?;
            let said = text(&output);
            judged.insert(if output.status.success() { "lean_meaning" } else { "lean_meaning_limit" });
            // What it says of wasm-ld's module too is a limit of the checker.
            if !output.status.success()
                && !said.contains("unsupported option")
                && check(&format!("lld/{i}/out.wasm"))?.status.success()
            {
                return Err(finding(format!("Lean refuses the link: {}{at}", said.trim())));
            }
        }
    }
    Ok(judged)
}

/// A description without what `crates/bald-wasm/PARITY.md` says may differ.
fn comparable(module: &Value, program: &Program, link: &Link) -> Value {
    let mut module = module.clone();
    if let Some(imports) = module["imports"].as_array_mut() {
        // A missing wrapper is an import only in Bald's PIC output.
        imports.retain(|import| {
            link.kind == Kind::Executable || !import["name"].as_str().is_some_and(|name| name.starts_with("__wrap_"))
        });
        // Nothing can supply a missing hidden symbol, but wasm-ld asks for it.
        imports.retain(|import| {
            let module = import["module"].as_str().unwrap_or_default();
            let hidden = program.shape.hidden.contains(import["name"].as_str().unwrap_or_default());
            !(hidden && (module == "env" || module.starts_with("GOT.")))
        });
    }
    // Without PIC, this function exists only to use what the GOT imports.
    let got = |import: &Value| import["module"].as_str().is_some_and(|module| module.starts_with("GOT."));
    if link.kind == Kind::Executable
        && !module["imports"].as_array().is_some_and(|imports| imports.iter().any(got))
        && let Some(exports) = module["exports"].as_array_mut()
    {
        exports.retain(|export| export["name"] != "__wasm_apply_data_relocs");
    }
    // Bald's entry for missing hidden data is internal, so this function sets it.
    if link.kind != Kind::Executable
        && program.hides_data()
        && let Some(exports) = module["exports"].as_array_mut()
    {
        exports.retain(|export| export["name"] != "__wasm_apply_global_relocs");
    }
    // wasm-ld drops relocations between debug sections if it collects garbage.
    if link.regroups()
        && let Some(customs) = module["customs"].as_array_mut()
    {
        customs.retain(|name| !name.as_str().is_some_and(|name| name.starts_with("reloc..debug_")));
    }
    // wasm-ld writes 4 GiB of 1-byte pages, which is more than the format allows.
    let in_format = |memory: &mut Value| {
        if memory["page"] == 0 && memory["max"] == 1_u64 << 32 {
            memory["max"] = u32::MAX.into();
        }
    };
    module["memories"].as_array_mut().into_iter().flatten().for_each(in_format);
    let imports = module["imports"].as_array_mut().into_iter().flatten();
    // Only wasm-ld gives a missing or mismatched function a table slot.
    let slots = program.shape.variants || link.stubs() || !program.shape.hidden.is_empty();
    for import in imports {
        if slots && import["kind"] == "table" {
            import["desc"]["min"] = Value::Null;
        }
        if import["kind"] == "memory" {
            in_format(&mut import["desc"]);
        }
        // wasm-ld takes lazy data for functions.
        if import["module"] == "GOT.func" && import["name"].as_str().is_some_and(|name| name.starts_with('d')) {
            import["module"] = "GOT.mem".into();
        }
    }
    if slots {
        module["tables"] = Value::Null;
        module["dylink"]["table"] = Value::Null;
    }
    module
}

/// `ours` without what Bald adds for later edits: custom sections, and
/// up to four more pages of memory than wasm-ld needs. It may also need
/// less, as it leaves out the copies of COMDATs that it does not use.
fn roomless(theirs: &Value, ours: &Value, link: &Link) -> Value {
    let mut ours = ours.clone();
    let room = link.incremental != Some(false);
    if room && let Some(customs) = ours["customs"].as_array_mut() {
        customs.retain(|name| name != "bald.room");
    }
    let adjust = |theirs: &Value, ours: &mut Value| {
        let (Some(least), Some(min)) = (theirs["min"].as_u64(), ours["min"].as_u64()) else { return };
        let page = if ours["page"] == 0 { 1 } else { 65536 };
        let more = room && min > least && (min - least) * page <= 4 * 65536;
        // Other padding can also take the end of the data over a page boundary.
        let padding = link.regroups() && min.abs_diff(least) * page <= 65536;
        if more || padding || (link.keeps_discarded() && min < least) {
            if ours["max"] == ours["min"] {
                ours["max"] = theirs["max"].clone();
            }
            ours["min"] = theirs["min"].clone();
        }
    };
    adjust(&theirs["memories"][0], &mut ours["memories"][0]);
    let memory = |module: &Value| module["imports"].as_array()?.iter().position(|i| i["kind"] == "memory");
    if let (Some(a), Some(b)) = (memory(theirs), memory(&ours)) {
        adjust(&theirs["imports"][a]["desc"], &mut ours["imports"][b]["desc"]);
    }
    ours
}

/// `theirs` without imports that nothing uses. wasm-ld asks for them if it
/// collects no garbage.
fn needed(theirs: &Value, ours: &Value, link: &Link) -> Value {
    let mut theirs = theirs.clone();
    if link.keeps_discarded()
        && let (Some(imports), Some(ours)) = (theirs["imports"].as_array_mut(), ours["imports"].as_array())
    {
        imports.retain(|import| import["kind"] != "func" || ours.contains(import));
    }
    theirs
}

/// The tests whose results differ.
fn differing<'a>(expected: &'a Value, observed: &'a Value) -> BTreeSet<&'a str> {
    let names = |value: &'a Value| value.as_object().into_iter().flat_map(serde_json::Map::keys);
    names(expected)
        .chain(names(observed))
        .filter(|name| expected.get(name) != observed.get(name))
        .map(String::as_str)
        .collect()
}

/// Older versions of Node load neither 64-bit memories nor standard exceptions.
fn node_loads_everything() -> bool {
    let Ok(output) = std::process::Command::new("node").arg("--version").output() else { return false };
    let version = String::from_utf8_lossy(&output.stdout);
    let major = version.trim_start_matches('v').split('.').next().and_then(|major| major.parse::<u32>().ok());
    major.is_some_and(|major| major >= 24)
}

fn main() {
    if !node_loads_everything() {
        println!("skipping WebAssembly options: needs Node 24 or later");
        return;
    }
    semantic_wasm("WebAssembly options", &["clang", "clang++", "llvm-ar", "node"], case);
}
