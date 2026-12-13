//! Compare cached incremental links to scratch links after each edit.
mod model;
use anyhow::{Context, Result, ensure};
use bald_test_support_fuzz::{Case, Rng, checked, ensure_candidate, finding, interrupt, root, run, semantic_native};
use bald_test_support_host_tools::elf_image::{Image, SHT_NOBITS};
use bald_test_support_host_tools::elf_symbols::Symbol;
use bald_test_support_incremental::loader_view::loads_like;
use model::{Unit, add_foreign_call, apply_edit, entry_source, generate};
use serde_json::json;
use std::collections::BTreeMap;
use std::fs;
use std::time::{Duration, Instant};

type Tally = BTreeMap<&'static str, usize>;
/// The unit an edit of `_start`'s roots changes.
const ENTRY: usize = usize::MAX;

/// `flags`: unoptimized code keeps every call a call, as a debug build's
/// does, so an edit that takes one away leaves chains of definitions to
/// collect; `-g` adds the debug sections a re-placing patch describes anew.
fn compile(c: &Case, flags: &[&str], stem: &str, source: String) -> Result<()> {
    let file = format!("{stem}.c");
    c.write(&file, source)?;
    checked(
        c.cmd("cc").arg("-c").args(flags).args(["-ffunction-sections", "-fdata-sections", "-fno-pic", &file]),
        60,
        false,
    )?;
    Ok(())
}

/// Where a debugger puts each address of `image`: source file and line.
fn lines(c: &Case, image: &str, addresses: &[u64]) -> Result<Vec<String>> {
    let mut cmd = c.cmd("llvm-addr2line");
    cmd.args(["-e", image]).args(addresses.iter().map(|address| format!("{address:#x}")));
    let output = checked(&mut cmd, 60, false)?;
    let text = String::from_utf8_lossy(&output.stdout);
    Ok(text.lines().map(|line| line.rsplit('/').next().unwrap_or(line).to_owned()).collect())
}

fn verdict(stderr: &[u8]) -> &'static str {
    let text = String::from_utf8_lossy(stderr);
    ["replace", "null", "patch"]
        .into_iter()
        .find(|route| text.contains(&format!("bald: {route}-link")))
        .unwrap_or("full")
}

fn retains_layout(route: &str, previous: bool) -> bool {
    route == "replace" || (previous && route != "full")
}

fn link_command(c: &Case, options: &[&str], units: &[Unit]) -> std::process::Command {
    let mut cmd = c.cmd(&c.bald);
    cmd.args(["--no-fork", "--incremental", "-e", "_start", "--stats"]).args(options).args(["-o", "out"]);
    cmd.args((0..units.len()).map(|i| format!("u{i}.o"))).arg("entry.o");
    cmd
}

fn link(c: &Case, options: &[&str], units: &[Unit], cached: bool) -> Result<&'static str> {
    if cached {
        let mut cmd = link_command(c, options, units);
        let result = checked(&mut cmd, 60, false).map_err(|e| finding(format!("{e:#}")))?;
        return Ok(verdict(&result.stderr));
    }
    let mut cmd = c.cmd(&c.bald);
    cmd.args(["--no-fork", "--incremental", "-e", "_start"]).env("BALD_CACHE", "0");
    cmd.args(options).args(["-o", "scratch.bin"]).args((0..units.len()).map(|i| format!("u{i}.o"))).arg("entry.o");
    Ok(verdict(&checked(&mut cmd, 60, false)?.stderr))
}

fn bytes(image: &Image, symbol: &Symbol) -> Result<Vec<u8>> {
    let section = image.sections.get(symbol.shndx as usize).context("missing data section")?;
    let start = symbol.value.checked_sub(section.addr).context("symbol before its section")?;
    let end = start.checked_add(symbol.size).context("symbol range overflow")?;
    ensure!(end <= section.size && symbol.size <= image.file_size(), "invalid symbol size");
    if section.kind == SHT_NOBITS {
        return Ok(vec![0; symbol.size as usize]);
    }
    Ok(image.contents(section)[start as usize..end as usize].to_vec())
}

fn compare(c: &Case, units: &[Unit], allow_layout: bool) -> Result<()> {
    let out = c.dir.join("out");
    let scratch = c.dir.join("scratch.bin");
    let a = fs::read(&out)?;
    let b = fs::read(&scratch)?;
    let identical = a == b;
    ensure!(allow_layout || identical, "byte-preserving relink differs from scratch");
    // Keep every existing structural rule, including moved symbols. One
    // invocation suffices for both files, or just one if byte-identical.
    let mut verifier = c.cmd("python3");
    verifier
        .arg("-B")
        .arg(root().join("scripts/verify-output.py"))
        .arg("out")
        .env("BALD_VERIFY_STRICT", "1")
        .env_remove("BALD_VERIFY_SKIP");
    if !identical {
        verifier.arg("scratch.bin");
    }
    checked(&mut verifier, 60, false)?;
    ensure!(a.len() >= 64 && b.len() >= 64 && a[..4] == *b"\x7fELF" && b[..4] == *b"\x7fELF", "invalid ELF image");
    if !identical {
        ensure!(
            a[4..8] == b[4..8]
                && a[16..20] == b[16..20]
                && a[48..52] == b[48..52]
                && (a[24..32] == [0; 8]) == (b[24..32] == [0; 8]),
            "ELF headers differ"
        );
        loads_like(&out, &scratch).map_err(anyhow::Error::msg)?;
    }
    let fresh = Image::read(&scratch);
    let expected = fresh.symbol_records(false);
    let patched = (!identical).then(|| Image::read(&out));
    let actual = patched.as_ref().map(|i| i.symbol_records(false));
    for data in units.iter().flat_map(|unit| &unit.data) {
        let name = &data.name;
        // Scratch GC can remove unused data. A patch may keep it.
        let Some(symbol) = expected.get(name) else { continue };
        ensure!(symbol.value % data.align == 0, "scratch lost alignment {} of {name}", data.align);
        if let (Some(image), Some(table)) = (&patched, &actual) {
            let retained = table.get(name).with_context(|| format!("missing data symbol {name}"))?;
            ensure!(retained.value % data.align == 0, "patch lost alignment {} of {name}", data.align);
            ensure!(bytes(image, retained)? == bytes(&fresh, symbol)?, "{name} differs from scratch");
        }
    }
    // A debugger finds each function's source where a full link puts it.
    if let (Some(table), true) = (&actual, fresh.has(".debug_line")) {
        let functions = units.iter().flat_map(Unit::functions);
        let names: Vec<&String> =
            functions.filter(|name| expected.contains_key(*name) && table.contains_key(*name)).collect();
        let want = lines(c, "scratch.bin", &names.iter().map(|name| expected[*name].value).collect::<Vec<_>>())?;
        let got = lines(c, "out", &names.iter().map(|name| table[*name].value).collect::<Vec<_>>())?;
        for ((name, want), got) in names.iter().zip(&want).zip(&got) {
            ensure!(want.starts_with("??") || want == got, "{name}'s source is {got}, and {want} in a full link");
        }
    }
    let cached = run(&mut c.cmd("./out"), 20)?;
    let expected = run(&mut c.cmd("./scratch.bin"), 20)?;
    ensure!(
        cached.status.code().is_some() && expected.status.code().is_some() && cached == expected,
        "cached {cached:?} differs from scratch or signaled {expected:?}"
    );
    Ok(())
}

fn check(c: &Case, options: &[&str], units: &[Unit], allow_layout: bool) -> Result<()> {
    link(c, options, units, false)?;
    // The test-support ELF reader uses assertions for malformed images.
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| compare(c, units, allow_layout)))
        .map_err(|_| finding("invalid linked ELF image"))?
        .map_err(finding)
}

fn case(c: &Case, rng: &mut Rng, cycles: &mut Tally, performed: &mut Tally) -> Result<()> {
    let (mut units, entries) = generate(rng);
    let opt = rng.choice(&["-O0", "-O1", "-O2"]);
    let debug = rng.chance(0.5);
    let flags: &[&str] = if debug { &[opt, "-g"] } else { &[opt] };
    // `_start` calls only some entries: an edit that drops a root or a call
    // leaves what only it reached for a collecting link to drop.
    let mut roots: Vec<String> = entries.iter().filter(|_| rng.chance(0.6)).cloned().collect();
    if roots.is_empty() {
        roots.push(entries[0].clone());
    }
    for (i, unit) in units.iter().enumerate() {
        compile(c, flags, &format!("u{i}"), unit.source())?;
    }
    compile(c, flags, "entry", entry_source(&roots))?;
    let mut options = Vec::new();
    if rng.chance(0.4) {
        options.push("--gc-sections");
    }
    if rng.chance(0.3) {
        options.extend(["-z", "now"]);
    }
    link(c, &options, &units, true)?;
    check(c, &options, &units, false)?;

    let mut tally = Tally::from([("null", 0), ("patch", 0), ("replace", 0), ("full", 0)]);
    *tally.entry(opt).or_default() += 1;
    *tally.entry(if debug { "-g" } else { "no -g" }).or_default() += 1;
    let output = c.dir.join("out");
    let previous = fs::read(&output)?;
    *tally.entry(link(c, &options, &units, true)?).or_default() += 1;
    ensure_candidate(previous == fs::read(&output)?, "unchanged relink changed bytes")?;

    let mut replaced = false;
    let mut edits = Vec::new();
    // How long the last cached link took: an interruption lands within it.
    let mut last = Duration::from_millis(20);
    for _ in 0..rng.int(4, 10) {
        let mut edit = |units: &mut Vec<Unit>, rng: &mut Rng| match rng.below(8) {
            0 => add_foreign_call(units, rng),
            1 => {
                let name = rng.choice(&entries);
                match roots.iter().position(|root| *root == name) {
                    Some(_) if roots.len() == 1 => (ENTRY, "skip"),
                    Some(at) => {
                        roots.remove(at);
                        (ENTRY, "drop_root")
                    }
                    None => {
                        roots.push(name);
                        (ENTRY, "add_root")
                    }
                }
            }
            _ => apply_edit(units, rng),
        };
        let mut batch = vec![edit(&mut units, rng)];
        if rng.chance(0.34) {
            batch.push(edit(&mut units, rng));
        }
        edits.extend(batch.iter().map(|&(_, edit)| edit));
        if batch.iter().all(|&(_, edit)| edit == "skip") {
            continue;
        }
        if batch.iter().any(|&(j, edit)| j == ENTRY && edit != "skip") {
            compile(c, flags, "entry", entry_source(&roots))?;
        }
        // Only edited translation units need recompiling.
        for (i, unit) in units.iter().enumerate() {
            if batch.iter().any(|&(j, edit)| i == j && edit != "skip") {
                compile(c, flags, &format!("u{i}"), unit.source())?;
            }
        }
        // A build interrupted mid-link leaves the output and cache for the
        // next link, which must still agree with scratch. An attempt that got
        // as far as rewriting the output may have re-placed it.
        if rng.chance(0.25) {
            let before = fs::read(&output)?;
            let killed = interrupt(&mut link_command(c, &options, &units), last.mul_f64(rng.random()))?;
            *tally.entry(if killed { "interrupted" } else { "uninterrupted" }).or_default() += 1;
            replaced |= fs::read(&output).ok().as_ref() != Some(&before);
        }
        // An interrupted link may have left no output at all.
        let previous = fs::read(&output).unwrap_or_default();
        let started = Instant::now();
        let route = link(c, &options, &units, true).with_context(|| format!("relink after {batch:?}"))?;
        last = started.elapsed();
        *tally.entry(route).or_default() += 1;
        if route == "null" && !previous.is_empty() {
            ensure_candidate(previous == fs::read(&output)?, "null link changed bytes")?;
        }
        // In-place and null routes inherit a preceding re-place's layout.
        replaced = retains_layout(route, replaced);
        check(c, &options, &units, replaced).with_context(|| format!("{route} after {batch:?}"))?;
    }
    let manifest = json!({"units":units.len(),"entries":entries,"roots":roots,"options":options,"edits":edits,"verdicts":tally,"coverage":tally});
    c.write("manifest.json", serde_json::to_vec_pretty(&manifest)?)?;
    for (route, count) in tally {
        *cycles.entry(route).or_default() += count;
    }
    for edit in edits {
        *performed.entry(edit).or_default() += 1;
    }
    Ok(())
}

fn main() {
    let mut cycles = Tally::new();
    let mut performed = Tally::new();
    semantic_native("incremental", &["cc", "readelf", "python3"], |c, rng| case(c, rng, &mut cycles, &mut performed));
    if !cycles.is_empty() {
        performed.remove("skip");
        let relinks: usize = ["null", "patch", "replace", "full"].iter().filter_map(|r| cycles.get(r)).sum();
        println!("{relinks} relinks {cycles:?}, edits {performed:?}");
    }
}

#[test]
fn replacement_route_and_null_history_are_preserved() {
    let routes =
        ["patch", "null", "full", "replace", "patch", "null", "patch", "full", "patch", "null", "replace", "full"];
    let mut replaced = false;
    let history = routes.map(|route| {
        let reported = verdict(format!("bald: {route}-link: 0.1 ms").as_bytes());
        assert_eq!(reported, route);
        replaced = retains_layout(reported, replaced);
        replaced
    });
    assert_eq!(history, [false, false, false, true, true, true, true, false, false, false, true, false]);
}

/// Exercise the validator on deterministic, code-only histories drawn from
/// the same generator as the general incremental differential campaign.
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
#[ignore = "requires Bald, bald-validate, GCC and an executable temporary filesystem"]
fn validate_generated_edits() -> Result<()> {
    use std::process::Command;
    let linker = fs::canonicalize(std::env::var("BALD_INTERNAL_TEST_GC_LINKER")?)?;
    let validator = fs::canonicalize(std::env::var("BALD_INTERNAL_TEST_VALIDATOR")?)?;
    for seed in [22, 38, 68] {
        let mut rng = Rng::new(seed);
        let (mut units, entries) = generate(&mut rng);
        assert!(units.iter().all(|u| u.data.is_empty()));
        let dir = tempfile::tempdir()?;
        let objects: Vec<_> = (0..=units.len()).map(|i| format!("{i}.o")).collect();
        let gcc = |i: usize, source: String| -> Result<()> {
            let file = format!("{i}.c");
            fs::write(dir.path().join(&file), source)?;
            checked(
                Command::new("gcc").current_dir(dir.path()).args([
                    "-O0",
                    "-c",
                    "-ffunction-sections",
                    "-fno-stack-protector",
                    "-fasynchronous-unwind-tables",
                    "-fcf-protection=none",
                    &file,
                ]),
                30,
                false,
            )?;
            Ok(())
        };
        for (i, unit) in units.iter().enumerate() {
            gcc(i, unit.source())?;
        }
        gcc(units.len(), entry_source(&entries))?;
        for step in 0..3 {
            if step == 1 {
                let (changed, edit) = add_foreign_call(&mut units, &mut rng);
                assert_eq!(edit, "foreign_call");
                gcc(changed, units[changed].source())?;
            } else if step == 2 {
                gcc(units.len(), entry_source(&entries[..1]))?;
            }
            let run = checked(
                Command::new(&linker)
                    .current_dir(dir.path())
                    .env("BALD_CACHE", dir.path().join("cache"))
                    .env("BALD_INTERNAL_REPLACE_SPACING", "0")
                    .args([
                        "--no-fork",
                        "--incremental",
                        "--stats",
                        "--threads=1",
                        "-static",
                        "-e",
                        "_start",
                        "--gc-sections",
                        "--eh-frame-hdr",
                        "--build-id=none",
                        "-o",
                        "out",
                    ])
                    .args(&objects),
                30,
                false,
            )?;
            let route = verdict(&run.stderr);
            assert_eq!(route, if step == 0 { "full" } else { "replace" }, "seed {seed} step {step}");
            checked(
                Command::new(&validator)
                    .current_dir(dir.path())
                    .args(["--gc-sections", "--replaced", "out"])
                    .args(&objects),
                30,
                false,
            )?;
        }
    }
    Ok(())
}
