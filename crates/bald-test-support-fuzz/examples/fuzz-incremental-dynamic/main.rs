//! Compare cached incremental links of position-independent executables to
//! scratch links after each edit: programs that import from a shared
//! library, hold thread-local data and tables of function pointers, and
//! come from plain objects or members of a rebuilt archive, regular or thin.
//! `fuzz-incremental` covers static executables of plain objects.
mod model;
#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
mod validation;
use anyhow::Result;
use bald_test_support_fuzz::{Case, Rng, checked, finding, interrupt, is_finding, root, run, semantic_native, which};
use bald_test_support_host_tools::elf_image::{Image, PT_TLS};
use bald_test_support_host_tools::elf_symbols::Symbol;
use bald_test_support_incremental::loader_view::loader_view;
use model::{LIBRARY, Program};
use serde_json::json;
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::Command;
use std::time::{Duration, Instant};

type Tally = BTreeMap<&'static str, usize>;
const LOADER: &str = "/lib64/ld-linux-x86-64.so.2";

/// What a case draws once: how it compiles, archives and links.
struct Shape {
    compiler: &'static str,
    flags: Vec<&'static str>,
    debug: bool,
    options: Vec<&'static str>,
    /// Units after the first go into `libu.a`, rebuilt whole after each
    /// edit as a build system does; thin, it names its members.
    archived: bool,
    thin: bool,
}

impl Shape {
    fn draw(rng: &mut Rng, clang: bool) -> Self {
        let compiler = if clang && rng.chance(0.5) { "clang" } else { "cc" };
        let mut flags = vec![rng.choice(&["-O0", "-O1", "-O2"])];
        let debug = rng.chance(0.7);
        if debug {
            flags.push("-g");
        }
        flags.extend(rng.choice(&[&[][..], &["-fno-asynchronous-unwind-tables"], &["-funwind-tables"]]));
        // Without `--incremental`, a link of objects with debug info is
        // incremental by default.
        let mut options = if rng.chance(0.85) { vec!["--incremental"] } else { vec![] };
        if rng.chance(0.8) {
            options.push("--gc-sections");
        }
        if rng.chance(0.4) {
            options.extend(["-z", "pack-relative-relocs"]);
        }
        if rng.chance(0.3) {
            options.extend(["-z", "now"]);
        }
        for option in ["--export-dynamic", "--as-needed", "--hash-style=gnu"] {
            if rng.chance(0.2) {
                options.push(option);
            }
        }
        let archived = rng.chance(0.5);
        let thin = archived && rng.chance(0.3);
        Self { compiler, flags, debug, options, archived, thin }
    }

    fn coverage(&self) -> serde_json::Value {
        let mut coverage = serde_json::Map::new();
        for key in [self.compiler, self.flags[0]].iter().chain(&self.options) {
            coverage.insert((*key).to_owned(), true.into());
        }
        coverage.insert("-g".into(), self.debug.into());
        coverage.insert("archived".into(), self.archived.into());
        coverage.insert("thin".into(), self.thin.into());
        coverage.into()
    }
}

/// Compile the units whose source changed since `sources` saw them, and
/// rebuild the archive if one did: the link's inputs. Each source compiled
/// is kept as `history/STEP-STEM.c` too, for a finding's case to replay.
fn build(
    c: &Case,
    shape: &Shape,
    program: &Program,
    (sources, step): (&mut BTreeMap<String, String>, usize),
) -> Result<Vec<String>> {
    fs::create_dir_all(c.dir.join("history"))?;
    let mut files: Vec<(String, String)> = (0..program.units()).map(|i| (format!("u{i}"), program.source(i))).collect();
    files.push(("entry".into(), program.entry()));
    let mut rebuilt = false;
    for (stem, source) in files {
        if sources.get(&stem) == Some(&source) {
            continue;
        }
        let file = format!("{stem}.c");
        c.write(&file, &source)?;
        c.write(format!("history/{step:02}-{file}"), &source)?;
        let mut cmd = c.cmd(shape.compiler);
        cmd.args(["-c", "-fPIC", "-ffunction-sections", "-fdata-sections", "-fno-stack-protector"]);
        checked(cmd.args(&shape.flags).arg(&file), 60, false)?;
        rebuilt |= stem != "entry" && stem != "u0";
        sources.insert(stem, source);
    }
    let objects: Vec<String> = (0..program.units()).map(|i| format!("u{i}.o")).collect();
    if !shape.archived {
        return Ok(objects.into_iter().chain(["entry.o".to_owned()]).collect());
    }
    if rebuilt || !c.dir.join("libu.a").exists() {
        let _ = fs::remove_file(c.dir.join("libu.a"));
        let mut ar = c.cmd(c.target.ar());
        checked(ar.arg(if shape.thin { "rcsT" } else { "rcs" }).arg("libu.a").args(&objects[1..]), 60, false)?;
    }
    Ok(vec!["entry.o".into(), objects[0].clone(), "libu.a".into()])
}

fn verdict(stderr: &[u8]) -> &'static str {
    let text = String::from_utf8_lossy(stderr);
    ["replace", "null", "patch"]
        .into_iter()
        .find(|route| text.contains(&format!("bald: {route}-link")))
        .unwrap_or("full")
}

/// Whether the output keeps a re-placed layout, which may differ from a
/// scratch link's: a re-place's, or one an in-place route inherits.
fn retains_layout(route: &str, previous: bool) -> bool {
    route == "replace" || (previous && route != "full")
}

fn link_command(c: &Case, shape: &Shape, inputs: &[String], output: &str, cache: bool) -> Command {
    let mut cmd = c.cmd(&c.bald);
    cmd.args(["--no-fork", "-pie", "-e", "_start", "-L.", "-ll"]).arg(format!("-dynamic-linker={LOADER}"));
    cmd.args(&shape.options).args(inputs).args(["-o", output]);
    // Re-placed code at its tightest, where an overrun shows soonest.
    cmd.env("BALD_INTERNAL_REPLACE_SPACING", "0");
    if cache {
        cmd.arg("--stats");
    } else {
        cmd.env("BALD_CACHE", "0");
    }
    cmd
}

/// Link through the cache, then from scratch: the cached link's route, or
/// `None` where neither links (a program the generator got wrong).
fn link(c: &Case, shape: &Shape, inputs: &[String]) -> Result<Option<&'static str>> {
    let cached = run(&mut link_command(c, shape, inputs, "out", true), 60)?;
    let scratch = run(&mut link_command(c, shape, inputs, "scratch.bin", false), 60)?;
    match (cached.status.success(), scratch.status.success()) {
        (true, true) => Ok(Some(verdict(&cached.stderr))),
        (false, false) => Ok(None),
        (cached_ok, _) => Err(finding(format!(
            "the cached link {} and the scratch link {}: {}",
            if cached_ok { "succeeds" } else { "fails" },
            if cached_ok { "fails" } else { "succeeds" },
            String::from_utf8_lossy(if cached_ok { &scratch.stderr } else { &cached.stderr }).trim_end()
        ))),
    }
}

/// Where a debugger puts each address of `image`: source file and line.
fn lines(c: &Case, image: &str, addresses: &[u64]) -> Result<Vec<String>> {
    let mut cmd = c.cmd("llvm-addr2line");
    cmd.args(["-e", image]).args(addresses.iter().map(|address| format!("{address:#x}")));
    let output = checked(&mut cmd, 60, false)?;
    let text = String::from_utf8_lossy(&output.stdout);
    Ok(text.lines().map(|line| line.rsplit('/').next().unwrap_or(line).to_owned()).collect())
}

/// verify-output.py's verdict, without the rules a patch's section
/// headers break harmlessly. A patch lays changed thread-local data out
/// again where it has room, and leaves `.tdata`, `.tbss` and `.got` headers
/// describing their old extent and alignment: they overlap or claim more
/// alignment than the data they hold now. The loader reads none of them;
/// [`aligned`] checks what it does read.
fn verified(c: &Case, image: &str) -> Result<bool> {
    let mut verifier = c.cmd("python3");
    verifier.arg("-B").arg(root().join("scripts/verify-output.py")).arg(image);
    verifier.env("BALD_VERIFY_STRICT", "1").env("BALD_VERIFY_SKIP", "section-overlap,section-addr-align,tls");
    Ok(run(&mut verifier, 60)?.status.success())
}

/// Each thread-local array the image keeps is at the alignment its source
/// asks for, in a block the loader aligns as much.
fn aligned(image: &Image, symbols: &std::collections::HashMap<String, Symbol>, program: &Program) -> Result<()> {
    let block = image.segments.iter().find(|segment| segment.kind == PT_TLS).map_or(1, |segment| segment.align);
    for (name, align) in program.thread_locals() {
        let Some(symbol) = symbols.get(name) else { continue };
        if block < align || symbol.value % align != 0 {
            return Err(finding(format!(
                "{name} is at {:#x} of a block aligned to {block:#x}; its source asks for {align}",
                symbol.value
            )));
        }
    }
    Ok(())
}

/// As `loads_like`, with three differences a patch leaves that change
/// nothing the loader does, in the one direction each is harmless:
/// - an undefined dynamic symbol nothing binds, which the loader never
///   looks up (a full link keeps `__tls_get_addr` after relaxing the calls
///   to it away; a patch does not import it);
/// - which tables of relative relocations each has: they bind no name
///   (those are compared). A patch keeps a relative relocation in `.rela.dyn`
///   that a full link packs into `.relr.dyn`, keeps those of what a full link
///   collects, and leaves an empty table. The program calls through every
///   table it uses, so a word left unrelocated shows in its behaviour;
/// - a thread-local block larger, or more aligned, than a full link's.
fn loads_alike(patched: &Path, fresh: &Path) -> Result<()> {
    let normal = |view: Vec<String>| -> (Vec<String>, Option<(u64, u64)>) {
        let bound: Vec<String> = (view.iter().filter_map(|line| line.strip_prefix("relocation binds ")))
            .map(|name| name.split('@').next().unwrap_or(name).to_owned())
            .collect();
        let mut tls = None;
        let kept = view
            .into_iter()
            .filter(|line| {
                if let Some(rest) = line.strip_prefix("segment TLS ") {
                    let mut fields =
                        rest.split_whitespace().map(|v| u64::from_str_radix(v.trim_start_matches("0x"), 16));
                    if let (Some(Ok(size)), Some(Ok(align))) = (fields.next(), fields.next()) {
                        tls = Some((size, align));
                        return false;
                    }
                }
                if let Some(rest) = line.strip_prefix("dynamic symbol ")
                    && rest.ends_with(" undefined")
                {
                    let name = rest.split_whitespace().next().unwrap_or_default();
                    return bound.iter().any(|bound| bound == name.split('@').next().unwrap_or(name));
                }
                true
            })
            .collect();
        (kept, tls)
    };
    let ((patched, more), (fresh, fewer)) = (normal(loader_view(patched)), normal(loader_view(fresh)));
    let only = |a: &[String], b: &[String]| a.iter().filter(|line| !b.contains(line)).cloned().collect::<Vec<_>>();
    let (mut extra, mut missing) = (only(&patched, &fresh), only(&fresh, &patched));
    let relative =
        ["dynamic RELR", "dynamic RELRSZ", "dynamic RELRENT", "dynamic RELA", "dynamic RELASZ", "dynamic RELAENT"];
    extra.retain(|line| !relative.contains(&line.as_str()));
    missing.retain(|line| !relative.contains(&line.as_str()));
    let tls = match (more, fewer) {
        (Some((size, align)), Some((want_size, want_align))) => size >= want_size && align >= want_align,
        (more, fewer) => more == fewer,
    };
    if extra.is_empty() && missing.is_empty() && tls {
        return Ok(());
    }
    Err(finding(format!(
        "only the patched image has {extra:?}; only a full link has {missing:?}; thread-local blocks {more:?} and {fewer:?}"
    )))
}

/// What the program prints and how it exits; `None` for an exit by signal
/// or one that does not come within 20 seconds.
fn behaviour(c: &Case, image: &str) -> Result<(Option<i32>, Vec<u8>)> {
    match run(c.program(image).env("LD_LIBRARY_PATH", &c.dir), 20) {
        Ok(output) => Ok((output.status.code(), output.stdout)),
        Err(error) if error.root_cause().to_string() == "timed out" => Ok((None, b"(timed out)".to_vec())),
        Err(error) => Err(error),
    }
}

/// `out` against `scratch.bin`: bytes where the route keeps them, and
/// otherwise what the loader, a debugger and the program itself show.
/// False where the program fails from scratch, which tests nothing of the
/// relink.
fn compare(c: &Case, shape: &Shape, program: &Program, allow_layout: bool) -> Result<bool> {
    let (out, scratch) = (c.dir.join("out"), c.dir.join("scratch.bin"));
    let identical = fs::read(&out)? == fs::read(&scratch)?;
    // Without `--incremental`, a link leaves room to patch: never a scratch
    // link's bytes.
    let allow_layout = allow_layout || !shape.options.contains(&"--incremental");
    if !allow_layout && !identical {
        return Err(finding("byte-preserving relink differs from scratch"));
    }
    if !identical {
        let (patched, fresh) = (Image::read(&out), Image::read(&scratch));
        let (actual, expected) = (patched.symbol_records(false), fresh.symbol_records(false));
        // A patch may keep what a full link collects; never the reverse.
        let mut names: Vec<&String> = program.functions().filter(|name| expected.contains_key(*name)).collect();
        if let Some(name) = names.iter().find(|name| !actual.contains_key(**name)) {
            return Err(finding(format!("{name} is missing, which a full link keeps")));
        }
        if shape.debug && fresh.has(".debug_line") && which("llvm-addr2line").is_some() {
            names.sort();
            let want = lines(c, "scratch.bin", &names.iter().map(|name| expected[*name].value).collect::<Vec<_>>())?;
            let got = lines(c, "out", &names.iter().map(|name| actual[*name].value).collect::<Vec<_>>())?;
            for ((name, want), got) in names.iter().zip(&want).zip(&got) {
                if !want.starts_with("??") && want != got {
                    return Err(finding(format!("{name}'s source is {got}, and {want} in a full link")));
                }
            }
        }
        if shape.debug && which("llvm-dwarfdump").is_some() {
            let valid = |image: &str| -> Result<bool> {
                Ok(run(c.cmd("llvm-dwarfdump").args(["--verify", "-q", image]), 60)?.status.success())
            };
            if valid("scratch.bin")? && !valid("out")? {
                return Err(finding("llvm-dwarfdump --verify fails on the relinked image alone"));
            }
        }
        aligned(&patched, &actual, program)?;
        loads_alike(&out, &scratch)?;
        if verified(c, "scratch.bin")? && !verified(c, "out")? {
            return Err(finding("verify-output.py rejects the relinked image alone"));
        }
    }
    let (cached, expected) = (behaviour(c, "out")?, behaviour(c, "scratch.bin")?);
    if expected.0 != Some(0) {
        return Ok(false);
    }
    if cached != expected {
        return Err(finding(format!(
            "the relinked program exits {:?} printing {:?}; from scratch, {:?} printing {:?}",
            cached.0,
            String::from_utf8_lossy(&cached.1),
            expected.0,
            String::from_utf8_lossy(&expected.1)
        )));
    }
    Ok(true)
}

fn check(c: &Case, shape: &Shape, program: &Program, allow_layout: bool) -> Result<bool> {
    // The test-support ELF reader uses assertions for malformed images.
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| compare(c, shape, program, allow_layout)))
        .map_err(|_| finding("invalid linked ELF image"))?
}

/// `error` with the step it came at. A finding's step goes on a line of its
/// own: the campaign tells findings apart by their first line, which then
/// says what went wrong whatever edits led there.
fn at_step(error: anyhow::Error, route: &str, batch: &[&str]) -> anyhow::Error {
    if is_finding(&error) {
        finding(format!("{error:#}\n  at {route} after {batch:?}"))
    } else {
        error.context(format!("{route} after {batch:?}"))
    }
}

fn provider(c: &Case) -> Result<()> {
    c.write("lib.c", LIBRARY)?;
    let mut library = c.cmd("cc");
    checked(
        library.args(["-O1", "-fPIC", "-shared", "-nostdlib", "-o", "libl.so", "lib.c", "-Wl,-soname,libl.so"]),
        60,
        false,
    )?;
    Ok(())
}

fn case(c: &Case, rng: &mut Rng, clang: bool, cycles: &mut Tally, performed: &mut Tally) -> Result<()> {
    provider(c)?;
    let mut program = Program::generate(rng);
    let shape = Shape::draw(rng, clang);
    let mut sources = BTreeMap::new();
    let mut inputs = build(c, &shape, &program, (&mut sources, 0))?;
    let mut tally = Tally::from([("null", 0), ("patch", 0), ("replace", 0), ("full", 0)]);
    let Some(route) = link(c, &shape, &inputs)? else {
        c.skip();
        return Ok(());
    };
    *tally.entry(route).or_default() += 1;
    let mut replaced = retains_layout(route, false);
    if !check(c, &shape, &program, replaced)? {
        c.skip();
        return Ok(());
    }
    let output = c.dir.join("out");
    let mut edits = Vec::new();
    // How long the last cached link took: an interruption lands within it.
    let mut last = Duration::from_millis(20);
    for step in 1..=rng.int(5, 13) {
        let batch: Vec<&str> = (0..rng.choice(&[1, 1, 2])).map(|_| program.edit(rng)).collect();
        edits.extend(batch.iter().copied());
        if batch.iter().all(|edit| *edit == "skip") {
            continue;
        }
        inputs = build(c, &shape, &program, (&mut sources, step))?;
        // A build interrupted mid-link leaves the output and cache for the
        // next link, which must still agree with scratch.
        if rng.chance(0.2) {
            let before = fs::read(&output)?;
            let killed = interrupt(&mut link_command(c, &shape, &inputs, "out", true), last.mul_f64(rng.random()))?;
            *tally.entry(if killed { "interrupted" } else { "uninterrupted" }).or_default() += 1;
            replaced |= fs::read(&output).ok().as_ref() != Some(&before);
        }
        let previous = fs::read(&output).unwrap_or_default();
        let started = Instant::now();
        let Some(route) = link(c, &shape, &inputs).map_err(|error| at_step(error, "relink", &batch))? else {
            break;
        };
        last = started.elapsed();
        *tally.entry(route).or_default() += 1;
        if route == "null" && !previous.is_empty() && previous != fs::read(&output)? {
            return Err(finding(format!("null link changed bytes after {batch:?}")));
        }
        replaced = retains_layout(route, replaced);
        if !check(c, &shape, &program, replaced).map_err(|error| at_step(error, route, &batch))? {
            break;
        }
    }
    let manifest = json!({
        "compiler": shape.compiler, "flags": shape.flags, "options": shape.options,
        "archived": shape.archived, "thin": shape.thin, "edits": edits, "verdicts": tally,
        "coverage": shape.coverage(),
    });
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
    if !Path::new(LOADER).exists() {
        println!("skipping incremental dynamic fuzzing: no x86-64 dynamic loader");
        return;
    }
    let clang = which("clang").is_some();
    let mut cycles = Tally::new();
    let mut performed = Tally::new();
    semantic_native("incremental dynamic", &["cc", "ar", "readelf", "python3"], |c, rng| {
        case(c, rng, clang, &mut cycles, &mut performed)
    });
    if !cycles.is_empty() {
        performed.remove("skip");
        let relinks: usize = ["null", "patch", "replace", "full"].iter().filter_map(|r| cycles.get(r)).sum();
        println!("{relinks} relinks {cycles:?}, edits {performed:?}");
    }
}

#[test]
fn only_a_full_link_ends_a_replaced_layout() {
    let routes = ["patch", "replace", "null", "patch", "full", "null", "replace", "full"];
    let mut replaced = false;
    let history = routes.map(|route| {
        replaced = retains_layout(verdict(format!("bald: {route}-link: 0.1 ms").as_bytes()), replaced);
        replaced
    });
    assert_eq!(history, [false, true, true, true, false, false, true, false]);
}
