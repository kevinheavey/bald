//! Compare the runtime behavior and allocated section layouts of PIEs linked
//! with SECTIONS scripts that place linker-generated sections.
use anyhow::{Context, Result, bail, ensure};
use bald_test_support_fuzz::{Rng, checked, reference_gnu_ld, root, run, symlink, which};
use bald_test_support_fuzz_jobs::nothing_checked;
use bald_test_support_lld::{Flavor, reference_lld_path};
use serde_json::json;
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    path::{Path, PathBuf},
    process::{Command, ExitCode},
    time::Instant,
};

const PROGRAM: &str = r#"
#include <cstdio>
#include <stdexcept>
extern int shared_value;
extern "C" int shared_get(void);
static int constructed;
__attribute__((constructor)) static void construct(void) { constructed = 7; }
thread_local int tls_value = 5;
__attribute__((noinline)) static int thrower(int depth) {
    if (depth == 0) throw std::runtime_error("deep");
    return thrower(depth - 1) + 1;
}
int main() {
    int caught = 0;
    try { thrower(3); } catch (const std::exception &) { caught = 1; }
    tls_value += shared_get();
    std::printf("%d %d %d %d\n", caught, constructed, shared_value, tls_value);
    return caught && constructed == 7 && shared_value == 11 ? 0 : 1;
}
"#;
const LIBRARY: &str = "int shared_value = 11; int shared_get(void) { return shared_value + 1; }\n";
const EXPECTED: &[u8] = b"1 7 11 17\n";
// Members of each group share permissions. Keep a page boundary between groups.
const GROUPS: &[&[&str]] = &[
    &[
        ".interp",
        ".note.gnu.build-id",
        ".note.gnu.property",
        ".hash",
        ".gnu.hash",
        ".dynsym",
        ".dynstr",
        ".gnu.version",
        ".gnu.version_r",
        ".rela.dyn",
        ".rela.plt",
    ],
    &[".init", ".plt", ".plt.got", ".plt.sec", ".text", ".fini"],
    &[".rodata", ".eh_frame_hdr", ".eh_frame", ".gcc_except_table"],
    &[".tdata", ".tbss", ".init_array", ".fini_array", ".data.rel.ro", ".dynamic", ".got", ".got.plt", ".data", ".bss"],
];
fn pattern(name: &str) -> Option<&'static str> {
    Some(match name {
        ".text" => "*(.text .text.*)",
        ".rodata" => "*(.rodata .rodata.*)",
        ".data" => "*(.data .data.*)",
        ".bss" => "*(.bss .bss.*) *(COMMON)",
        ".tdata" => "*(.tdata .tdata.*)",
        ".tbss" => "*(.tbss .tbss.*)",
        ".data.rel.ro" => "*(.data.rel.ro .data.rel.ro.*)",
        ".init_array" => "KEEP(*(SORT_BY_INIT_PRIORITY(.init_array.*))) KEEP(*(.init_array))",
        ".fini_array" => "KEEP(*(SORT_BY_INIT_PRIORITY(.fini_array.*))) KEEP(*(.fini_array))",
        ".gcc_except_table" => "*(.gcc_except_table .gcc_except_table.*)",
        ".init" => "*(.init)",
        ".fini" => "*(.fini)",
        _ => return None,
    })
}

type Coverage = BTreeSet<String>;
fn body(name: &str, rng: &mut Rng, coverage: &mut Coverage) -> String {
    // Sections needed by the program must keep a pattern.
    let forms = ["pattern", "pattern", "symbol", "empty", "empty", "dot", "keep"];
    let required = pattern(name);
    let form = rng.choice(if required.is_some() { &forms[..3] } else { &forms });
    coverage.insert(format!("body:{form}"));
    let default = format!("*({name})");
    let pattern = required.unwrap_or(&default);
    match form {
        "symbol" => format!("{{ fz_{} = .; {pattern} }}", name.trim_matches('.').replace('.', "_")),
        "empty" => "{}".into(),
        "dot" => "{ . = . ; }".into(),
        "keep" => format!("{{ KEEP({pattern}) }}"),
        _ => format!("{{ {pattern} }}"),
    }
}

fn script(rng: &mut Rng, coverage: &mut Coverage) -> String {
    let mut out = String::from("SECTIONS\n{\n  . = SEGMENT_START(\"text-segment\", 0) + SIZEOF_HEADERS;\n");
    for (i, group) in GROUPS.iter().enumerate() {
        if i > 0 {
            out += "  . = ALIGN(CONSTANT(MAXPAGESIZE)) + (. & (CONSTANT(MAXPAGESIZE) - 1));\n";
        }
        let mut names: Vec<_> = group.iter().copied().filter(|n| pattern(n).is_some() || rng.chance(0.6)).collect();
        if rng.chance(0.4) {
            rng.shuffle(&mut names);
            coverage.insert("shuffled".into());
        }
        for name in names {
            if rng.chance(0.15) {
                out += &format!("  . = ALIGN({});\n", rng.choice(&[16, 64, 256, 4096]));
                coverage.insert("dot-align".into());
            }
            out += &format!("  {name}");
            if rng.chance(0.15) {
                out += &format!(" ALIGN({})", rng.choice(&[8, 32, 128]));
                coverage.insert("output-align".into());
            }
            out += &format!(" : {}\n", body(name, rng, coverage));
        }
    }
    out += "  /DISCARD/ : { *(.note.GNU-stack) *(.gnu_debuglink) }\n}\n";
    out
}

#[derive(Clone)]
struct Section {
    addr: u64,
    size: u64,
    kind: String,
    flags: String,
}
type Sections = BTreeMap<String, Section>;
fn sections(image: &Path) -> Result<Sections> {
    let data = checked(Command::new("readelf").arg("-SW").arg(image), 60, false)?;
    let mut sections = Sections::new();
    for line in std::str::from_utf8(&data.stdout)?.lines() {
        let Some((_, details)) = line.trim_start().strip_prefix('[').and_then(|s| s.split_once(']')) else {
            continue;
        };
        let fields: Vec<_> = details.split_whitespace().collect();
        let [name, kind, addr, _, size, _, flags, ..] = fields.as_slice() else {
            continue;
        };
        if name.starts_with('.') && flags.contains('A') {
            sections.insert(
                name.to_string(),
                Section {
                    addr: u64::from_str_radix(addr, 16)?,
                    size: u64::from_str_radix(size, 16)?,
                    kind: kind.to_string(),
                    flags: flags.to_string(),
                },
            );
        }
    }
    ensure!(!sections.is_empty(), "no allocated sections in {}", image.display());
    Ok(sections)
}

type Difference = (&'static str, String);
fn common<'a>(a: &'a Sections, b: &Sections) -> Vec<&'a String> {
    let mut names: Vec<_> = a.keys().filter(|n| b.contains_key(*n)).collect();
    names.sort_by_key(|n| a[*n].addr);
    names
}

fn differences(a: &Sections, b: &Sections) -> Vec<Difference> {
    let mut diff = vec![];
    for (table, other, kind) in [(a, b, "missing"), (b, a, "extra")] {
        for name in table.keys().filter(|n| !other.contains_key(*n)) {
            diff.push((kind, name.clone()));
        }
    }
    let names = common(a, b);
    // Report only the first displaced section. A single orphan can shift all others.
    if let Some((name, _)) = names.iter().copied().zip(common(b, a)).find(|(x, y)| x != y) {
        diff.push(("order", name.clone()));
    }
    for &name in &names {
        let x = &a[name];
        let y = &b[name];
        for (kind, changed) in [("size", x.size != y.size), ("type", x.kind != y.kind), ("flags", x.flags != y.flags)] {
            if changed {
                diff.push((kind, name.clone()));
            }
        }
    }
    if diff.is_empty()
        && let Some(n) = names.into_iter().find(|n| a[*n].addr != b[*n].addr)
    {
        diff.push(("addr", n.clone()));
    }
    diff
}

fn link_key(message: &str) -> String {
    let text = message.trim();
    let line = text
        .lines()
        .find(|l| l.contains("error") || l.contains("verify-output"))
        .or_else(|| text.lines().next_back())
        .unwrap_or("link failed");
    line.split_whitespace()
        .filter(|w| !w.contains('/') && !w.starts_with("0x"))
        .collect::<Vec<_>>()
        .join(" ")
        .chars()
        .take(120)
        .map(|c| if c.is_ascii_digit() { '#' } else { c })
        .collect()
}

fn link(case: &Path, mode: &str, linker: &Path, candidate: bool) -> Result<Result<PathBuf, String>> {
    let work = case.parent().unwrap();
    let suffix = format!("{}-{mode}", if candidate { "bald" } else { "ref" });
    let dir = case.join(format!("driver-{suffix}"));
    fs::create_dir(&dir)?;
    // Bald run as plain `ld` follows LLD: GNU mode needs the `ld.bfd` name.
    let name = if mode == "lld" { "ld.lld" } else { "ld.bfd" };
    symlink(linker, &dir.join(name))?;
    let image = case.join(format!("out-{suffix}"));
    let mut cmd = Command::new("g++");
    cmd.arg(if mode == "lld" { "-fuse-ld=lld" } else { "-fuse-ld=bfd" });
    cmd.current_dir(case)
        .arg(format!("-B{}/", dir.display()))
        .args(["-pie", "-Wl,--eh-frame-hdr", "-T", "fuzz.lds"])
        .arg(work.join("main.o"))
        .arg("-L")
        .arg(work)
        .arg("-lfzshared")
        .arg(format!("-Wl,-rpath,{}", work.display()))
        .arg("-o")
        .arg(&image)
        .env("BALD_CACHE", "0");
    if candidate {
        cmd.env("BALD_INTERNAL_VERIFY_OUTPUT", root().join("scripts/verify-output.py"));
    }
    let result = match run(&mut cmd, 60) {
        Ok(r) => r,
        Err(err) if format!("{err:#}").contains("timed out") => return Ok(Err("timeout".into())),
        Err(err) => return Err(err),
    };
    if result.status.success() { Ok(Ok(image)) } else { Ok(Err(link_key(&String::from_utf8_lossy(&result.stderr)))) }
}
fn execute(image: &Path) -> Option<String> {
    match run(Command::new(image).current_dir(image.parent().unwrap()), 10) {
        Ok(out) if out.status.success() && out.stdout == EXPECTED => None,
        Ok(out) => Some(format!("status {}", out.status.code().unwrap_or(-1))),
        Err(e) => Some(e.to_string()),
    }
}
fn compare(case: &Path, mode: &str, reference: &Path, bald: &Path, coverage: &mut Coverage) -> Result<Vec<Difference>> {
    let mut diff = vec![];
    let Ok(image) = link(case, mode, reference, false)? else {
        coverage.insert(format!("skip:{mode}"));
        return Ok(diff);
    };
    if execute(&image).is_some() {
        coverage.insert(format!("skip:{mode}"));
        return Ok(diff);
    }
    match link(case, mode, bald, true)? {
        Err(key) => diff.push(("link", key)),
        Ok(got) => {
            if let Some(status) = execute(&got) {
                diff.push(("run", status));
            }
            let reference = sections(&image)?;
            match sections(&got) {
                Ok(table) => diff.extend(differences(&reference, &table).into_iter().take(3)),
                Err(_) => diff.push(("link", "unreadable image".into())),
            }
        }
    }
    Ok(diff)
}

#[derive(Default)]
struct Findings {
    // Keep the smallest script for each signature. The same directory can stand
    // for several signatures, so discard it only after its last reference goes.
    best: BTreeMap<String, (u64, usize, PathBuf)>,
}
impl Findings {
    fn record(&mut self, case: &Path, seed: u64, size: usize, keys: Vec<String>) -> Result<()> {
        let mut replaced = BTreeSet::new();
        let target = case.parent().unwrap().join("findings").join(format!("{seed:016x}"));
        let mut keep = false;
        for key in keys {
            if self.best.get(&key).is_some_and(|(_, old, _)| *old <= size) {
                continue;
            }
            if let Some((_, _, old)) = self.best.insert(key, (seed, size, target.clone())) {
                replaced.insert(old);
            }
            keep = true;
        }
        if keep {
            fs::rename(case, &target)?;
            for old in replaced {
                if !self.best.values().any(|(_, _, path)| *path == old) {
                    fs::remove_dir_all(old)?;
                }
            }
        } else {
            fs::remove_dir_all(case)?;
        }
        Ok(())
    }
}
fn main() -> Result<ExitCode> {
    let mut bald = root().join("target/ci-test/bald");
    let mut gnu = reference_gnu_ld();
    let mut lld = None;
    let mut args = env::args().skip(1);
    let mut positional = vec![];
    while let Some(flag) = args.next() {
        let mut path = || -> Result<PathBuf> { Ok(std::path::absolute(args.next().context("expected linker path")?)?) };
        match flag.as_str() {
            "--bald" => bald = path()?,
            // A bare name, such as `ld`, is looked up on the search path.
            "--gnu-ld" => {
                let named = args.next().context("expected linker path")?;
                gnu = Some(if Path::new(&named).components().count() == 1 {
                    which(&named).with_context(|| format!("cannot find {named}"))?
                } else {
                    std::path::absolute(named)?
                })
            }
            "--lld" => lld = Some(path()?),
            "--help" | "-h" => {
                println!("fuzz-script-synthetic [seconds] [seed] [--bald PATH] [--gnu-ld PATH] [--lld PATH]");
                return Ok(ExitCode::SUCCESS);
            }
            s if s.starts_with('-') => bail!("unknown option {s}"),
            _ => positional.push(flag),
        }
    }
    ensure!(positional.len() <= 2, "expected [seconds] [seed]");
    let budget = positional.first().map(|s| s.parse::<f64>()).transpose()?.unwrap_or(60.0);
    ensure!(budget.is_finite() && budget >= 0.0, "invalid budget");
    let seed = positional.get(1).map(|s| s.parse()).transpose()?.unwrap_or(0);
    for tool in ["gcc", "g++", "readelf"] {
        if which(tool).is_none() {
            nothing_checked(format!("{tool} not found"));
        }
    }
    ensure!(bald.is_file(), "{} missing: build bald with test-hooks first", bald.display());
    let mut linkers = vec![("gnu", gnu.context("missing GNU ld")?)];
    let lld = lld.unwrap_or_else(|| reference_lld_path(Flavor::LdLld));
    if let Some(path) = lld.is_file().then_some(lld).or_else(|| which("ld.lld")) {
        linkers.push(("lld", path));
    }

    let work = tempfile::Builder::new().prefix("fuzz-script-synthetic-").rand_bytes(8).tempdir()?.keep();
    fs::create_dir(work.join("findings"))?;
    fs::write(work.join("main.cc"), PROGRAM)?;
    fs::write(work.join("lib.c"), LIBRARY)?;
    checked(
        Command::new("gcc").current_dir(&work).args(["-shared", "-fPIC", "lib.c", "-o", "libfzshared.so"]),
        60,
        false,
    )?;
    checked(Command::new("g++").current_dir(&work).args(["-fPIE", "-O1", "-c", "main.cc", "-o", "main.o"]), 60, false)?;
    let mut rng = Rng::new(seed);
    let start = Instant::now();
    let mut cases = 0;
    let mut coverage = Coverage::new();
    let mut findings = Findings::default();
    while cases == 0 || start.elapsed().as_secs_f64() < budget {
        let case_seed = rng.bits(64);
        let case = work.join(format!("case-{cases:06}"));
        fs::create_dir(&case)?;
        let script = script(&mut Rng::new(case_seed), &mut coverage);
        fs::write(case.join("fuzz.lds"), &script)?;
        let mut keys = vec![];
        for (mode, reference) in &linkers {
            for (kind, value) in compare(&case, mode, reference, &bald, &mut coverage)? {
                keys.push(format!("{mode} | {kind} | {value}"));
            }
        }
        findings.record(&case, case_seed, script.len(), keys)?;
        cases += 1;
    }
    let summary: BTreeMap<_, _> = findings
        .best
        .iter()
        .map(|(key, (s, _, path))| (key, json!({"seed":format!("{s:016x}"),"case":path})))
        .collect();
    fs::write(work.join("findings.json"), serde_json::to_vec_pretty(&summary)?)?;
    println!("{cases} cases, {} distinct findings; coverage: {coverage:?}", summary.len());
    println!("work directory: {}", work.display());
    for key in summary.keys() {
        println!("  {key}");
    }
    Ok(ExitCode::from(u8::from(!summary.is_empty())))
}

#[test]
fn script_replay() {
    use sha2::{Digest, Sha256};
    let mut hash = Sha256::new();
    for seed in 0..30 {
        hash.update(script(&mut Rng::new(seed), &mut Coverage::new()));
    }
    let digest: Vec<_> = hash.finalize().iter().map(|b| format!("{b:02x}")).collect();
    assert_eq!(digest.concat(), "efe834652483cf37c02c104b36663e224d2e30db0a021ab52d601ebb697aa63f");
}
#[test]
fn layout_priority() {
    let section = Section { addr: 0, size: 10, kind: "PROGBITS".into(), flags: "A".into() };
    let a = Sections::from([(".a".into(), section.clone()), (".b".into(), Section { addr: 10, ..section })]);
    let mut b = a.clone();
    b.get_mut(".a").unwrap().addr = 4;
    assert_eq!(differences(&a, &b), [("addr", ".a".into())]);
    b.get_mut(".b").unwrap().size = 11;
    assert_eq!(differences(&a, &b), [("size", ".b".into())]);
    b.get_mut(".b").unwrap().addr = 0;
    assert_eq!(differences(&a, &b), [("order", ".a".into()), ("size", ".b".into())]);
}
