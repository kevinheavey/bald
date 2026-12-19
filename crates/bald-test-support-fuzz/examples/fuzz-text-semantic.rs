//! Compare valid version scripts and nested input scripts under GNU and LLD.
mod options_shared;
use anyhow::{Result, ensure};
use bald_test_support_fuzz::{Case, FREESTANDING, RUNTIME_C, Rng, checked, ensure_candidate, finding, run, semantic};
use options_shared::{check_programs, fixtures, loader, symbols};
use serde_json::json;
use std::{collections::BTreeSet, fs, path::Path};

type Patterns = &'static [&'static str];
const CASES: &[(&str, Patterns, Patterns)] = &[
    ("", &["api_alpha", "api_beta"], &["*"]),
    ("V1", &["\"api_alpha\"", "\"helper_one\""], &["*"]),
    ("V1", &["api_*"], &["*"]),
    ("V1", &["api_[ab]*", "helper_one"], &["*"]),
    ("V1", &["api_?????", "helper_?ne"], &["*"]),
    ("V1", &["api_*"], &["api_gamma", "helper_*", "*"]),
    ("V1", &["api_alpha", "helper_*"], &["api_*", "*"]),
    ("V1", &["api_*"], &["api_a*", "*"]),
    ("V1", &["api_a*"], &["api_*", "*"]),
    ("V1", &["api_?????"], &["api_*", "*"]),
    ("V1", &["api_[ab]*"], &["api_a*", "*"]),
    ("V1", &["api_a*"], &["api_[ab]*", "*"]),
    ("V1", &["helper_???"], &["helper_*", "*"]),
];
const MULTI: &[(Patterns, Patterns)] = &[
    (&["api_*"], &["api_a*"]),
    (&["api_a*"], &["api_*"]),
    (&["helper_*"], &["helper_???"]),
    (&["api_[ab]*"], &["api_*"]),
    (&["api_alpha", "helper_one"], &["api_beta", "api_gamma", "helper_two"]),
];
const POOL: Patterns = &[
    "api_alpha",
    "api_beta",
    "api_gamma",
    "helper_one",
    "helper_two",
    "private_hidden",
    "*",
    "api_*",
    "helper_*",
    "private_*",
    "*_one",
    "*a*",
    "api_?????",
    "helper_?ne",
    "private_??????",
    "api_[ab]*",
    "api_[a-c]*",
    "api_[!g]*",
    "api_[^g]*",
    "helper_[ot]*",
    "[ahp]*",
];
const EXPORTS: [(&str, u32); 6] = [
    ("api_alpha", 3),
    ("api_beta", 5),
    ("api_gamma", 7),
    ("helper_one", 11),
    ("helper_two", 13),
    ("private_hidden", 17),
];

fn formats(arch: &str) -> (&'static str, &'static str, &'static str, &'static str) {
    match arch {
        "x86_64" => ("elf_x86_64", "elf64-x86-64", "i386:x86-64", "/lib64/ld-linux-x86-64.so.2"),
        "aarch64" => ("aarch64linux", "elf64-littleaarch64", "aarch64", "/lib/ld-linux-aarch64.so.1"),
        "riscv64" => ("elf64lriscv", "elf64-littleriscv", "riscv", "/lib/ld-linux-riscv64-lp64d.so.1"),
        "loongarch64" => ("elf64loongarch", "elf64-loongarch", "loongarch", "/lib64/ld-linux-loongarch-lp64d.so.1"),
        "ppc64le" => ("elf64lppc", "elf64-powerpcle", "powerpc:common64", "/lib64/ld64.so.2"),
        _ => unreachable!(),
    }
}

fn build(c: &Case) -> Result<()> {
    let assemble = |file: &str, names: &[(&str, u32)]| -> Result<()> {
        let mut source = ".text\n".to_owned();
        for &(name, value) in names {
            let body = c.target.asm_return(value);
            source +=
                &format!(".p2align 2\n.globl {name}\n.type {name}, @function\n{name}:\n{body}.size {name}, .-{name}\n");
        }
        source += ".section .note.GNU-stack,\"\",@progbits\n";
        c.write(format!("{file}.s"), source)?;
        let mut cmd = c.cmd(c.target.cc());
        if file == "exports" {
            cmd.arg("-fPIC");
        }
        checked(cmd.args(["-c", "-o", &format!("{file}.o"), &format!("{file}.s")]), 10, false)?;
        Ok(())
    };
    assemble("exports", &EXPORTS)?;
    loader(c, include_str!("options_shared/text-semantic-loader.c"))?;
    c.write("main.c",format!("{RUNTIME_C}unsigned provider_one(void), provider_two(void);\nu64 compute(void) {{ return provider_one() + provider_two(); }}\n"))?;
    checked(
        c.cmd(c.target.cc()).arg("-O1").args(FREESTANDING).args(["-fno-pic", "-c", "-o", "main.o", "main.c"]),
        10,
        false,
    )?;
    assemble("one", &[("provider_one", 19)])?;
    assemble("two", &[("provider_two", 23)])?;
    assemble("optional", &[("optional_fn", 71)])?;
    checked(c.cmd(c.target.ar()).args(["rcs", "libproviders.a", "one.o", "two.o"]), 10, false)?;
    checked(c.cmd(c.target.ar()).args(["rcs", "libone.a", "one.o"]), 10, false)?;
    for (name, obj) in [("libused.so", "two.o"), ("liboptional.so", "optional.o")] {
        checked(
            c.cmd(c.target.gnu_ld()).args(["-shared", "-soname", name, "--build-id=none", "-o", name, obj]),
            10,
            false,
        )?;
    }
    Ok(())
}

fn node(rng: &mut Rng, name: &str, globals: &[&str], locals: &[&str]) -> String {
    let mut text = String::new();
    if rng.chance(0.5) {
        text += "/* generated node */\n";
    }
    if !name.is_empty() {
        text += name;
        text += " ";
    }
    text += "{\n";
    for (label, set) in [("global", globals), ("local", locals)] {
        if set.is_empty() {
            continue;
        }
        let mut patterns = set.to_vec();
        rng.shuffle(&mut patterns);
        text += &format!("  {label}: ");
        for (i, pattern) in patterns.iter().enumerate() {
            if i > 0 && rng.chance(0.35) {
                text += " /* between patterns */ ";
            }
            text += pattern;
            text += "; ";
        }
        text += "\n";
    }
    text += if name == "V2" { "} V1;\n" } else { "};\n" };
    text
}

fn version_script(rng: &mut Rng) -> (String, usize) {
    if rng.chance(0.5) {
        let count = rng.choice(&[1, 1, 2, 2, 2]);
        let mut available = POOL.to_vec();
        rng.shuffle(&mut available);
        let mut script = String::new();
        for i in 0..count {
            let globals: Vec<_> = (0..rng.int(1, 4)).map(|_| available.pop().unwrap()).collect();
            let mut locals: Vec<_> = (0..rng.int(0, 3)).map(|_| available.pop().unwrap()).collect();
            if i + 1 == count && rng.chance(0.7) && available.contains(&"*") {
                locals.push("*");
            }
            script += &node(rng, if i == 0 { "V1" } else { "V2" }, &globals, &locals);
        }
        return (script, count);
    }
    let (name, globals, locals) = rng.choice(CASES);
    let first = node(rng, name, globals, locals);
    if !name.is_empty() && rng.chance(0.55) {
        let (a, b) = rng.choice(MULTI);
        (node(rng, "V1", a, &[]) + &node(rng, "V2", b, &["*"]), 2)
    } else {
        (first, usize::from(!name.is_empty()))
    }
}

fn readelf(c: &Case, file: &str, option: &str, bald: bool) -> Result<String> {
    let out = checked(c.cmd(c.target.tool("readelf")).env("LC_ALL", "C").args([option, "--wide", file]), 10, bald)?;
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

fn version(c: &Case, rng: &mut Rng, fixtures: &Path) -> Result<()> {
    let (script, n) = version_script(rng);
    c.write("versions.map", script)?;
    c.write("manifest.json", json!({"coverage":{"version":true,"inherited":n==2,"anonymous":n==0}}).to_string())?;
    let expected: BTreeSet<_> = (1..=n).map(|i| format!("V{i}")).collect();
    let inspect = |file: &str, bald: bool| -> Result<_> {
        let mut cmd = c.cmd(c.linker(bald)?);
        if bald {
            cmd.arg("--no-fork");
        }
        checked(
            cmd.args([
                "-m",
                formats(c.target.name).0,
                "-shared",
                "-soname",
                "libcase.so",
                "--build-id=none",
                "-o",
                file,
            ])
            .arg(fixtures.join("exports.o"))
            .arg("--version-script=versions.map"),
            10,
            bald,
        )?;
        let mut exported = symbols(c, file, true, bald)?;
        exported.retain(|name, _| EXPORTS.iter().any(|(s, _)| s == name));
        let mut versions = BTreeSet::new();
        if n > 0 {
            for line in readelf(c, file, "--version-info", bald)?.lines() {
                if let Some((_, name)) = line.split_once("Name: ")
                    && let Some(version) = name.split_whitespace().next()
                    && expected.contains(version)
                {
                    versions.insert(version.to_owned());
                }
            }
        }
        Ok((exported, versions))
    };
    let want = inspect("gnu.so", false)?;
    ensure!(c.mode != "gnu" || want.1 == expected, "GNU version names {:?}, expected {expected:?}", want.1);
    let got = inspect("bald.so", true)?;
    ensure_candidate(want == got, format!("reference exports and versions {want:?}, Bald {got:?}"))?;
    let load = |file: &str| run(c.program(fixtures.join("loader")).arg(c.dir.join(file)), 10);
    let reference = load("gnu.so")?;
    ensure!(matches!(reference.status.code(), Some(0..=99)), "DSO oracle failed for reference: {reference:?}");
    let candidate = load("bald.so").map_err(finding)?;
    ensure_candidate(
        reference.status == candidate.status,
        format!("DSO execution mismatch: reference {reference:?}, Bald {candidate:?}"),
    )
}

fn leaf(shape: usize, format: &str, arch: &str) -> String {
    match shape {
        0 => "INPUT(main.o)\nGROUP(libproviders.a)\n".into(),
        1 => format!("OUTPUT_FORMAT({format})\nINPUT(main.o libproviders.a)\n"),
        2 => format!("OUTPUT_ARCH({arch})\nGROUP(main.o AS_NEEDED(libproviders.a))\n"),
        3 => "INPUT(main.o)\nGROUP(-lproviders)\n".into(),
        4 => "/* archive group */\nGROUP ( main.o libproviders.a )\n".into(),
        5 => "/* group rescan: archive deliberately precedes its user */\nGROUP(libproviders.a main.o)\n".into(),
        6 => "GROUP(libproviders.a main.o libproviders.a)\n".into(),
        7 => "INPUT(main.o libone.a AS_NEEDED(libused.so liboptional.so))\n".into(),
        8 => "INPUT(main.o libone.a libused.so AS_NEEDED(liboptional.so))\n".into(),
        9 => "GROUP(main.o libone.a AS_NEEDED(liboptional.so) libused.so)\n".into(),
        10 => "INPUT(main.o libone.a libused.so liboptional.so)\n".into(),
        11 => "GROUP(\"main object.o\" \"lib providers.a\")\n".into(),
        12 => format!("OUTPUT_FORMAT(\"{format}\")\nINPUT(\"main object.o\") GROUP(\"lib providers.a\")\n"),
        _ => unreachable!(),
    }
}

fn input(c: &Case, rng: &mut Rng, fixtures: &Path) -> Result<()> {
    let (emu, format, arch, interpreter) = formats(c.target.name);
    let parts = rng.chance(0.4);
    let dir = if parts { c.dir.join("parts") } else { c.dir.clone() };
    fs::create_dir_all(&dir)?;
    let shape = rng.below(13);
    let dynamic = (7..=10).contains(&shape);
    let depth = if rng.chance(0.65) { rng.int(0, 6) } else { 0 };
    c.write("manifest.json",json!({"shape":shape,"depth":depth,"coverage":{"input":true,"nested":depth>0,"dynamic":dynamic,"parts":parts,"quoted":shape>=11}}).to_string())?;
    let mut current = "leaf.ld".to_owned();
    c.write(dir.join(&current), leaf(shape, format, arch))?;
    for i in 0..depth {
        let directive = rng.choice(&["INPUT", "GROUP"]);
        let parent = format!("nested-{i}.ld");
        c.write(dir.join(&parent), format!("/* nesting {i} */\n{directive}({current})\n"))?;
        current = parent;
    }
    let prefix = if parts { "parts/" } else { "" };
    c.write("top.ld", format!("INPUT({prefix}{current})\n"))?;
    let files: &[(&str, &str)] = if dynamic {
        &[
            ("main.o", "main.o"),
            ("libone.a", "libone.a"),
            ("libused.so", "libused.so"),
            ("liboptional.so", "liboptional.so"),
        ]
    } else if shape >= 11 {
        &[("main.o", "main object.o"), ("libproviders.a", "lib providers.a")]
    } else {
        &[("main.o", "main.o"), ("libproviders.a", "libproviders.a")]
    };
    for (from, to) in files {
        fs::copy(fixtures.join(from), dir.join(to))?;
    }
    let link = |name: &str, bald: bool| -> Result<BTreeSet<String>> {
        let mut cmd = c.cmd(c.linker(bald)?);
        if bald {
            cmd.arg("--no-fork");
        }
        if dynamic {
            cmd.args(["--dynamic-linker", interpreter, "-rpath"]).arg(&dir).args(["-z", "now"]);
        }
        checked(
            cmd.args(["-m", emu, "-o", "program", "-e", "_start", "--build-id=none", "-L.", "-Lparts", "top.ld"]),
            10,
            bald,
        )?;
        fs::rename(c.dir.join("program"), c.dir.join(name))?;
        let mut needed = BTreeSet::new();
        if dynamic {
            for line in readelf(c, name, "--dynamic", bald)?.lines().filter(|line| line.contains("(NEEDED)")) {
                for lib in ["libused.so", "liboptional.so"] {
                    if line.contains(&format!("[{lib}]")) {
                        needed.insert(lib.to_owned());
                    }
                }
            }
        }
        Ok(needed)
    };
    let expected = link("gnu-program", false)?;
    if dynamic && c.mode == "gnu" {
        let mut wanted = BTreeSet::from(["libused.so".to_owned()]);
        if shape == 10 {
            wanted.insert("liboptional.so".to_owned());
        }
        ensure!(wanted == expected, "GNU needed {expected:?}, expected {wanted:?}");
    }
    let actual = link("bald-program", true)?;
    ensure_candidate(actual == expected, format!("needed {actual:?}, reference {expected:?}"))?;
    check_programs(c, "gnu-program", "bald-program", Some(42))
}

fn case(c: &Case, rng: &mut Rng) -> Result<()> {
    let fixtures = fixtures(c, build)?;
    if c.index.is_multiple_of(2) { version(c, rng, &fixtures) } else { input(c, rng, &fixtures) }
}

fn main() {
    semantic("semantic text", &["nm", "readelf"], case);
}

#[test]
fn version_script_replay() {
    for (seed, script, n) in [
        (0, "V1 {\n  global: api_[ab]*; \n};\nV2 {\n  global: api_*; \n  local: *; \n} V1;\n", 2),
        (1, "V1 {\n  global: api_[ab]*; helper_one; helper_*; \n  local: *; \n};\n", 1),
        (2, "/* generated node */\n{\n  global: api_alpha; api_beta; \n  local: *; \n};\n", 0),
    ] {
        assert_eq!(version_script(&mut Rng::new(seed)), (script.into(), n));
    }
}
