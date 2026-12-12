//! Model a firmware image in flash and RAM. Compare section locations, segment
//! physical addresses, script symbols and the complete flat image with GNU ld.
use anyhow::{Context, Result, ensure};
use bald_test_support_fuzz::{Case, Rng, checked, finding, semantic_native, which};
use std::{fmt::Write as _, fs, path::Path};

fn generate(c: &Case, r: &mut Rng) -> Result<()> {
    let mut src = String::from("typedef unsigned long u64;\n");
    let mut chunks = Vec::new();
    for i in 0..r.int(2, 5) {
        let align = r.choice(&[4, 4, 8, 16, 64]);
        let n = r.int(1, 4);
        let values = (0..n).map(|_| r.int(1, 999).to_string()).collect::<Vec<_>>().join(", ");
        chunks.push(r.chance(0.5));
        writeln!(
            src,
            "__attribute__((section(\".fz{i}\"), aligned({align}), used)) int chunk_{i}[{n}] = {{ {values} }};"
        )?;
    }
    src.push_str("void _start(void) { }\n");
    c.write("chunks.c", src)?;
    let flash = r.choice(&[64, 128, 512]) * 1024;
    let ram = r.choice(&[32, 64, 128]) * 1024;
    let mut script = format!(
        "MEMORY\n{{\n  flash (rx) : ORIGIN = 0x08000000, LENGTH = {flash}\n  ram  (rwx) : ORIGIN = 0x20000000, LENGTH = {ram}\n}}\n_stack_top = ORIGIN(ram) + LENGTH(ram);\nSECTIONS\n{{\n"
    );
    if r.chance(0.7) {
        let fill = r.choice(&["", " =0xff", " =0x00000000"]);
        writeln!(
            script,
            "  .vectors : {{\n    LONG(_stack_top)\n    LONG(_start)\n    QUAD(0x{:016x})\n    . = ALIGN({});\n    SHORT(0x1234)\n  }} > flash{fill}",
            r.bits(64),
            r.choice(&[4, 16, 64])
        )?;
    }
    script.push_str("  .text : { *(.text*) } > flash\n");
    for (i, ram) in chunks.into_iter().enumerate() {
        let align = r.choice(&["", " ALIGN(16)", " ALIGN(256)"]);
        if ram {
            writeln!(script, "  _load{i} = LOADADDR(.out{i});")?;
        }
        let region = if ram { "ram AT> flash" } else { "flash" };
        writeln!(script, "  .out{i} :{align} {{ _start{i} = .; *(.fz{i}) _end{i} = .; }} > {region}")?;
    }
    if r.chance(0.5) {
        script.push_str("  .bss (NOLOAD) : { *(.bss*) *(COMMON) } > ram\n");
    }
    script.push_str("}\n");
    c.write("layout.ld", script)
}

fn rows(text: &str, flag: &str) -> Vec<String> {
    let mut result = Vec::new();
    for line in text.lines() {
        let line = line.trim();
        let f: Vec<_> = if flag == "-SW" {
            let Some((prefix, body)) = line.split_once(']') else { continue };
            if !prefix.starts_with('[') {
                continue;
            }
            body.split_whitespace().collect()
        } else {
            line.split_whitespace().collect()
        };
        match flag {
            "-SW"
                if f.len() >= 5
                    && !matches!(f[0], ".symtab" | ".strtab" | ".shstrtab" | ".comment")
                    && f[4] != "000000" =>
            {
                result.push(f[..5].join(" "))
            }
            "-lW" if f.len() >= 6 && f[0] == "LOAD" => result.push(f[1..6].join(" ")),
            "-sW"
                if f.len() >= 8
                    && f[0].ends_with(':')
                    && ["_start", "_end", "_load", "_stack"].iter().any(|p| f[7].starts_with(p)) =>
            {
                result.push(format!("{} {}", f[7], f[1]))
            }
            _ => {}
        }
    }
    if flag == "-sW" {
        result.sort();
    }
    result
}

fn compare(c: &Case, reference: &Path) -> Result<()> {
    checked(
        c.cmd("gcc").args([
            "-c",
            "-O1",
            "-fno-pic",
            "-ffreestanding",
            "-fno-asynchronous-unwind-tables",
            "-o",
            "chunks.o",
            "chunks.c",
        ]),
        30,
        false,
    )?;
    for (name, linker, candidate) in [("gnu", reference, false), ("bald", &c.linker(true)?, true)] {
        let mut cmd = c.cmd(linker);
        checked(
            cmd.args(["-o", &format!("{name}.out"), "-T", "layout.ld", "chunks.o", "-e", "_start"]),
            30,
            candidate,
        )?;
    }
    for (flag, what) in [("-SW", "section addresses"), ("-lW", "load segments"), ("-sW", "script symbols")] {
        let read = |name: &str, candidate: bool| -> Result<Vec<String>> {
            let output = checked(c.cmd("readelf").args([flag, name]), 30, candidate)?;
            Ok(rows(&String::from_utf8_lossy(&output.stdout), flag))
        };
        let want = read("gnu.out", false)?;
        let got = read("bald.out", true)?;
        if want != got {
            return Err(finding(format!("{what} differ: GNU {want:?}, Bald {got:?}")));
        }
    }
    for name in ["gnu", "bald"] {
        checked(
            c.cmd("objcopy").args(["-O", "binary", &format!("{name}.out"), &format!("{name}.bin")]),
            30,
            name == "bald",
        )?;
    }
    let a = fs::read(c.dir.join("gnu.bin"))?;
    let b = fs::read(c.dir.join("bald.bin"))?;
    if a != b {
        let at = a.iter().zip(&b).position(|(x, y)| x != y).unwrap_or(a.len().min(b.len()));
        return Err(finding(format!("flat image differs at {at}, lengths {} and {}", a.len(), b.len())));
    }
    Ok(())
}

fn main() {
    let tool = std::env::var("BALD_REFERENCE_GNU_LD").unwrap_or_else(|_| "ld".into());
    semantic_native("MEMORY/LMA", &["gcc", "objcopy", "readelf"], |c, r| {
        let reference = which(&tool).with_context(|| format!("cannot find {tool}"))?;
        if c.index == 0 {
            let version = checked(c.cmd(&reference).arg("--version"), 10, false)?;
            let stdout = String::from_utf8_lossy(&version.stdout);
            let first = stdout.lines().next().unwrap_or_default();
            ensure!(first.contains("GNU ld"), "expected GNU ld, got {first}");
            println!("GNU reference {} {first}", reference.display());
        }
        generate(c, r)?;
        compare(c, &reference)
    });
}

#[test]
fn compare_physical_addresses_and_ignore_comment() {
    assert_ne!(rows(" LOAD 1 2 3 4 5 R", "-lW"), rows(" LOAD 1 2 9 4 5 R", "-lW"));
    assert!(rows("[ 4] .comment PROGBITS 1 2 3", "-SW").is_empty());
}
