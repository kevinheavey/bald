//! Check the value of --emit-relocs records against the linked program image.
use anyhow::{Context, Result, anyhow, ensure};
use bald_test_support_fuzz::{Case, Rng, checked, finding, run, semantic};
use std::{collections::BTreeSet, fmt::Write, fs};

fn generate(rng: &mut Rng) -> (String, Vec<&'static str>) {
    let mut source = String::from("#include <stddef.h>\n#include <stdio.h>\n");
    let mut terms = vec![];
    for i in 0..rng.int(2, 5) {
        let len = rng.int(2, 6);
        // Consume all six draws from the original generator, but omit excess initializers.
        let values = (0..6).map(|_| rng.int(1, 99).to_string()).collect::<Vec<_>>();
        writeln!(
            source,
            r#"static const char *s{i}[3] = {{"str{i}a", "str{i}bb", "shared"}};
static int arr{i}[{len}] = {{{}}};
static int fn{i}(int x) {{ return x * {} + arr{i}[0]; }}
int (*fp{i})(int) = fn{i};
struct S{i} {{ int a; const char *n; }};
static struct S{i} tbl{i}[2] = {{{{1, "t{i}"}}, {{2, "shared"}}}};"#,
            values[..len].join(", "),
            i + 2
        )
        .unwrap();
        terms.push(format!("fp{i}({i}) + tbl{i}[{}].a + (int)(size_t)s{i}[{}]", i % 2, i % 3));
    }
    writeln!(source, "int global_counter;\nint main(void) {{ global_counter = {};", terms.join(" + ")).unwrap();
    if rng.chance(0.5) {
        source.push_str("  printf(\"%d\\n\", global_counter & 1);\n");
    }
    source.push_str("  return global_counter & 1; }\n");
    let mut flags = vec![if rng.chance(0.5) { "-O1" } else { "-O2" }];
    if rng.chance(0.5) {
        flags.extend(["-ffunction-sections", "-fdata-sections"]);
    }
    if rng.chance(0.5) {
        flags.push("-fno-asynchronous-unwind-tables");
    }
    flags.push("-Wl,--emit-relocs");
    if rng.chance(0.4) {
        flags.push("-Wl,--gc-sections");
    }
    (source, flags)
}

fn hex(s: &str) -> Option<u64> {
    u64::from_str_radix(s, 16).ok()
}
fn verify(report: &str, image: &[u8], lld: bool) -> Result<usize> {
    let mut sections = vec![];
    let mut dynamic = BTreeSet::new();
    let mut in_dynamic = false;
    for line in report.lines() {
        if let Some((_, row)) = line.trim_start().strip_prefix('[').and_then(|s| s.split_once(']')) {
            let f = row.split_whitespace().collect::<Vec<_>>();
            // Merged frame descriptions no longer follow their input layout.
            if f.len() >= 5
                && f[1] != "NOBITS"
                && !f[0].starts_with(".eh_frame")
                && let (Some(base), Some(off), Some(size)) = (hex(f[2]), hex(f[3]), hex(f[4]))
                && base != 0
            {
                sections.push((base, off, size));
            }
        } else if line.starts_with("Relocation section ") {
            in_dynamic = matches!(line.split('\'').nth(1), Some(".rela.dyn" | ".rela.plt"));
        } else if in_dynamic && let Some(addr) = line.split_whitespace().next().and_then(hex) {
            dynamic.insert(addr);
        }
    }
    let mut count = 0;
    for line in report.lines() {
        let f = line.split_whitespace().collect::<Vec<_>>();
        if f.len() < 6 || f[0].len() != 16 {
            continue;
        }
        let width = match f[2] {
            "R_X86_64_64" | "R_AARCH64_ABS64" | "R_RISCV_64" | "R_LARCH_64" | "R_PPC64_ADDR64" => 8,
            "R_X86_64_PC32" | "R_X86_64_PLT32" | "R_AARCH64_PREL32" | "R_RISCV_32_PCREL" | "R_LARCH_32_PCREL"
            | "R_PPC64_REL32" => 4,
            _ => continue,
        };
        let (Some(site), Some(value)) = (hex(f[0]), hex(f[3])) else { continue };
        // Imported functions can go through the PLT. LLD section addends refer to input sections.
        if value == 0 || (lld && f[4].starts_with('.')) {
            continue;
        }
        let Some(offset) = sections.iter().find_map(|&(base, off, size)| {
            let delta = site.checked_sub(base)?;
            (delta.checked_add(width)? <= size).then_some(())?;
            off.checked_add(delta)
        }) else {
            continue;
        };
        let raw = image
            .get(usize::try_from(offset)?..)
            .and_then(|s| s.get(..width as usize))
            .context("section outside image")?;
        let got = if width == 4 {
            i64::from(i32::from_le_bytes(raw.try_into()?))
        } else {
            i64::from_le_bytes(raw.try_into()?)
        };
        if got == 0 && dynamic.contains(&site) {
            continue;
        }
        let addend = i128::from(hex(f.last().unwrap()).context("invalid addend")?);
        let want = i128::from(value) + if f[f.len() - 2] == "-" { -addend } else { addend }
            - if width == 4 { i128::from(site) } else { 0 };
        ensure!(i128::from(got) == want, "record at {site:#x} ({}) says {want:#x}, image holds {got:#x}", f[2]);
        count += 1;
    }
    Ok(count)
}

fn build(c: &Case, flags: &[&str], candidate: bool) -> Result<usize> {
    let name = if candidate { "bald.out" } else { "reference.out" };
    checked(c.cmd(c.target.cc()).args(c.driver(candidate)?).args(flags).args(["-o", name, "prog.c"]), 60, candidate)?;
    let status = run(&mut c.program(name), 60)?.status;
    let report = checked(c.cmd(c.target.tool("readelf")).env("LC_ALL", "C").args(["-SWr", name]), 60, false)?;
    let image = fs::read(c.dir.join(name))?;
    let result = if matches!(status.code(), Some(0 | 1)) {
        verify(&String::from_utf8_lossy(&report.stdout), &image, c.mode == "lld")
    } else {
        Err(anyhow!("{name} exited {status}"))
    };
    result.map_err(|e| if candidate { finding(e) } else { e })
}
fn main() {
    let mut records = 0;
    semantic("--emit-relocs", &["readelf"], |c, rng| {
        let (source, mut flags) = generate(rng);
        if c.mode == "lld" {
            flags.push("-Wl,--apply-dynamic-relocs");
        }
        c.write("prog.c", source)?;
        build(c, &flags, false)?;
        records += build(c, &flags, true)?;
        Ok(())
    });
    println!("{records} records checked");
}
#[test]
fn signed_relative_and_dynamic_records() {
    let text = "[ 1] .text PROGBITS 0000000000400000 000000 000008\nRelocation section '.rela.dyn'\n0000000000400004 00 R_X86_64_RELATIVE\nRelocation section '.rela.text'\n0000000000400000 00 R_X86_64_PC32 00400000 local - 4\n0000000000400004 00 R_X86_64_PC32 00400000 local - 4";
    assert_eq!(verify(text, &[252, 255, 255, 255, 0, 0, 0, 0], false).unwrap(), 1);
    assert!(verify(text, &[0; 8], false).is_err());
}
