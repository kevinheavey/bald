//! Resolve names that weak externals (each search characteristic, chains of
//! weak defaults), absolute symbols, COMDAT and plain definitions, archive
//! members and /ALTERNATENAME all compete for, and compare with the pinned
//! lld-link: whether the link succeeds and what each referenced name became
//! (which definition's code, an absolute value or an import thunk), with and
//! without /OPT:REF. Objects are written directly, as no assembler spells
//! every weak external characteristic.
pub mod pe_shared;
use anyhow::{Context, Result, ensure};
use bald_test_support_fuzz::{Rng, run, symlink};
use pe_shared::coff::{COMDAT, EXTERNAL, Object, WEAK_EXTERNAL};
use pe_shared::{Case, Outcome};

const NAMES: &[&str] = &["s0", "s1", "s2"];
const TEXT: u32 = 0x6050_0020;
const DATA: u32 = 0xc050_0040;
const ADDR64: u16 = 1;
const REL32: u16 = 4;

/// What each word of the probe table resolved to.
fn resolved(image: &[u8], count: usize) -> Result<Vec<String>> {
    let word = |at: usize, n: usize| image.get(at..at + n).context("image too short");
    let u16_at = |at| Ok::<_, anyhow::Error>(u16::from_le_bytes(word(at, 2)?.try_into()?));
    let u32_at = |at| Ok::<_, anyhow::Error>(u32::from_le_bytes(word(at, 4)?.try_into()?));
    let pe = u32_at(0x3c)? as usize;
    let optional = pe + 24;
    let base = u64::from_le_bytes(word(optional + 24, 8)?.try_into()?);
    let sections_at = optional + usize::from(u16_at(pe + 20)?);
    let sections: Vec<_> = (0..usize::from(u16_at(pe + 6)?))
        .map(|i| {
            let at = sections_at + 40 * i;
            Ok((u32_at(at + 12)? as u64, u32_at(at + 16)? as u64, u32_at(at + 20)? as usize))
        })
        .collect::<Result<_>>()?;
    let table = image.windows(8).position(|w| w == b"TBLMAGIC").context("no probe table")? + 8;
    (0..count)
        .map(|i| {
            let value = u64::from_le_bytes(word(table + 8 * i, 8)?.try_into()?);
            if value < base {
                return Ok(format!("absolute {value:#x}"));
            }
            let rva = value - base;
            let Some(&(start, _, file)) =
                sections.iter().find(|(start, size, _)| (*start..start + size).contains(&rva))
            else {
                return Ok(format!("outside the image {value:#x}"));
            };
            let code = word(file + (rva - start) as usize, 6)?;
            Ok(match code {
                [0xb8, a, b, c, d, _] => format!("definition {}", u32::from_le_bytes([*a, *b, *c, *d])),
                [0xff, 0x25, ..] => "import thunk".into(),
                other => format!("bytes {other:02x?}"),
            })
        })
        .collect()
}

fn exercise(c: &Case<'_>, r: &mut Rng, out: &mut Outcome) -> Result<()> {
    let mut next = 100u32;
    let mut inputs = Vec::new();
    let mut libraries = Vec::new();
    let mut weak = std::collections::BTreeSet::new();
    for k in 0..r.int(2, 5) {
        let mut o = Object::new(0x8664);
        for _ in 0..r.int(1, 4) {
            let name = r.choice(NAMES);
            if o.has(name) {
                continue;
            }
            let kind = r.random();
            let code = |next: &mut u32| {
                *next += 1;
                let mut code = vec![0xb8];
                code.extend_from_slice(&next.to_le_bytes());
                code.push(0xc3);
                code
            };
            if kind < 0.5 {
                let comdat = kind >= 0.3;
                let selection = if comdat { r.choice(&[2, 2, 2, 1, 3, 6]) } else { 0 };
                let section = o.section(".text", code(&mut next), TEXT | if comdat { COMDAT } else { 0 }, selection);
                o.symbol(name, 0, section, EXTERNAL, None);
            } else if kind < 0.6 {
                // A weak definition, as compilers emit one: a weak external
                // whose default this object defines under its own name.
                let section = o.section(".text", code(&mut next), TEXT, 0);
                let default = format!("{name}.d{k}");
                o.symbol(&default, 0, section, EXTERNAL, None);
                o.symbol(name, 0, 0, WEAK_EXTERNAL, Some((default, 3)));
                weak.insert(name);
            } else if kind < 0.75 {
                o.symbol(name, r.choice(&[0x50, 0x60]), -1, EXTERNAL, None);
            } else {
                let target = r.choice(&[NAMES, &["ExitProcess"]].concat());
                if target == name {
                    continue;
                }
                if !o.has(target) {
                    o.symbol(target, 0, 0, EXTERNAL, None);
                }
                o.symbol(name, 0, 0, WEAK_EXTERNAL, Some((target.to_owned(), r.choice(&[1, 2, 3]))));
                weak.insert(name);
            }
        }
        o.section(".data", vec![0; 4], DATA, 0);
        let file = format!("o{k}.obj");
        std::fs::write(c.dir.join(&file), o.bytes()?)?;
        if r.chance(0.5) {
            libraries.push(c.archive(&format!("l{k}.lib"), &[file], false)?);
        } else {
            inputs.push(file);
        }
    }
    let picked = r.int(1, 2);
    let references = r.sample(NAMES, picked);
    let mut main = Object::new(0x8664);
    let text = main.section(".text", vec![0x31, 0xc9, 0xff, 0x15, 0, 0, 0, 0], TEXT, 0);
    main.sections[0].relocations.push((4, "__imp_ExitProcess".into(), REL32));
    let mut table = b"TBLMAGIC".to_vec();
    table.resize(8 + 8 * references.len(), 0);
    let data = main.section(".data", table, DATA, 0);
    for (i, name) in references.iter().enumerate() {
        main.sections[1].relocations.push((8 + 8 * i as u32, (*name).to_owned(), ADDR64));
    }
    main.symbol("main", 0, text, EXTERNAL, None);
    main.symbol("tbl", 0, data, EXTERNAL, None);
    main.symbol("__imp_ExitProcess", 0, 0, EXTERNAL, None);
    for name in &references {
        main.symbol(name, 0, 0, EXTERNAL, None);
    }
    std::fs::write(c.dir.join("main.obj"), main.bytes()?)?;
    // Objects precede libraries: lld-link and link.exe differ on a library
    // member that duplicates a later object's definition.
    r.shuffle(&mut inputs);
    let mut args = vec!["main.obj".to_owned()];
    args.extend(inputs);
    args.extend(libraries);
    args.push(c.kernel(&["ExitProcess"])?);
    // A chain of /ALTERNATENAMEs resolves in Bald as in link.exe, where
    // lld-link leaves it undefined (LLD #159669): no target is a source.
    // lld-link also refuses an alternate name for a weak external with another
    // default as a duplicate, which Bald does not: no source is weak.
    let mut alternates: Vec<Vec<&str>> = Vec::new();
    for _ in 0..r.choice(&[0, 0, 1, 2]) {
        let pair = r.sample(NAMES, 2);
        if !weak.contains(pair[0])
            && alternates.iter().all(|other| other[0] != pair[1] && other[1] != pair[0] && other[0] != pair[0])
        {
            args.push(format!("/alternatename:{}={}", pair[0], pair[1]));
            alternates.push(pair);
        }
    }
    args.push(if r.chance(0.5) { "/opt:ref" } else { "/opt:noref" }.into());
    c.manifest(serde_json::json!({"references": references, "arguments": args}))?;
    let mut results = Vec::new();
    for (candidate, image) in [(false, "ref.exe"), (true, "bald.exe")] {
        out.candidate = candidate;
        // Bald named lld-link resolves as lld-link does; under its own name it
        // follows link.exe where the two differ (coexisting weak defaults).
        let mut cmd = if candidate {
            let link = c.dir.join("lld-link");
            symlink(c.bald, &link)?;
            let mut cmd = c.cmd(link);
            cmd.arg("--no-fork").env("BALD_CACHE", "0");
            cmd
        } else {
            c.link_cmd(false)
        };
        cmd.args(["/machine:x64", "/nodefaultlib", "/subsystem:console", "/entry:main", "/incremental:no"])
            .arg(format!("/out:{image}"))
            .args(&args);
        let output = run(&mut cmd, 60)?;
        results.push(if output.status.success() {
            c.audit(image)?;
            Ok(resolved(&std::fs::read(c.dir.join(image))?, references.len())?)
        } else {
            Err(String::from_utf8_lossy(&output.stderr).lines().next().unwrap_or_default().to_owned())
        });
    }
    out.mode = if results[0].is_ok() { "linked" } else { "refused" };
    out.measured = usize::from(results[0].is_ok());
    match (&results[0], &results[1]) {
        (Ok(a), Ok(b)) => ensure!(a == b, "references {references:?} resolve to {a:?} in the reference, {b:?} in Bald"),
        (Err(_), Err(_)) => {}
        (a, b) => anyhow::bail!("the reference {}, Bald {}", outcome(a), outcome(b)),
    }
    Ok(())
}

fn outcome(result: &Result<Vec<String>, String>) -> String {
    match result {
        Ok(_) => "links".into(),
        Err(error) => format!("refuses: {error}"),
    }
}

fn main() -> std::process::ExitCode {
    pe_shared::launch("weak-resolution-pe", exercise)
}
