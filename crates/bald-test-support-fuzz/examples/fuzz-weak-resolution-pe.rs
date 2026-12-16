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
use pe_shared::{Case, Outcome};
use std::collections::BTreeMap;

const NAMES: &[&str] = &["s0", "s1", "s2"];
const TEXT: u32 = 0x6050_0020;
const DATA: u32 = 0xc050_0040;
const COMDAT: u32 = 0x1000;
const ADDR64: u16 = 1;
const REL32: u16 = 4;
const EXTERNAL: u8 = 2;
const WEAK_EXTERNAL: u8 = 105;

struct Section {
    name: &'static str,
    data: Vec<u8>,
    characteristics: u32,
    relocations: Vec<(u32, String, u16)>,
    selection: u8,
}

struct Symbol {
    name: String,
    value: u32,
    section: i16,
    class: u8,
    /// A weak external's default and search characteristic.
    weak: Option<(String, u32)>,
}

#[derive(Default)]
struct Object {
    sections: Vec<Section>,
    symbols: Vec<Symbol>,
}

impl Object {
    fn section(&mut self, name: &'static str, data: Vec<u8>, characteristics: u32, selection: u8) -> i16 {
        self.sections.push(Section { name, data, characteristics, relocations: Vec::new(), selection });
        self.sections.len() as i16
    }
    fn symbol(&mut self, name: &str, value: u32, section: i16, class: u8, weak: Option<(String, u32)>) {
        self.symbols.push(Symbol { name: name.to_owned(), value, section, class, weak });
    }
    fn has(&self, name: &str) -> bool {
        self.symbols.iter().any(|symbol| symbol.name == name)
    }
    /// Section symbols (with their COMDAT selection) first, then the rest.
    fn bytes(&self) -> Result<Vec<u8>> {
        let mut index = BTreeMap::new();
        let mut count = 2 * self.sections.len();
        for symbol in &self.symbols {
            index.entry(symbol.name.as_str()).or_insert(count);
            count += 1 + usize::from(symbol.weak.is_some());
        }
        let headers = 20 + 40 * self.sections.len();
        let mut body = Vec::new();
        let mut table = Vec::new();
        for section in &self.sections {
            let data_at = headers + body.len();
            body.extend_from_slice(&section.data);
            let relocations_at = headers + body.len();
            for (offset, name, kind) in &section.relocations {
                body.extend_from_slice(&offset.to_le_bytes());
                body.extend_from_slice(
                    &(*index.get(name.as_str()).context("relocation names no symbol")? as u32).to_le_bytes(),
                );
                body.extend_from_slice(&kind.to_le_bytes());
            }
            let mut header = [0u8; 40];
            header[..section.name.len()].copy_from_slice(section.name.as_bytes());
            header[16..20].copy_from_slice(&(section.data.len() as u32).to_le_bytes());
            header[20..24].copy_from_slice(&(data_at as u32).to_le_bytes());
            if !section.relocations.is_empty() {
                header[24..28].copy_from_slice(&(relocations_at as u32).to_le_bytes());
            }
            header[32..34].copy_from_slice(&(section.relocations.len() as u16).to_le_bytes());
            header[36..40].copy_from_slice(&(section.characteristics).to_le_bytes());
            table.push(header);
        }
        let mut symbols = Vec::new();
        let mut strings = Vec::new();
        let mut put = |name: &str, value: u32, section: i16, class: u8, aux: Option<[u8; 18]>| {
            let mut record = [0u8; 18];
            if name.len() <= 8 {
                record[..name.len()].copy_from_slice(name.as_bytes());
            } else {
                record[4..8].copy_from_slice(&(4 + strings.len() as u32).to_le_bytes());
                strings.extend_from_slice(name.as_bytes());
                strings.push(0);
            }
            record[8..12].copy_from_slice(&value.to_le_bytes());
            record[12..14].copy_from_slice(&section.to_le_bytes());
            record[14..16].copy_from_slice(&(if class == EXTERNAL && section > 0 { 0x20u16 } else { 0 }).to_le_bytes());
            record[16] = class;
            record[17] = u8::from(aux.is_some());
            symbols.extend_from_slice(&record);
            symbols.extend(aux.iter().flatten());
        };
        for (i, section) in self.sections.iter().enumerate() {
            let mut aux = [0u8; 18];
            aux[..4].copy_from_slice(&(section.data.len() as u32).to_le_bytes());
            aux[4..6].copy_from_slice(&(section.relocations.len() as u16).to_le_bytes());
            aux[14] = section.selection;
            put(section.name, 0, i as i16 + 1, 3, Some(aux));
        }
        for symbol in &self.symbols {
            let aux = match &symbol.weak {
                Some((target, search)) => {
                    let mut aux = [0u8; 18];
                    aux[..4].copy_from_slice(
                        &(*index.get(target.as_str()).context("weak default names no symbol")? as u32).to_le_bytes(),
                    );
                    aux[4..8].copy_from_slice(&search.to_le_bytes());
                    Some(aux)
                }
                None => None,
            };
            put(&symbol.name, symbol.value, symbol.section, symbol.class, aux);
        }
        let mut out = Vec::new();
        out.extend_from_slice(&0x8664u16.to_le_bytes());
        out.extend_from_slice(&(self.sections.len() as u16).to_le_bytes());
        out.extend_from_slice(&[0; 4]);
        out.extend_from_slice(&((headers + body.len()) as u32).to_le_bytes());
        out.extend_from_slice(&((symbols.len() / 18) as u32).to_le_bytes());
        out.extend_from_slice(&[0; 4]);
        out.extend(table.iter().flatten());
        out.extend(body);
        out.extend(symbols);
        out.extend_from_slice(&(4 + strings.len() as u32).to_le_bytes());
        out.extend(strings);
        Ok(out)
    }
}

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
        let mut o = Object::default();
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
    let mut main = Object::default();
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
