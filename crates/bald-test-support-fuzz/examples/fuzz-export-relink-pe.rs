//! Edit a DLL's exports step by step: `/EXPORT` directives (aliases,
//! ordinals, NONAME, PRIVATE, DATA, forwarders, duplicates, reordering),
//! `__declspec(dllexport)`, function bodies and which object defines a
//! function. After each edit, link the DLL incrementally (Bald patches it
//! when it can) and from scratch, and compare the export tables, what every
//! export returns or holds, and the import libraries byte for byte.
pub mod pe_shared;
use anyhow::{Context, Result, bail};
use bald_test_support_fuzz::{Rng, run};
use pe_shared::{Case, Outcome};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;

const UNITS: usize = 4;
const STEPS: usize = 12;

#[derive(Clone, Default)]
struct Unit {
    functions: BTreeMap<String, u32>,
    data: BTreeMap<String, u32>,
    directives: Vec<String>,
    dllexport: BTreeSet<String>,
}

#[derive(Clone, Default)]
struct Model {
    units: Vec<Unit>,
    next: usize,
    ordinals: BTreeSet<usize>,
}

impl Model {
    fn fresh(&mut self, prefix: &str) -> String {
        self.next += 1;
        format!("{prefix}{}", self.next)
    }
    fn names(&self) -> Vec<String> {
        self.units.iter().flat_map(|u| u.functions.keys().chain(u.data.keys()).cloned()).collect()
    }
    fn source(&self, u: usize) -> String {
        let unit = &self.units[u];
        let mut out = String::new();
        for d in &unit.directives {
            out += &format!("#pragma comment(linker, \"/export:{d}\")\n");
        }
        let export = |n: &str| if unit.dllexport.contains(n) { "__declspec(dllexport) " } else { "" };
        for (n, c) in &unit.functions {
            out += &format!("{}int {n}(void) {{ return {c}; }}\n", export(n));
        }
        for (n, c) in &unit.data {
            out += &format!("{}int {n} = {c};\n", export(n));
        }
        out
    }
    fn directive(&mut self, name: &str, r: &mut Rng) -> String {
        if name.starts_with('v') {
            return format!("{name},DATA");
        }
        match r.below(7) {
            0 => format!("{}={name}", self.fresh("a")),
            k @ (1 | 2) => {
                let ordinal = loop {
                    let o = r.int(2, 199);
                    if self.ordinals.insert(o) {
                        break o;
                    }
                };
                format!("{name},@{ordinal}{}", if k == 2 { ",NONAME" } else { "" })
            }
            3 => format!("{name},PRIVATE"),
            4 => format!("{}=kernel32.lstrlenA", self.fresh("fw")),
            _ => name.to_owned(),
        }
    }
    fn edit(&mut self, r: &mut Rng) -> String {
        let u = r.below(self.units.len());
        match r.below(10) {
            0 | 1 => {
                let name = r.choice(&self.names());
                let d = self.directive(&name, r);
                self.units[u].directives.push(d.clone());
                format!("u{u} adds /export:{d}")
            }
            2 | 3 if !self.units[u].directives.is_empty() => {
                let at = r.below(self.units[u].directives.len());
                format!("u{u} drops /export:{}", self.units[u].directives.remove(at))
            }
            4 => {
                let unit = &mut self.units[u];
                let names: Vec<_> = unit.functions.keys().chain(unit.data.keys()).cloned().collect();
                let n = r.choice(&names);
                let on = unit.dllexport.insert(n.clone()) || !unit.dllexport.remove(&n);
                format!("u{u} dllexport {n} {on}")
            }
            5 => {
                let unit = &mut self.units[u];
                let n = r.choice(&unit.functions.keys().cloned().collect::<Vec<_>>());
                let c = r.int(1, 999) as u32;
                unit.functions.insert(n.clone(), c);
                format!("{n} returns {c}")
            }
            6 => {
                let n = self.fresh("f");
                self.units[u].functions.insert(n.clone(), r.int(1, 999) as u32);
                let exported = r.chance(0.5);
                if exported {
                    self.units[u].dllexport.insert(n.clone());
                }
                format!("u{u} adds {n}{}", if exported { " exported" } else { "" })
            }
            7 if self.units[u].functions.len() > 1 => {
                let n = r.choice(&self.units[u].functions.keys().cloned().collect::<Vec<_>>());
                let to = r.below(self.units.len());
                let c = self.units[u].functions.remove(&n).unwrap();
                self.units[to].functions.insert(n.clone(), c);
                if self.units[u].dllexport.remove(&n) {
                    self.units[to].dllexport.insert(n.clone());
                }
                format!("{n} moves from u{u} to u{to}")
            }
            8 if self.units[u].directives.len() > 1 => {
                r.shuffle(&mut self.units[u].directives);
                format!("u{u} reorders its directives")
            }
            9 => {
                let n = r.choice(&self.names());
                let d = if n.starts_with('v') { format!("{n},DATA") } else { n };
                self.units[u].directives.push(d.clone());
                format!("u{u} repeats /export:{d}")
            }
            _ => self.edit(r),
        }
    }
}

/// Section (RVA, virtual size, file offset, raw size) list of a PE image.
fn sections(image: &[u8]) -> Result<Vec<(u64, u64, usize, usize)>> {
    let u16_at = |at: usize| -> Result<usize> {
        Ok(usize::from(u16::from_le_bytes(image.get(at..at + 2).context("short image")?.try_into()?)))
    };
    let u32_at = |at: usize| -> Result<u32> {
        Ok(u32::from_le_bytes(image.get(at..at + 4).context("short image")?.try_into()?))
    };
    let pe = u32_at(0x3c)? as usize;
    let at = pe + 24 + u16_at(pe + 20)?;
    (0..u16_at(pe + 6)?)
        .map(|i| {
            let h = at + 40 * i;
            Ok((
                u64::from(u32_at(h + 12)?),
                u64::from(u32_at(h + 8)?),
                u32_at(h + 20)? as usize,
                u32_at(h + 16)? as usize,
            ))
        })
        .collect()
}

fn read(image: &[u8], sections: &[(u64, u64, usize, usize)], rva: u64, n: usize) -> Result<Vec<u8>> {
    let &(start, _, file, raw) = sections
        .iter()
        .find(|(start, size, ..)| (*start..start + size).contains(&rva))
        .with_context(|| format!("RVA {rva:#x} is in no section"))?;
    let delta = (rva - start) as usize;
    let mut bytes = vec![0; n];
    let backed = n.min(raw.saturating_sub(delta));
    bytes[..backed].copy_from_slice(image.get(file + delta..file + delta + backed).context("short image")?);
    Ok(bytes)
}

/// What a function returns, following the jumps of incremental thunks.
fn returns(image: &[u8], sections: &[(u64, u64, usize, usize)], mut rva: u64, arm: bool) -> Result<String> {
    for _ in 0..8 {
        let code = read(image, sections, rva, 8)?;
        let word = u32::from_le_bytes(code[..4].try_into()?);
        if arm {
            if word & 0xfc00_0000 == 0x1400_0000 {
                rva = rva.wrapping_add_signed(i64::from((word << 6) as i32 >> 4));
                continue;
            }
            if word & 0xffe0_001f == 0x5280_0000 {
                return Ok(format!("returns {}", (word >> 5) & 0xffff));
            }
        } else if code[0] == 0xe9 {
            rva = rva.wrapping_add_signed(5 + i64::from(i32::from_le_bytes(code[1..5].try_into()?)));
            continue;
        } else if code[0] == 0xb8 {
            return Ok(format!("returns {}", u32::from_le_bytes(code[1..5].try_into()?)));
        }
        return Ok(format!("code {code:02x?}"));
    }
    Ok("a cycle of jumps".into())
}

/// The export table by ordinal: names, and what the export returns or
/// holds, or where it forwards to. Ordinals in gaps are left out.
fn exports(c: &Case<'_>, dir: &str) -> Result<Vec<String>> {
    let image = fs::read(c.dir.join(dir).join("t.dll"))?;
    let sections = sections(&image)?;
    let u32_at =
        |rva: u64| -> Result<u32> { Ok(u32::from_le_bytes(read(&image, &sections, rva, 4)?.try_into().unwrap())) };
    let string = |rva: u64| -> Result<String> {
        let bytes = read(&image, &sections, rva, 256)?;
        Ok(String::from_utf8_lossy(bytes.split(|&b| b == 0).next().unwrap_or_default()).into_owned())
    };
    let pe = u32::from_le_bytes(image.get(0x3c..0x40).context("short image")?.try_into()?) as usize;
    // PE32+ (x64 and ARM64): the export data directory follows 112 bytes of optional header.
    let directory = image.get(pe + 24 + 112..pe + 24 + 120).context("short image")?;
    let start = u64::from(u32::from_le_bytes(directory[..4].try_into()?));
    let end = start + u64::from(u32::from_le_bytes(directory[4..].try_into()?));
    if start == 0 {
        return Ok(Vec::new());
    }
    let base = u64::from(u32_at(start + 16)?);
    let (functions, names) = (u64::from(u32_at(start + 20)?), u64::from(u32_at(start + 24)?));
    let (table, name_table, ordinal_table) = (u32_at(start + 28)?, u32_at(start + 32)?, u32_at(start + 36)?);
    let mut named: BTreeMap<u64, Vec<String>> = BTreeMap::new();
    for i in 0..names {
        let ordinal =
            u16::from_le_bytes(read(&image, &sections, u64::from(ordinal_table) + 2 * i, 2)?.try_into().unwrap());
        named.entry(u64::from(ordinal)).or_default().push(string(u64::from(u32_at(u64::from(name_table) + 4 * i)?))?);
    }
    let mut rows = Vec::new();
    for i in 0..functions {
        let rva = u64::from(u32_at(u64::from(table) + 4 * i)?);
        if rva == 0 {
            continue;
        }
        let names = named.remove(&i).unwrap_or_default();
        let what = if (start..end).contains(&rva) {
            format!("forwards to {}", string(rva)?)
        } else if names.iter().any(|n| n.starts_with('v')) {
            format!("holds {:02x?}", read(&image, &sections, rva, 4)?)
        } else {
            returns(&image, &sections, rva, c.arch != pe_shared::X64)?
        };
        rows.push(format!("@{} {names:?} {what}", base + i));
    }
    if !named.is_empty() {
        rows.push(format!("names of no export: {named:?}"));
    }
    Ok(rows)
}

fn exercise(c: &Case<'_>, r: &mut Rng, out: &mut Outcome) -> Result<()> {
    let mut model = Model::default();
    for _ in 0..UNITS {
        let mut unit = Unit::default();
        for _ in 0..3 {
            unit.functions.insert(model.fresh("f"), r.int(1, 999) as u32);
        }
        unit.data.insert(model.fresh("v"), r.int(1, 999) as u32);
        model.units.push(unit);
    }
    for dir in ["app", "fresh"] {
        fs::create_dir_all(c.dir.join(dir))?;
    }
    let mut compiled = vec![String::new(); UNITS];
    let mut compile = |model: &Model| -> Result<()> {
        for (u, text) in compiled.iter_mut().enumerate() {
            let source = model.source(u);
            if *text != source {
                c.compile(&format!("u{u}"), "c", &source, &["-O1"])?;
                *text = source;
            }
        }
        Ok(())
    };
    let link = |dir: &str| -> Result<(bool, String)> {
        let mut cmd = c.cmd(c.bald);
        cmd.args(["-flavor", "link", "--no-fork", "--stats", "/dll", "/noentry", "/incremental", "/debug"])
            .args(["/nodefaultlib", &format!("/machine:{}", c.arch), &format!("/out:{dir}/t.dll")])
            .args((0..UNITS).map(|u| format!("u{u}.obj")))
            .env("BALD_CACHE", if dir == "app" { c.dir.join("cache").into_os_string() } else { "0".into() });
        let output = run(&mut cmd, 120)?;
        Ok((output.status.success(), String::from_utf8_lossy(&output.stderr).into_owned()))
    };
    let mut history = vec!["initial".to_owned()];
    compile(&model)?;
    for step in 0..=STEPS {
        let saved = model.clone();
        if step > 0 {
            let edits: Vec<_> = (0..r.choice(&[1, 1, 1, 2, 3])).map(|_| model.edit(r)).collect();
            history.push(edits.join(" + "));
            compile(&model)?;
        }
        let (fresh, error) = link("fresh")?;
        if !fresh {
            // Both linkers refuse some edits (a repeated ordinal, say): undo them.
            if step == 0 {
                out.rejected = true;
                return Ok(());
            }
            history
                .last_mut()
                .unwrap()
                .push_str(&format!(" (refused, undone: {})", error.lines().next().unwrap_or("")));
            model = saved;
            compile(&model)?;
            continue;
        }
        let (patched, log) = link("app")?;
        out.candidate = true;
        let steps = history.join("\n  ");
        if !patched {
            bail!("only the full link succeeds after:\n  {steps}\n{log}");
        }
        if step > 0 && log.contains("pe-replace:") {
            out.measured += 1;
        }
        for dir in ["app", "fresh"] {
            c.audit(&format!("{dir}/t.dll")).with_context(|| format!("after:\n  {steps}"))?;
        }
        let (app, fresh) = (exports(c, "app")?, exports(c, "fresh")?);
        if app != fresh {
            bail!("the exports differ after:\n  {steps}\nincremental: {app:#?}\nfull: {fresh:#?}");
        }
        let library = |dir: &str| fs::read(c.dir.join(dir).join("t.lib")).unwrap_or_default();
        if library("app") != library("fresh") {
            bail!("the import libraries differ after:\n  {steps}");
        }
        out.candidate = false;
    }
    Ok(())
}

fn main() -> std::process::ExitCode {
    pe_shared::launch("export-relink-pe", exercise)
}
