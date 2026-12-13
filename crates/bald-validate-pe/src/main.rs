//! Test-time checker for Windows x64 links.
mod directories;
mod image;
mod pdb;

use anyhow::{Context, Result, bail, ensure};
use bald_validate_coff::{Id, Inputs, Part, archive, implib};
use image::Image;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;

struct Provider {
    dll: String,
    names: Vec<String>,
}

#[derive(Default)]
struct Contract {
    entry: Option<String>,
    dll: Option<String>,
    exports: BTreeSet<String>,
    provider: Option<String>,
    imports: BTreeSet<String>,
    incremental: bool,
    movable: bool,
    gc: bool,
    providers: Vec<Provider>,
}

fn main() -> Result<()> {
    let mut args = std::env::args().skip(1);
    let path = args.next().context(concat!(
        "usage: bald-validate-pe IMAGE (--entry SYMBOL | --dll NAME | --defaults [--ref [--icf]]) [--export NAME] ",
        "[--archive LIB] [--previous-object CURRENT PRIOR] [--system DLL LIB] [--lld] [--implib LIB] [--provider DLL --import NAME] [--incremental] [--pdb FILE] OBJECT..."
    ))?;
    let mut library = None;
    let mut contract = Contract::default();
    let mut previous = None;
    let mut libraries = Vec::new();
    let mut systems = Vec::new();
    let mut defaults = false;
    let mut icf = false;
    let mut requests = Vec::new();
    let mut lld = false;
    let mut paths = Vec::new();
    let mut pdb = None;
    while let Some(arg) = args.next() {
        let mut value = || {
            args.next()
                .filter(|s| !s.is_empty() && !s.starts_with('-'))
                .with_context(|| format!("missing value for {arg}"))
        };
        match arg.as_str() {
            "--previous-object" => {
                ensure!(previous.replace((value()?, value()?)).is_none(), "duplicate previous object")
            }
            "--defaults" => defaults = true,
            "--ref" => contract.gc = true,
            "--icf" => icf = true,
            "--archive" => {
                let lib = value()?;
                requests.push(lib.clone());
                libraries.push(lib);
            }
            "--system" => {
                let dll = value()?;
                let lib = value()?;
                requests.push(lib.clone());
                systems.push((dll, lib));
            }
            "--lld" => lld = true,
            "--entry" => ensure!(contract.entry.replace(value()?).is_none(), "duplicate entry"),
            "--dll" => ensure!(contract.dll.replace(value()?).is_none(), "duplicate DLL"),
            "--provider" => ensure!(contract.provider.replace(value()?).is_none(), "duplicate provider"),
            "--implib" => ensure!(library.replace(value()?).is_none(), "duplicate import library"),
            "--import" => ensure!(contract.imports.insert(value()?), "duplicate import"),
            "--export" => ensure!(contract.exports.insert(value()?), "duplicate export"),
            "--pdb" => ensure!(pdb.replace(value()?).is_none(), "duplicate --pdb"),
            "--incremental" => contract.incremental = true,
            _ if arg.starts_with('-') => bail!("unknown option {arg}"),
            _ => {
                ensure!(libraries.is_empty(), "direct objects must precede static libraries");
                paths.push(arg);
            }
        }
    }
    if defaults {
        ensure!(
            contract.entry.is_none() && contract.provider.is_none() && previous.is_none() && !libraries.is_empty(),
            "expected default libraries with inferred entry and no retention"
        );
        contract.entry = Some("mainCRTStartup".into());
    } else {
        requests.clear();
    }
    ensure!(contract.entry.is_some() != contract.dll.is_some(), "specify --entry or --dll");
    ensure!(contract.provider.is_none() || contract.dll.is_none(), "DLL imports unsupported");
    ensure!(
        systems.is_empty() || (contract.entry.is_some() && contract.provider.is_none() && contract.imports.is_empty()),
        "mixed import contracts"
    );
    if !contract.exports.is_empty() || !contract.imports.is_empty() {
        let (name, symbols) = if let Some(dll) = &contract.dll {
            (dll, &contract.exports)
        } else {
            (contract.provider.as_ref().context("missing --provider")?, &contract.imports)
        };
        let bytes = fs::read(library.context("missing --implib")?)?;
        let names = implib::bindings(&bytes, name).context("checking import library")?;
        ensure!(names.iter().eq(symbols.iter()), "import library binding set or order");
        if contract.provider.is_some() {
            contract.providers.push(Provider { dll: name.clone(), names });
        }
    } else {
        ensure!(library.is_none(), "unexpected import library");
    }
    let roots = contract.entry.iter().chain(&contract.exports).map(String::as_str).collect::<Vec<_>>();
    let direct = paths.len();
    let current = archive::select(paths, &libraries, &roots, defaults)?;
    contract.movable = contract.incremental && !libraries.is_empty();
    let selected = current.bytes.len() - direct;
    let objects = if let Some((now, old)) = previous {
        ensure!(
            contract.movable && contract.entry.is_some() && !lld,
            "retention needs a Bald incremental EXE with archives"
        );
        archive::retained(&current, (&now, &old), &libraries, &roots)?
    } else {
        current
    };
    let retained = objects.bytes.len() - direct - selected;
    let mut inputs = Inputs::read(&objects.bytes, direct, &requests)?;
    if lld {
        // The Microsoft-style LLVM driver visits regular contributions
        // before COMDATs with the same name in the same object.
        inputs.parts.sort_by_key(|part| (part.name, part.id.0, part.comdat));
    }
    ensure!(!icf || contract.gc, "--icf requires --ref");
    let (dead, folded) = if contract.gc {
        ensure!(defaults && !contract.incremental, "--ref requires fresh console defaults");
        inputs.optimize(icf)?
    } else {
        (0, 0)
    };
    if lld && icf {
        inputs.pool_strings()?;
    }
    let required = inputs.imports();
    let mut seen = BTreeSet::new();
    for (dll, path) in systems {
        ensure!(seen.insert(dll.to_ascii_lowercase()), "duplicate DLL provider");
        let mut names = implib::bindings(&fs::read(path)?, &dll)?;
        if defaults {
            inputs.check_provider(&names)?;
        }
        names.retain(|name| required.contains(name.as_str()) || required.contains(format!("__imp_{name}").as_str()));
        ensure!(!names.is_empty(), "unused provider {dll}");
        contract.providers.push(Provider { dll, names });
    }

    let skipped = objects.skipped;
    let dll = contract.dll.is_some();
    let raw = fs::read(&path)?;
    let mut image = Image::parse(&raw, dll, if dll { 0x180000000 } else { 0x140000000 })?;
    let debug = pdb.map(|path| pdb::Request { path, objects: objects.sources, raw: &raw });
    ensure!(debug.is_some() || (!inputs.codeview && image.dirs[6] == (0, 0)), "debug link requires --pdb");
    let count = image.check(&contract, &inputs, debug.as_ref()).with_context(|| format!("checking {path}"))?;
    let fields: usize = inputs.parts.iter().map(Part::field_count).sum();
    println!(
        "validated AMD64 PE {path} objects={} extracted={selected} skipped={skipped} retained={retained} contributions={} discarded={} fields={fields} imports={} exports={} dir64={count} unwind={} tls={} defaults={} aliases={} constructors={} dead={dead} folded={folded} pdb={}",
        objects.bytes.len(),
        inputs.parts.len(),
        inputs.discarded,
        contract.providers.iter().map(|p| p.names.len()).sum::<usize>(),
        contract.exports.len(),
        image.dirs[3].1 / 12,
        image.dirs[9].1 / 40,
        requests.len(),
        inputs.aliases,
        inputs.constructors,
        usize::from(debug.is_some())
    );
    Ok(())
}

impl Image {
    fn next_literal(&self, name: &str, pad: u8) -> Result<usize> {
        let start = self.after(name)?;
        let s = self.section(name)?;
        let i = s.bytes[start - s.start..]
            .iter()
            .position(|&b| b != pad)
            .with_context(|| format!("no literal after {start:#x} in {name}"))?;
        Ok(start + i)
    }

    // A patch can put a restored function after the import thunks and
    // move its unwind bytes to another gap. Locate both from object
    // literals alone, before reading the PDB or any relocation values.
    fn moved(&mut self, part: &Part<'_>) -> Result<usize> {
        let (name, pad) = if part.kind() == ".text" { (".text", 0xcc) } else { (".rdata", 0) };
        let section = self.section(name)?;
        let (offset, key) = part.interior_literal(pad).context("no movable literal bytes")?;
        let mut candidates = section
            .bytes
            .get(offset..)
            .context("literal offset")?
            .windows(key.len())
            .enumerate()
            .step_by(part.alignment)
            .filter(|(i, w)| {
                *w == key
                    && section.bytes.get(*i..*i + part.len).is_some_and(|bytes| part.check_literals(bytes).is_ok())
            });
        let (i, _) = candidates.next().context("missing movable literal bytes")?;
        ensure!(candidates.next().is_none(), "ambiguous movable literal bytes");
        let at = section.start + i;
        self.claim(name, at, part.len)?;
        Ok(at)
    }

    fn place(&mut self, part: &Part<'_>, incremental: bool) -> Result<usize> {
        let kind = part.kind();
        let out = match kind {
            ".xdata" => ".rdata",
            ".bss" => ".data",
            _ => kind,
        };
        let next = self.after(out)?;
        let pad = if out == ".text" { 0xcc } else { 0 };
        // Incremental BSS is a single trailing contribution. Its end,
        // not a reference to _tls_index, fixes its position.
        let at = if incremental && kind == ".bss" {
            let data = self.section(out)?;
            data.start + data.bytes.len().checked_sub(part.len).context("BSS too large")?
        } else if incremental && next != self.section(out)?.start && !matches!(kind, ".pdata" | ".tls") {
            if let Some(anchor) = part.anchor(pad) {
                self.next_literal(out, pad)?.checked_sub(anchor).context("anchor underflow")?
            } else if let Some((offset, literal)) = part.interior_literal(pad) {
                let section = self.section(out)?;
                let start = next.next_multiple_of(part.alignment);
                let candidates = section.bytes.get(start - section.start + offset..).context("literal range")?;
                let mut matches = candidates
                    .windows(literal.len())
                    .enumerate()
                    .step_by(part.alignment)
                    .filter(|(_, bytes)| *bytes == literal);
                let (gap, _) = matches.next().context("missing interior literal bytes")?;
                ensure!(matches.next().is_none(), "ambiguous interior literal");
                start + gap
            } else {
                // Dense literal pools can include an empty string or a
                // pointer table. No field value may choose a gap for them.
                next.next_multiple_of(part.alignment)
            }
        } else {
            next.next_multiple_of(part.alignment)
        };
        ensure!(at >= next && at.is_multiple_of(part.alignment), "contribution order or alignment");
        self.claim(out, at, part.len)?;
        part.check_literals(self.bytes(at, part.len)?)?;
        Ok(at)
    }

    fn check(&mut self, c: &Contract, inputs: &Inputs<'_>, debug: Option<&pdb::Request<'_>>) -> Result<usize> {
        let mut places = BTreeMap::<Id, usize>::new();
        let place = |image: &mut Self, kind: &str, places: &mut BTreeMap<Id, usize>| -> Result<()> {
            for part in inputs.parts.iter().filter(|p| p.kind() == kind && p.pooled.is_none()) {
                let placement = if c.movable && (kind == ".text" || (kind == ".xdata" && part.comdat)) {
                    image.moved(part)
                } else {
                    image.place(part, c.incremental)
                };
                let at = placement.with_context(|| format!("{:?} {}", part.id, part.name))?;
                places.insert(part.id, at);
            }
            Ok(())
        };
        for kind in [".text", ".data", ".bss", ".rdata", ".tls"] {
            place(self, kind, &mut places)?;
        }
        if inputs.pool_size != 0 {
            let start = self.after(".rdata")?;
            self.claim(".rdata", start, inputs.pool_size)?;
            for p in &inputs.parts {
                if let Some(offset) = p.pooled {
                    p.check_literals(self.bytes(start + offset, p.len)?)?;
                    places.insert(p.id, start + offset);
                }
            }
        }
        let debug = debug.map(|r| pdb::Debug::read(self, r.raw, &r.path, &r.objects)).transpose()?;
        let slots = self.imports(&c.providers, inputs.imports(), c.gc)?;
        place(self, ".xdata", &mut places)?;
        if let Some(section) = self.sections.get(".CRT") {
            let size = 8 * (4 + inputs.constructors);
            let reserve = section.bytes.len().checked_sub(size).context("short CRT array")?;
            ensure!(reserve == 0 || (c.incremental && reserve == 256), "CRT extent");
            let mut at = section.start;
            for p in inputs.parts.iter().filter(|p| p.kind() == ".CRT") {
                // A reserved run of null pointers precedes the end marker.
                // Its length follows from section extent, never from a VA.
                if p.name == ".CRT$XCZ" {
                    at += reserve;
                }
                self.claim(".CRT", at, 8)?;
                p.check_literals(self.bytes(at, 8)?)?;
                places.insert(p.id, at);
                at += 8;
            }
            ensure!(at == self.after(".CRT")? && at == self.section(".CRT")?.start + size + reserve, "CRT bounds");
        } else {
            ensure!(inputs.parts.iter().all(|p| p.kind() != ".CRT"), "missing CRT array");
        }
        let mut records = Vec::new();
        for part in inputs.parts.iter().filter(|p| p.kind() == ".pdata") {
            records.push((part.function_start(&places)?, part));
        }
        records.sort_by_key(|r| r.0);
        for (_, part) in records {
            places.insert(part.id, self.place(part, c.incremental)?);
        }
        if let Some(debug) = debug {
            debug.ranges(self, inputs, &places)?;
        }
        let mut defs = inputs.definitions(&places)?;
        if let Some(name) = &c.entry {
            ensure!(
                defs.get(name.as_str()) == Some(&self.entry) && self.in_section(".text", self.entry),
                "entry point {name}"
            );
        } else {
            ensure!(self.entry == 0, "expected /noentry");
        }
        self.exports(c.dll.as_deref(), &c.exports, &defs)?;

        defs.extend(slots.iter().map(|(k, v)| (k.as_str(), *v)));
        let check_fields = |image: &Self| {
            inputs.check_fields(image.base, &places, &defs, |at, n| {
                Ok(if n == 8 { image.read::<8>(at)? } else { image.read::<4>(at)? } as u64)
            })
        };
        let expected = check_fields(self)?;
        self.tls(&defs, inputs, &expected)?;
        let count = expected.len();
        self.rebase(expected)?;
        let moved = check_fields(self).context("after rebasing")?;
        self.tls(&defs, inputs, &moved).context("rebased TLS")?;
        self.unwind(inputs, &places)?;
        self.padding()?;
        Ok(count)
    }

    fn in_section(&self, name: &str, rva: usize) -> bool {
        self.sections.get(name).is_some_and(|s| (s.start..s.start + s.bytes.len()).contains(&rva))
    }

    fn unwind(&self, inputs: &Inputs<'_>, places: &BTreeMap<Id, usize>) -> Result<()> {
        let size: usize = inputs.parts.iter().filter(|p| p.kind() == ".pdata").map(|p| p.len).sum();
        let start = if size == 0 { 0 } else { self.section(".pdata")?.start };
        ensure!(self.dirs[3] == (start, size), "exception directory extent");
        let mut prev = 0;
        for at in (start..start + size).step_by(12) {
            let begin = self.read::<4>(at)?;
            let end = self.read::<4>(at + 4)?;
            let unwind = self.read::<4>(at + 8)?;
            ensure!(
                prev <= begin && begin < end && self.in_section(".text", begin) && self.in_section(".text", end - 1),
                "runtime function range"
            );
            ensure!(
                unwind.is_multiple_of(4)
                    && inputs
                        .parts
                        .iter()
                        .any(|p| p.kind() == ".xdata" && (places[&p.id]..places[&p.id] + p.len).contains(&unwind)),
                "unwind info RVA"
            );
            prev = end;
        }
        Ok(())
    }

    fn tls(&self, defs: &BTreeMap<&str, usize>, inputs: &Inputs<'_>, fixups: &BTreeMap<usize, u64>) -> Result<()> {
        let Some(&dir) = defs.get("_tls_used") else {
            ensure!(self.dirs[9] == (0, 0) && !self.sections.contains_key(".tls"), "unexpected TLS");
            return Ok(());
        };
        ensure!(self.dirs[9] == (dir, 40) && self.in_section(".rdata", dir), "TLS directory");
        let align =
            inputs.parts.iter().filter(|p| p.kind() == ".tls").map(|p| p.alignment).max().context("no TLS template")?;
        let template = self.section(".tls")?;
        let va = |at| -> Result<usize> { self.read::<8>(at)?.checked_sub(self.base as usize).context("TLS VA") };
        let index = va(dir + 16)?;
        let callbacks = va(dir + 24)?;
        ensure!(
            va(dir)? == template.start && va(dir + 8)? == template.start + template.bytes.len() - 1,
            "TLS template bounds"
        );
        ensure!(
            self.in_section(".data", index) && defs.get("_tls_index") == Some(&index) && self.read::<4>(index)? == 0,
            "TLS index"
        );
        ensure!(
            fixups.contains_key(&callbacks)
                && self.in_section(".rdata", callbacks)
                && self.in_section(".text", va(callbacks)?)
                && self.read::<8>(callbacks + 8)? == 0,
            "TLS callback"
        );
        ensure!(
            self.read::<4>(dir + 32)? == 0 && self.read::<4>(dir + 36)? == (1 + align.ilog2() as usize) << 20,
            "TLS alignment or zero fill"
        );
        Ok(())
    }
}
