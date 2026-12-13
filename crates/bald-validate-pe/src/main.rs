//! Test-time checker for direct-object Windows x64 links.
mod directories;
mod image;
mod pdb;

use anyhow::{Context, Result, bail, ensure};
use bald_validate_coff::{Id, Inputs, Part};
use image::Image;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;

#[derive(Default)]
struct Contract {
    entry: Option<String>,
    dll: Option<String>,
    exports: BTreeSet<String>,
    provider: Option<String>,
    imports: BTreeSet<String>,
    incremental: bool,
}

fn main() -> Result<()> {
    let mut args = std::env::args().skip(1);
    let path = args.next().context(concat!(
        "usage: bald-validate-pe IMAGE (--entry SYMBOL | --dll NAME) [--export NAME] ",
        "[--implib LIB] [--provider DLL --import NAME] [--incremental] [--pdb FILE] OBJECT..."
    ))?;
    let mut library = None;
    let mut contract = Contract::default();
    let mut objects = Vec::new();
    let mut paths = Vec::new();
    let mut pdb = None;
    while let Some(arg) = args.next() {
        let mut value = || {
            args.next()
                .filter(|s| !s.is_empty() && !s.starts_with('-'))
                .with_context(|| format!("missing value for {arg}"))
        };
        match arg.as_str() {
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
                objects.push(fs::read(&arg).with_context(|| format!("reading {arg}"))?);
                paths.push(arg);
            }
        }
    }
    ensure!(contract.entry.is_some() != contract.dll.is_some(), "specify --entry or --dll");
    ensure!(contract.provider.is_none() || contract.dll.is_none(), "DLL imports unsupported");
    if !contract.exports.is_empty() || !contract.imports.is_empty() {
        let (name, symbols) = if let Some(dll) = &contract.dll {
            (dll, &contract.exports)
        } else {
            (contract.provider.as_ref().context("missing --provider")?, &contract.imports)
        };
        let bytes = fs::read(library.context("missing --implib")?)?;
        bald_validate_coff::implib::check(&bytes, name, symbols).context("checking import library")?;
    } else {
        ensure!(library.is_none(), "unexpected import library");
    }
    let inputs = Inputs::parse(&objects)?;
    let dll = contract.dll.is_some();
    let raw = fs::read(&path)?;
    let mut image = Image::parse(&raw, dll, if dll { 0x180000000 } else { 0x140000000 })?;
    let debug = pdb.map(|path| pdb::Request { path, objects: paths, raw: &raw });
    ensure!(debug.is_some() || (!inputs.codeview && image.dirs[6] == (0, 0)), "debug link requires --pdb");
    let count = image.check(&contract, &inputs, debug.as_ref()).with_context(|| format!("checking {path}"))?;
    let fields: usize = inputs.parts.iter().map(Part::field_count).sum();
    println!(
        "validated AMD64 PE {path} objects={} contributions={} discarded={} fields={fields} imports={} exports={} dir64={count} unwind={} tls={} pdb={}",
        objects.len(),
        inputs.parts.len(),
        inputs.discarded,
        contract.imports.len(),
        contract.exports.len(),
        image.dirs[3].1 / 12,
        image.dirs[9].1 / 40,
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
            let anchor = part.anchor(pad).context("no literal anchor for incremental contribution")?;
            self.next_literal(out, pad)?.checked_sub(anchor).context("anchor underflow")?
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
        let mut place = |image: &mut Self, kind: &str| -> Result<()> {
            for part in inputs.parts.iter().filter(|p| p.kind() == kind) {
                let at = image.place(part, c.incremental).with_context(|| format!("{:?} {}", part.id, part.name))?;
                places.insert(part.id, at);
            }
            Ok(())
        };
        for kind in [".text", ".data", ".bss", ".rdata", ".tls", ".pdata"] {
            place(self, kind)?;
        }
        let debug = debug.map(|r| pdb::Debug::read(self, r.raw, &r.path, &r.objects)).transpose()?;
        let slots = self.imports(c.provider.as_deref(), &c.imports, inputs.imports())?;
        self.thunks(&slots)?;
        place(self, ".xdata")?;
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
