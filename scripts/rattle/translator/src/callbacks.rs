//! Promotion of private, monomorphic structs containing only Rust
//! function pointers. Rattle rejects a borrowed generic table literal.
//! Reuse its callback definitions via a compiler-created table and a
//! zero-byte receiver. Reject uses outside the supported storage, forwarding
//! and field-call patterns. This check does not audit surrounding unsafe code.
mod evidence;
mod lower;
mod signature;
#[cfg(test)]
mod tests;
use crate::{graph::Package, reports::digest_bytes, resolve::Resolver};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

const MODULE: &str = "__rattle_callback";
const RUST: &str = "pub struct Stamp<T>(pub ::core::marker::PhantomData<T>);\n";
const NATIVE: &str = include_str!("callbacks/table.rt");
const SPECS: &str = include_str!("callbacks/Lib.antt");
const FUNCTIONS: &str = include_str!("callbacks/CallbackFunctions.antt");
const LAWS: &str = include_str!("callbacks/CallbackLaws.antt");
const LICENSE: &str = include_str!("callbacks/LICENSE");

pub(crate) struct Validated {
    files: BTreeMap<PathBuf, lower::Checked>,
    changes: Vec<Value>,
}

fn validate_targets(targets: &[(usize, String)], reads: &[(usize, usize)], checked: &evidence::File) -> Result<()> {
    for (site, target) in targets {
        ensure!(checked.target(*site)? == target, "callback target or substitutions changed at {site}");
    }
    for (site, method) in reads {
        ensure!(
            checked.calls.get(site).is_some_and(|sites| sites == &[*method]),
            "callback method resolution changed at {site}"
        );
    }
    Ok(())
}

pub(crate) fn stage(src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<Validated> {
    let inspect = |test| evidence::inventory(src, &r.callback_tables(id, p, src, test)?);
    let first = inspect(p.test)?;
    let second = inspect(!p.test).context("validating alternate callback configuration")?;
    let tables = |items: &evidence::Inventory| {
        items.iter().filter(|(_, f)| !f.tables.is_empty()).map(|(path, _)| path.clone()).collect::<Vec<_>>()
    };
    let paths = tables(&first);
    ensure!(!paths.is_empty(), "no private callback tables to translate");
    ensure!(paths == tables(&second), "callback tables differ in test mode");
    let mut sources = vec![];
    crate::specialize::files(src, &mut sources)?;
    let mut tables = BTreeMap::new();
    for path in &paths {
        let text = fs::read_to_string(src.join(path))?;
        for table in &first[path].tables {
            let name = lower::table_name(&text, table.declaration)?;
            ensure!(tables.insert(name, path).is_none(), "ambiguous callback table name");
        }
    }
    for source in sources {
        let text = fs::read_to_string(&source)?;
        ensure!(
            !text.contains("__rattle_") && !text.contains("__Rattle"),
            "callback helper collision in {}",
            source.display()
        );
        for (name, path) in &tables {
            if source != src.join(path) && text.contains(name.as_str()) {
                lower::exclude(&text, name, "cross-file callback identifier")?;
            }
        }
    }
    for name in [MODULE.to_owned(), format!("{MODULE}.rs"), format!("{MODULE}.rt")] {
        ensure!(!src.join(name).try_exists()?, "callback module collision");
    }
    let mut files = BTreeMap::new();
    let mut alternate = BTreeMap::new();
    let mut changes = vec![];
    for path in paths {
        let a = &first[&path];
        let b = &second[&path];
        ensure!(a.tables == b.tables && a.lifetimes == b.lifetimes, "callback uses or binders differ in test mode");
        let text = fs::read_to_string(src.join(&path))?;
        let output = lower::rewrite(&text, lower::edits(&text, a)?)?;
        let other = lower::rewrite(&text, lower::edits(&text, b)?)?;
        // DefPathHash includes the crate identity. Rustc gives the test
        // harness its own identity. Compare each mode to its own input.
        ensure!(output.reads == other.reads && output.source == other.source, "callback dispatch differs in test mode");
        let targets = output
            .targets
            .iter()
            .chain(&other.targets)
            .map(|(_, target)| target.as_str())
            .collect::<Vec<_>>()
            .join("\n");
        alternate.insert(path.clone(), other.targets);
        changes.push(json!({"rule":"callback tables","classification":"experimental","file":path,
            "tables":a.tables.len(),"bindings":output.targets.len(),"calls":output.reads.len(),
            "promotions":a.tables.iter().map(|t|t.literals.len()).sum::<usize>(),
            "references":a.tables.iter().map(|t|t.references.len()).sum::<usize>(),
            "slots":a.tables.iter().map(|t|t.slots.len()).sum::<usize>(),
            "bindings_sha256":digest_bytes(targets.as_bytes()),
            "verification":"Resolved callback definitions, substitutions and dispatch in Rust library and test modes",
            "limit":"One-word Rattle dyn key. Dispatch cost and downstream callers require separate checks."}));
        fs::write(src.join(&path), &output.source)?;
        files.insert(path, output);
    }
    let root = src.join("lib.rs");
    fs::write(&root, fs::read_to_string(&root)? + &format!("\nmod {MODULE};\n"))?;
    fs::write(src.join(format!("{MODULE}.rs")), RUST)?;
    for mode in [false, true] {
        let checked = inspect(mode).context("rechecking callback signatures and callers")?;
        for (path, output) in &files {
            let targets = if mode == p.test { &output.targets } else { &alternate[path] };
            validate_targets(targets, &output.reads, checked.get(path).context("missing callback delegates")?)?;
        }
    }
    Ok(Validated { files, changes })
}

impl Validated {
    pub fn publish(mut self, src: &Path, id: &str) -> Result<Vec<Value>> {
        for (path, checked) in self.files {
            let file = src.join(path);
            let mut text = fs::read_to_string(&file)?;
            for (rust, native) in checked.replacements {
                ensure!(text.matches(&rust).count() == 1, "validated callback body was changed or duplicated");
                text = text.replacen(&rust, &native, 1);
            }
            fs::write(file, text)?;
        }
        let temporary = src.join(format!("{MODULE}.rs"));
        ensure!(fs::read_to_string(&temporary)? == RUST, "callback validation module changed");
        fs::remove_file(temporary)?;
        fs::write(src.join(format!("{MODULE}.rt")), NATIVE)?;
        let root = src.parent().context("missing package directory")?;
        let specs = root.join("specs");
        let proofs = root.join("proofs");
        fs::create_dir(&specs).context("callback spec module collision")?;
        fs::create_dir_all(&proofs)?;
        fs::write(specs.join("Lib.antt"), SPECS)?;
        fs::write(root.join("LICENSE.callback"), LICENSE)?;
        let mut hashes = BTreeMap::new();
        for (module, source) in [("CallbackFunctions", FUNCTIONS), ("CallbackLaws", LAWS)] {
            let file = proofs.join(format!("{module}.antt"));
            ensure!(!file.try_exists()?, "callback proof module collision");
            let proof = source.replace("Rattle.TRANSLATED.", &format!("Rattle.{id}."));
            hashes.insert(module, digest_bytes(proof.as_bytes()));
            fs::write(file, proof)?;
        }
        self.changes.push(json!({"kind":"native callback key","module":MODULE,
            "source_sha256":digest_bytes(NATIVE.as_bytes()),"specs_sha256":digest_bytes(SPECS.as_bytes()),
            "proofs":hashes,"requires":"Rattle theorem, typing and verdict checks"}));
        Ok(self.changes)
    }
}
