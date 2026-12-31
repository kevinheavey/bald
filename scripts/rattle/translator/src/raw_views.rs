//! Translate private, transparent NonNull views of a dynamic object.
//! This pass does not implement ownership. The caller of either unsafe
//! dereference must already hold the corresponding shared or unique borrow.
mod evidence;
mod syntax;
#[cfg(test)]
mod tests;

use crate::{graph::Package, reports::digest_bytes, resolve::Resolver};
use anyhow::{Context, Result, ensure};
use evidence::Evidence;
use serde_json::{Value, json};
use std::{collections::BTreeMap, fs, path::Path};
use syntax::{Borrow, Shape};

const VIEW: &str = include_str!("raw_views/view.rt");
const SPECS: &str = include_str!("raw_views/RawView.antt");
const FUNCTIONS: &str = include_str!("raw_views/RawFunctions.antt");
const LAWS: &str = include_str!("raw_views/RawLaws.antt");
const THIN: &str = include_str!("raw_views/ThinBorrow.antt");
const LICENSE: &str = include_str!("callbacks/LICENSE");

pub(super) struct Validated {
    shape: Shape,
    evidence: Evidence,
}

pub(super) fn stage(src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<Validated> {
    let inspect = |test| evidence::inventory(src, &r.raw_views(id, p, src, test)?);
    let evidence = inspect(p.test)?;
    ensure!(evidence == inspect(!p.test)?, "pointer view uses differ in test mode");
    let file = src.join(&evidence.file);
    let mut source = fs::read_to_string(&file)?;
    let shape = syntax::inspect(&source, &evidence)?;
    let mut files = vec![];
    crate::specialize::files(src, &mut files)?;
    for path in files {
        ensure!(!fs::read_to_string(path)?.contains("__rattle_raw"), "raw view helper collision");
    }
    ensure!(
        !src.join("__rattle_raw").try_exists()?
            && !src.join("__rattle_raw.rs").try_exists()?
            && !src.join("__rattle_raw.rt").try_exists()?,
        "raw view module collision"
    );
    if !shape.sized.is_empty() {
        // In the Rust dialect taking a ?Sized address is unsupported. Narrow
        // only the private constructor that actually takes the address.
        let mir = || -> Result<_> { Ok((r.mir_mode(id, p, src, false)?, r.mir_mode(id, p, src, true)?)) };
        let original = mir()?;
        for (&at, bound) in shape.sized.iter().rev() {
            source.insert_str(at, bound);
        }
        fs::write(&file, source)?;
        ensure!(
            original == mir().context("a pointer constructor requires unsized support")?,
            "sizing the pointer constructor changed Rust MIR"
        );
    }
    Ok(Validated { shape, evidence })
}

// Replace a token once, even if a user's method name happens to be
// another placeholder. Rust and AnTT identifiers have different syntax.
fn fill(input: &str, values: &[(&str, &str)]) -> String {
    let mut output = String::with_capacity(input.len());
    for word in input.split_inclusive(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
        let key = word.trim_end_matches(|c: char| !(c.is_ascii_alphanumeric() || c == '_'));
        output.push_str(values.iter().find(|(k, _)| *k == key).map_or(key, |p| p.1));
        output.push_str(&word[key.len()..]);
    }
    output
}

fn change(text: &mut String, original: &str, replacement: &str) -> Result<()> {
    ensure!(text.matches(original).count() == 1, "pointer declaration changed or ambiguous after Rust validation");
    *text = text.replacen(original, replacement, 1);
    Ok(())
}

fn contract(text: &mut String, method: &Borrow, right: &str) -> Result<()> {
    let rest = method.original.strip_prefix(&method.signature).context("invalid pointer method")?;
    let annotated = format!(
        "#[total]\n    {}
        ghost model: {{ specs.raw_view.Model }}
        requires* {{ specs.raw_view.{right} Self-mir lifetime-{} {}-name self-mir model }}
        ensures* {{ specs.raw_view.fact (result-model ≡ model) }}{rest}",
        method.signature, method.lifetime, method.parameter
    );
    change(text, &method.original, &annotated)
}

fn new_file(path: &Path, text: &str) -> Result<()> {
    ensure!(!path.try_exists()?, "refusing to replace {}", path.display());
    Ok(fs::write(path, text)?)
}

impl Validated {
    pub(super) fn publish(self, src: &Path, id: &str, env: &BTreeMap<String, String>) -> Result<Value> {
        let Self { shape, evidence } = self;
        let root = src.parent().context("pointer module needs package root")?;
        let file = src.join(&evidence.file);
        let source = fs::read_to_string(&file)?;
        let mut text = source.clone();
        let module = "#[dyn_form(crate::__rattle_raw::Wide)]";
        change(&mut text, &shape.declaration, &format!("{module}\n{}", shape.declaration))?;
        contract(&mut text, &shape.read, "shared_word")?;
        contract(&mut text, &shape.write, "borrowed_word")?;
        let lib = src.join("lib.rs");
        let declaration = "\nmod __rattle_raw;\n";
        if lib == file {
            text.push_str(declaration);
        } else {
            fs::write(&lib, fs::read_to_string(&lib)? + declaration)?;
        }
        new_file(&file.with_extension("rt"), &format!("#![dialect(Rust)]\n{text}"))?;
        fs::remove_file(&file)?;
        crate::save_json(&root.join("contract-env.json"), &json!(env))?;
        let names = [
            ("TYPEPATH", evidence.shared.path.as_str()),
            ("POINTERFIELD", shape.pointer.as_str()),
            ("REFNAME", shape.read.name.as_str()),
            ("MUTNAME", shape.write.name.as_str()),
            ("CONVERTNAME", shape.convert.as_str()),
            ("TRANSLATED", id),
        ];
        let native = fill(VIEW, &names);
        new_file(&src.join("__rattle_raw.rt"), &native)?;
        let specs = root.join("specs");
        let proofs = root.join("proofs");
        fs::create_dir_all(&specs)?;
        fs::create_dir_all(&proofs)?;
        new_file(&specs.join("RawView.antt"), SPECS)?;
        let index = specs.join("Lib.antt");
        let base = if index.try_exists()? {
            let content = fs::read_to_string(&index)?;
            ensure!(content == include_str!("callbacks/Lib.antt"), "specification module collision");
            content
        } else {
            String::new()
        };
        // AnTT module declarations precede imports and definitions.
        fs::write(index, format!("pub mod RawView\npub use Rattle.{id}.specs.RawView as raw_view\n{base}"))?;
        let mut functions = fill(FUNCTIONS, &names);
        for method in [&shape.read, &shape.write] {
            functions.push('\n');
            functions.push_str(&fill(THIN, &[("BORROWGOAL", &method.proof), ("POINTEE", &method.parameter)]));
        }
        let laws = fill(LAWS, &names);
        new_file(&proofs.join("RawFunctions.antt"), &functions)?;
        new_file(&proofs.join("RawLaws.antt"), &laws)?;
        if !root.join("LICENSE.callback").try_exists()? {
            new_file(&root.join("LICENSE.raw"), LICENSE)?;
        }
        Ok(json!({"rule":"raw pointer views","classification":"experimental","file":evidence.file,
            "shared":evidence.shared.path,"unique":evidence.unique.path,
            "raw_constructions":evidence.creations.len(),"view_uses":evidence.uses.len(),
            "sized_private_constructors":shape.sized.len(),
            "verification":"Both rustc modes agree on wrapper identities, pointer construction and receivers. Private constructor bounds require identical Rust MIR.",
            "contracts":[shape.read.proof,shape.write.proof],
            "source_sha256":digest_bytes(native.as_bytes()),"specs_sha256":digest_bytes(SPECS.as_bytes()),
            "proofs":{"RawFunctions":digest_bytes(functions.as_bytes()),"RawLaws":digest_bytes(laws.as_bytes())},
            "limit":"Unsafe callers must supply the borrow for the original pointer and dynamic table. The generated package still needs a Rattle verdict."}))
    }
}
