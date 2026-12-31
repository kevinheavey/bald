//! Attach explicit, versioned contracts to a translated library. Keep
//! proof code out of the compatibility rules. A stale signature, changed
//! source or unexpected file must not turn a proof request into a no-op.
use crate::{reports::digest, reports::digest_bytes};
use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};
use syn::{spanned::Spanned, visit::Visit};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    package: String,
    original_sha256: String,
    translated_sha256: String,
    imports: Vec<String>,
    functions: Vec<Contract>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Contract {
    signature: String,
    #[serde(default)]
    total: bool,
    clauses: Vec<String>,
}

pub struct Bundle {
    manifest: Manifest,
    manifest_hash: String,
    files: BTreeMap<PathBuf, Vec<u8>>,
}

fn ident(text: &str) -> bool {
    text.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        && text.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

fn module(path: &Path) -> Result<&str> {
    let name = path.file_stem().and_then(|x| x.to_str()).context("invalid proof module name")?;
    ensure!(
        ident(name) && path.extension().is_some_and(|ext| ext == "antt"),
        "expected a named .antt module: {}",
        path.display()
    );
    Ok(name)
}

impl Bundle {
    pub fn load(path: &Path) -> Result<Self> {
        let mut manifest = None;
        let mut files = BTreeMap::new();
        for entry in fs::read_dir(path).with_context(|| format!("reading contracts at {}", path.display()))? {
            let entry = entry?;
            let name = entry.file_name();
            let kind = entry.file_type()?;
            match name.to_str() {
                Some("contracts.json") if kind.is_file() => manifest = Some(fs::read(entry.path())?),
                Some("LICENSE") if kind.is_file() => {
                    files.insert(PathBuf::from("LICENSE.contracts"), fs::read(entry.path())?);
                }
                Some("specs" | "proofs") if kind.is_dir() => {
                    for file in fs::read_dir(entry.path())? {
                        let file = file?;
                        let relative = PathBuf::from(&name).join(file.file_name());
                        ensure!(file.file_type()?.is_file(), "not a regular proof file: {}", relative.display());
                        ensure!(
                            module(&relative)? != "Lib" || name != "proofs",
                            "proofs/Lib.antt is generated; use a named proof module"
                        );
                        files.insert(relative, fs::read(file.path())?);
                    }
                }
                _ => anyhow::bail!("unexpected contract bundle entry: {}", entry.path().display()),
            }
        }
        let bytes = manifest.context("missing contracts.json")?;
        let manifest: Manifest = serde_json::from_slice(&bytes).context("reading contracts.json")?;
        ensure!(!manifest.functions.is_empty(), "empty contracts.json functions");
        Ok(Self { manifest, manifest_hash: digest_bytes(&bytes), files })
    }

    pub fn package(&self) -> &str {
        &self.manifest.package
    }

    pub fn apply(&self, stage: &Path, original: &Path, env: &BTreeMap<String, String>, typed: &str) -> Result<Value> {
        let src = stage.join("src");
        let old = src.join("lib.rs");
        let new = src.join("lib.rt");
        ensure!(!new.try_exists()?, "existing lib.rt conflicts with contracts");
        let source = fs::read_to_string(&old)?;
        let m = &self.manifest;
        ensure!(
            digest(&original.join("lib.rs"))? == m.original_sha256,
            "original library changed under contracts for {}",
            m.package
        );
        ensure!(
            digest_bytes(source.as_bytes()) == m.translated_sha256,
            "translated library changed under contracts for {}",
            m.package
        );
        let annotated = annotate(&source, m, |at| {
            let fact = format!("def\t{}:{at}", old.display());
            typed.lines().filter(|line| *line == fact).count() == 1
        })?;
        fs::write(&new, &annotated)?;
        fs::remove_file(&old)?;
        // The front-end probe cannot parse ghost syntax as a Rust token stream.
        // Use the exact environment collected *before* annotating the source.
        crate::save_json(&stage.join("contract-env.json"), &json!(env))?;
        let mut hashes = BTreeMap::new();
        for (name, data) in &self.files {
            let path = stage.join(name);
            ensure!(!path.try_exists()?, "proof file collision: {}", name.display());
            fs::create_dir_all(path.parent().unwrap())?;
            fs::write(path, data)?;
            hashes.insert(name, digest_bytes(data));
        }
        Ok(json!({
            "classification":"manual","rule":"explicit-contracts",
            "manifest_sha256":self.manifest_hash,"original_sha256":m.original_sha256,
            "translated_sha256":m.translated_sha256,"annotated_sha256":digest_bytes(annotated.as_bytes()),
            "files":hashes,"functions":m.functions.iter().map(|f|&f.signature).collect::<Vec<_>>(),
            "dialect":"Rust","verification":"requires a Rattle build"
        }))
    }
}

// The bodies are never supplied by the bundle. Only insert annotations at
// functions in the syntax tree. Do not match comments, strings or macro text.
#[derive(Default)]
struct Sites(Vec<(usize, usize, usize, bool)>);
impl Sites {
    fn add(&mut self, vis: &syn::Visibility, sig: &syn::Signature, body: &syn::Block) {
        let start = match vis {
            syn::Visibility::Inherited => sig.span(),
            _ => vis.span(),
        }
        .byte_range()
        .start;
        self.0.push((
            start,
            body.brace_token.span.open().byte_range().start,
            sig.ident.span().byte_range().start,
            sig.unsafety.is_some(),
        ));
    }
}
impl<'ast> Visit<'ast> for Sites {
    fn visit_item_fn(&mut self, f: &'ast syn::ItemFn) {
        self.add(&f.vis, &f.sig, &f.block);
    }
    fn visit_impl_item_fn(&mut self, f: &'ast syn::ImplItemFn) {
        self.add(&f.vis, &f.sig, &f.block);
    }
}

fn single(s: &str) -> bool {
    // Every line must end in ordinary tokenization. In particular a string
    // opened inside a clause could otherwise consume its closing brace.
    !s.trim().is_empty()
        && !s.contains(['{', '}', ';', '"', '\\'])
        && !s.chars().any(char::is_control)
        && !["//", "/*", "*/", "--"].iter().any(|delimiter| s.contains(delimiter))
}

fn check_clause(clause: &str, is_unsafe: bool) -> Result<()> {
    let (prefix, body) = clause.split_once(" {").context("expected a contract clause")?;
    ensure!(single(prefix) && body.strip_suffix('}').is_some_and(single), "invalid contract clause {clause}");
    match prefix {
        "ensures" | "ensures*" | "panics_only_if" | "total_if" => Ok(()),
        "requires" | "requires*" if is_unsafe => Ok(()),
        _ if is_unsafe && prefix.strip_prefix("ghost ").and_then(|s| s.strip_suffix(':')).is_some_and(ident) => Ok(()),
        _ => anyhow::bail!("unsupported clause or added precondition on safe code: {prefix}"),
    }
}

fn annotate(source: &str, m: &Manifest, active: impl Fn(usize) -> bool) -> Result<String> {
    // syn strips a BOM while the compiler adapter reports positions in
    // original file bytes. Map only the compiler lookup back to that file.
    let body = source.strip_prefix('\u{feff}').unwrap_or(source);
    let shift = source.len() - body.len();
    let source = body;
    let tree = syn::parse_file(source)?;
    ensure!(tree.shebang.is_none(), "unsupported shebang in contract target");
    let mut all = Sites::default();
    all.visit_file(&tree);
    let mut changes = BTreeMap::new();
    let mut imports = String::new();
    for import in &m.imports {
        ensure!(
            single(import) && (import.starts_with("from ") || import.starts_with("use ")),
            "invalid ghost import: {import}"
        );
        imports.push_str(&format!("ghost {{ {import} }};\n"));
    }
    for contract in &m.functions {
        let mut sites = all
            .0
            .iter()
            .filter(|&&(lo, hi, _, _)| source.get(lo..hi).is_some_and(|s| s.trim_end() == contract.signature));
        let &(lo, hi, at, is_unsafe) =
            sites.next().with_context(|| format!("no function matches {}", contract.signature))?;
        ensure!(
            sites.next().is_none() && !changes.contains_key(&hi),
            "ambiguous or repeated signature {}",
            contract.signature
        );
        ensure!(active(at + shift), "contract target missing or repeated in compiler output: {}", contract.signature);
        ensure!(contract.total || !contract.clauses.is_empty(), "empty contract");
        let indent = source[..lo].rsplit('\n').next().filter(|s| s.trim().is_empty()).unwrap_or("");
        if contract.total {
            changes.insert(lo, format!("#[total]\n{indent}"));
        }
        let mut text = String::from("\n");
        for clause in &contract.clauses {
            check_clause(clause, is_unsafe)?;
            text.push_str(indent);
            text.push_str("    ");
            text.push_str(clause);
            text.push('\n');
        }
        text.push_str(indent);
        changes.insert(hi, text);
    }
    let mut out = source.to_owned();
    for (at, text) in changes.into_iter().rev() {
        out.insert_str(at, &text);
    }
    // Keep any crate-level attributes and inner documentation first.
    let first = tree.items.first().context("empty contract target")?.span().byte_range().start;
    ensure!(out.is_char_boundary(first), "invalid contract import position");
    out.insert_str(first, &imports);
    out.insert_str(0, "#![dialect(Rust)]\n");
    Ok(out)
}

// Combine generated and hand-written proofs without letting either overwrite
// another. Rattle expects a single entry module plus optional Invariants.antt.
pub fn index(stage: &Path, id: &str) -> Result<()> {
    let proofs = stage.join("proofs");
    let range_index = stage.join(crate::range_index::MANIFEST).try_exists()?;
    if range_index {
        fs::create_dir_all(&proofs)?;
    }
    if !proofs.is_dir() {
        return Ok(());
    }
    let mut modules = BTreeSet::new();
    for e in fs::read_dir(&proofs)? {
        let path = e?.path();
        let name = module(&path)?;
        ensure!(name != "Lib", "refuse to overwrite proof index");
        if name != "Invariants" {
            modules.insert(name.to_owned());
        }
    }
    let mut index = String::new();
    let raw = modules.contains("RawFunctions") && stage.join("src/__rattle_raw.rt").is_file();
    if range_index || raw || modules.contains("CallbackFunctions") && stage.join("src/__rattle_callback.rt").is_file() {
        index.push_str("pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic\n");
    }
    for m in &modules {
        index.push_str(&format!("pub mod {m}\n"));
    }
    for m in &modules {
        if raw && m == "RawLaws" {
            continue;
        }
        index.push_str(&format!("pub from Rattle.{id}.crate.proofs.{m} use *\n"));
    }
    fs::write(proofs.join("Lib.antt"), index)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn spec(text: &str, sig: &str, clauses: &[&str]) -> Value {
        let sha = digest_bytes(text.as_bytes());
        json!({
            "package":"sample","original_sha256":sha,"translated_sha256":sha,
            "imports":["from native.List use length"],
            "functions":[{"signature":sig,"clauses":clauses,"total":true}]
        })
    }

    #[test]
    fn insertions_preserve_bodies_and_require_unambiguous_live_targets() -> Result<()> {
        let sig = "pub unsafe fn take(self, n:u32) -> u32";
        let body = "{ /* ϕ */ n }";
        let text = format!(
            r#"//! Library.
#![allow(dead_code)]
struct Example;
const WORD: &str="{sig}";
macro_rules! duplicate {{() => {{ {sig} {body} }} }}
impl Example {{
    #[inline]
    {sig} {body}
}}
"#
        );
        let manifest = spec(&text, sig, &["requires { n < 4 }", "ensures { result ≡ n }"]);
        let call = |text: &str, m: Value, active: bool| -> Result<String> {
            annotate(text, &serde_json::from_value(m)?, |_| active)
        };
        let out = call(&text, manifest.clone(), true)?;
        assert!(out.starts_with(
            "#![dialect(Rust)]\n//! Library.\n#![allow(dead_code)]\nghost { from native.List use length };\n"
        ));
        assert!(out.contains(&format!("#[inline]\n    #[total]\n    {sig} \n        requires {{ n < 4 }}\n        ensures {{ result ≡ n }}\n    {body}")));
        assert_eq!(out.matches(sig).count(), 3);
        assert_eq!(out.matches(body).count(), 2);
        assert!(call(&text, manifest.clone(), false).is_err());
        for original in [format!("\u{feff}{text}"), text.replace('\n', "\r\n")] {
            let at = original.rfind("fn take").unwrap() + 3;
            let checked = annotate(&original, &serde_json::from_value(manifest.clone())?, |pos| pos == at)?;
            assert!(checked.contains(&format!("{sig} \n        requires {{ n < 4 }}")));
            assert_eq!(checked.matches(body).count(), 2);
        }
        assert!(call(&format!("{text}\nimpl Another {{ {sig} {body} }}"), manifest.clone(), true).is_err());
        assert!(call(&text.replace("    #[inline]\n    pub unsafe", "    pub"), manifest.clone(), true).is_err());
        let mut repeated = manifest.clone();
        repeated["functions"] = json!([manifest["functions"][0], manifest["functions"][0]]);
        assert!(call(&text, repeated, true).is_err());
        let safe = "pub fn answer() -> u32";
        for clause in [
            "requires { ⊥ }",
            "requires* { any }",
            "ghost models: { Model }",
            "ensures { tt } {0}",
            "ensures { tt }\n#[unconfined]",
            "ensures { tt // }",
            "ensures { \" }",
            "ensures {  }",
            "unknown { tt }",
        ] {
            assert!(call(&format!("{safe} {{3}}"), spec("", safe, &[clause]), true).is_err(), "{clause}");
        }
        for import in ["use bad }; fn change() {", "use bad\n#[cfg(test)]", "use \"", "other"] {
            let mut invalid = manifest.clone();
            invalid["imports"] = json!([import]);
            assert!(call(&text, invalid, true).is_err());
        }
        Ok(())
    }

    #[test]
    fn proof_generation_checks_source_versions_and_compiler_ownership() -> Result<()> {
        use crate::{
            emit,
            graph::{Graph, Package},
            resolve::Resolver,
        };
        let graph = Graph::new();
        let resolver = Resolver::new(&graph)?;
        let home = tempfile::tempdir()?;
        let src = home.path().join("inputs");
        let out = home.path().join("output");
        let dir = home.path().join("contract");
        fs::create_dir_all(dir.join("proofs"))?;
        fs::create_dir(&src)?;
        fs::create_dir(&out)?;
        let p = Package {
            src: src.clone(),
            cargo_env: BTreeMap::from([("CARGO_PKG_NAME".into(), "sample".into())]),
            edition: "2024".into(),
            ..Default::default()
        };
        let start = "pub fn answer() -> u32";
        let input = format!("{start} {{ 42 }}\n");
        let names = "pub const PACKAGE: &str=env!(\"CARGO_PKG_NAME\");\n";
        let actual = format!("{names}{input}");
        let plan = dir.join("contracts.json");
        let clean = spec(&actual, start, &["ensures { result ≡ 42 }"]);
        let run = |text: &str, m: &Value| -> Result<_> {
            fs::write(src.join("lib.rs"), text)?;
            fs::write(&plan, serde_json::to_vec(m)?)?;
            let bundle = Bundle::load(&dir)?;
            emit::generate_with_contracts(&out, "sample", &p, &BTreeMap::new(), &resolver, Some(&bundle), &mut vec![])
        };
        let proof = dir.join("proofs/Answers.antt");
        fs::write(&proof, "mod Answers where\n")?;
        let (label, edits) = run(&actual, &clean)?;
        assert_eq!(edits.last().unwrap()["rule"], "explicit-contracts");
        let staged = out.join(label.trim_start_matches("//"));
        assert!(staged.join("src/lib.rt").is_file());
        assert!(!staged.join("src/lib.rs").exists());
        assert_eq!(fs::read_to_string(src.join("lib.rs"))?, actual);
        assert_eq!(
            fs::read_to_string(staged.join("proofs/Lib.antt"))?,
            "pub mod Answers\npub from Rattle.sample.crate.proofs.Answers use *\n"
        );
        assert!(fs::read_to_string(staged.join("contract-env.json"))?.contains("CARGO_PKG_NAME"));
        assert_eq!(run(&actual, &clean)?.0, label);
        fs::write(&proof, "mod Answers where\n-- changed\n")?;
        assert_ne!(run(&actual, &clean)?.0, label);
        let changed = actual.replace("42", "43");
        assert!(run(&changed, &clean).unwrap_err().to_string().contains("original library changed"));
        let mut stale = clean.clone();
        stale["translated_sha256"] = json!("stale");
        assert!(run(&actual, &stale).unwrap_err().to_string().contains("translated library changed"));
        let disabled = format!("#[cfg(any())]\n{input}");
        assert!(run(&disabled, &spec(&disabled, start, &[])).unwrap_err().to_string().contains("compiler output"));
        fs::write(dir.join("proofs/Lib.antt"), "")?;
        assert!(run(&actual, &clean).is_err());
        Ok(())
    }
}
