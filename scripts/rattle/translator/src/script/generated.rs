//! Expand Cargo build outputs only after witnessing the exact inputs.
//! Each call gets its own copy in a private OUT_DIR. A different call
//! reading the same path cannot vouch for a shadowed or inactive one.
use super::{Edits, Output, Package, locations::location_dependent, replace, templates};
use crate::{expansion::tokens, reports::digest_bytes, resolve::Resolver};
use anyhow::{Context, Result, bail, ensure};
use proc_macro2::{Group, Span};
use serde_json::{Value, json};
use std::{
    fs,
    ops::Range,
    path::{Path, PathBuf},
};
use syn::{Expr, Token, punctuated::Punctuated, spanned::Spanned, visit::Visit};

#[cfg(test)]
mod tests;

struct Call {
    mac: syn::Macro,
    span: Span,
    code: bool,
}
#[derive(Default)]
struct Includes {
    direct: Vec<Call>,
    rules: Vec<syn::ItemMacro>,
    unsupported: bool,
}
impl<'a> Visit<'a> for Includes {
    fn visit_item_macro(&mut self, item: &'a syn::ItemMacro) {
        if !item.mac.tokens.to_string().contains("OUT_DIR") {
            return syn::visit::visit_item_macro(self, item);
        }
        if item.mac.path.is_ident("include") && item.attrs.is_empty() && item.ident.is_none() {
            self.direct.push(Call { mac: item.mac.clone(), span: item.span(), code: true });
        } else if item.mac.path.is_ident("macro_rules") && item.attrs.is_empty() && item.ident.is_some() {
            self.rules.push(item.clone());
        } else {
            self.unsupported = true;
        }
    }
    fn visit_macro(&mut self, m: &'a syn::Macro) {
        if m.tokens.to_string().contains("OUT_DIR") {
            if m.path.is_ident("include_str") {
                self.direct.push(Call { mac: m.clone(), span: m.span(), code: false });
            } else {
                self.unsupported = true;
            }
        }
    }
}

// Only an unexported, empty-argument, single-arm definition. The include
// must itself be an item, never matcher input, a repetition, a nested macro
// or a token consumed by e.g. stringify!.
fn transcriber(source: &str, item: syn::ItemMacro) -> Result<(String, Group, Vec<Call>)> {
    let (group, _, syntax) = templates::fixed_items(&item).context("unsupported OUT_DIR macro transcriber")?;
    let mut calls = vec![];
    for declaration in syntax.items {
        if !source[declaration.span().byte_range()].contains("OUT_DIR") {
            continue;
        }
        let syn::Item::Macro(m) = declaration else { bail!("expected an OUT_DIR item") };
        ensure!(
            m.mac.path.is_ident("include") && m.attrs.is_empty() && m.ident.is_none(),
            "unsupported OUT_DIR macro item"
        );
        calls.push(Call { span: m.span(), mac: m.mac, code: true });
    }
    ensure!(!calls.is_empty(), "no direct OUT_DIR includes in transcriber");
    Ok((item.ident.context("unnamed macro")?.to_string(), group, calls))
}

fn generated_path(m: &syn::Macro) -> Result<(String, Range<usize>)> {
    let expr = m.parse_body::<Expr>()?;
    let Expr::Macro(c) = expr else { bail!("expected concat! for OUT_DIR") };
    ensure!(c.mac.path.is_ident("concat"), "expected concat! for OUT_DIR");
    let args = c.mac.parse_body_with(Punctuated::<Expr, Token![,]>::parse_terminated)?;
    let mut args = args.iter();
    let Some(Expr::Macro(e)) = args.next() else { bail!("expected env! for OUT_DIR") };
    ensure!(
        e.mac.path.is_ident("env") && e.mac.parse_body::<syn::LitStr>()?.value() == "OUT_DIR",
        "expected env!(OUT_DIR)"
    );
    let first = args.clone().next().context("expected OUT_DIR suffix")?.span().byte_range().start;
    let last = args.clone().next_back().context("expected OUT_DIR suffix")?.span().byte_range().end;
    let mut tail = String::new();
    for arg in args {
        let Expr::Lit(syn::ExprLit { lit: syn::Lit::Str(s), .. }) = arg else { bail!("dynamic OUT_DIR suffix") };
        tail.push_str(&s.value());
    }
    Ok((tail.strip_prefix('/').context("missing OUT_DIR separator")?.into(), first..last))
}

struct Witness {
    path: PathBuf,
    key: String,
    data: String,
}

#[derive(Default)]
struct Plan {
    definitions: Vec<templates::Change>,
    inputs: Vec<Witness>,
    changes: Vec<Value>,
}

#[derive(Default)]
struct FileEdits {
    actual: Edits,
    trial: Edits,
}

fn generated_code(data: &str, name: &str, template: bool) -> Result<()> {
    let parsed = syn::parse_file(data)?;
    ensure!(parsed.attrs.is_empty() && parsed.shebang.is_none(), "generated inner attributes");
    let tokens = data.parse().map_err(|_| anyhow::anyhow!("invalid generated tokens"))?;
    ensure!(!location_dependent(tokens, true), "nested or location-dependent generated code in {name}");
    // A dollar token would be interpreted as part of the surrounding
    // transcriber. A generated module must have its complete body here.
    if template {
        ensure!(!data.contains('$'), "generated macro bindings in {name}");
        fn inert(items: &[syn::Item]) -> bool {
            items.iter().all(|item| match item {
                syn::Item::Mod(m) => m.content.as_ref().is_some_and(|(_, items)| inert(items)),
                syn::Item::Use(_) | syn::Item::Const(_) | syn::Item::Type(_) => true,
                _ => false,
            })
        }
        ensure!(inert(&parsed.items), "unsupported generated items in a macro");
    }
    Ok(())
}

impl Plan {
    fn file(&mut self, text: &str, output: &Output, file: &Path) -> Result<FileEdits> {
        let mut inc = Includes::default();
        inc.visit_file(&syn::parse_file(text)?);
        ensure!(!inc.unsupported, "unsupported OUT_DIR macro");
        let mut edits = FileEdits::default();
        for call in inc.direct {
            self.add(call, output, file, None, &mut edits)?;
        }
        for rule in inc.rules {
            let (name, rules, calls) = transcriber(text, rule)?;
            let first = edits.actual.len();
            for call in calls {
                self.add(call, output, file, Some(&name), &mut edits)?;
            }
            templates::Definitions { source: text, changed: &mut self.definitions }.record(
                &name,
                &rules,
                &edits.actual[first..],
            )?;
        }
        Ok(edits)
    }

    fn add(
        &mut self,
        call: Call,
        output: &Output,
        file: &Path,
        definition: Option<&str>,
        edits: &mut FileEdits,
    ) -> Result<()> {
        let (name, suffix) = generated_path(&call.mac)?;
        let dir = output.dir.canonicalize()?;
        let path = dir.join(&name).canonicalize().with_context(|| format!("missing generated file {name}"))?;
        ensure!(path.starts_with(dir) && path.is_file(), "generated path outside OUT_DIR");
        let data = fs::read_to_string(&path)?;
        let replacement = if call.code {
            generated_code(&data, &name, definition.is_some())?;
            data.clone()
        } else {
            format!("{data:?}")
        };
        let mut report = json!({"kind":if call.code{"include!"}else{"include_str!"},"file":file,"line":call.span.start().line,
            "generated":name,"sha256":digest_bytes(data.as_bytes()),"checked":["library","test"]});
        if let Some(name) = definition {
            report["macro"] = json!(name);
        }
        self.changes.push(report);
        let key = format!("output_{}.rs", self.inputs.len());
        edits.trial.push((suffix, format!("\"/{key}\"")));
        edits.actual.push((call.span.byte_range(), replacement));
        self.inputs.push(Witness { path, key, data });
        Ok(())
    }
}

// All files here are private staging copies. Nothing is published if a
// trial fails, and neither the registry nor Cargo's OUT_DIR is edited.
pub(super) fn stage(src: &Path, p: &Package, id: &str, resolver: &Resolver<'_>) -> Result<Vec<Value>> {
    let Some(output) = &p.script else { return Ok(vec![]) };
    let mut paths = vec![];
    crate::specialize::files(src, &mut paths)?;
    paths.sort();
    let mut plan = Plan::default();
    let mut files = vec![];
    for path in paths {
        let text = fs::read_to_string(&path)?;
        if text.contains("OUT_DIR") {
            let edits = plan.file(&text, output, path.strip_prefix(src)?)?;
            if !edits.actual.is_empty() {
                files.push((path, text, edits));
            }
        }
    }
    if files.is_empty() {
        return Ok(vec![]);
    }
    let mut modes = Vec::new();
    for test in [false, true] {
        let reads = resolver.reads(id, p, src, test)?;
        let expanded = resolver.expansion(id, p, src, test, false)?;
        // The module comparison gives named methods the rustc identity
        // of their impl. Embedding a file shifts later source lines.
        let mir = resolver.module_mir(id, p, src, test)?;
        modes.push((test, reads, templates::normalized(expanded, &plan.definitions, false)?, mir));
    }
    let trial = tempfile::tempdir()?;
    let mut package = p.clone();
    let scratch = trial.path().canonicalize()?;
    package.script.as_mut().context("missing build outputs")?.dir = scratch.clone();
    for w in &plan.inputs {
        fs::write(scratch.join(&w.key), &w.data)?;
    }
    for (path, text, edits) in &mut files {
        let mut temp = text.clone();
        replace(&mut temp, std::mem::take(&mut edits.trial));
        fs::write(path, temp)?;
    }
    let mut seen = std::collections::BTreeSet::new();
    for (test, reads, ..) in &modes {
        let now = resolver.reads(id, &package, src, *test).context("checking generated input paths")?;
        let mut originals = std::collections::BTreeSet::new();
        for w in &plan.inputs {
            if now.contains(&format!("{:?}", scratch.join(&w.key))) {
                seen.insert(&w.key);
                originals.insert(&w.path);
            }
        }
        for w in &plan.inputs {
            ensure!(
                reads.contains(&format!("{:?}", w.path)) == originals.contains(&w.path),
                "include does not read its declared OUT_DIR input"
            );
        }
    }
    ensure!(seen.len() == plan.inputs.len(), "unconfirmed or shadowed OUT_DIR include");
    for (path, mut text, edits) in files {
        replace(&mut text, edits.actual);
        fs::write(path, text)?;
    }
    for (test, _, original, mir) in modes {
        let expanded = resolver.expansion(id, p, src, test, false)?;
        // Moving generated text can change the blank lines rustc prints
        // before a comment. Compare tokens including literal contents and
        // punctuation spacing. Never strip whitespace inside a string.
        let actual = templates::normalized(expanded, &plan.definitions, true)?;
        ensure!(
            original == actual || tokens(&original)? == tokens(&actual)?,
            "generated include changes Rust expansion in test={test}"
        );
        let updated = resolver.module_mir(id, p, src, test)?;
        ensure!(
            crate::resources::modules::unpack(&mir)?.1 == crate::resources::modules::unpack(&updated)?.1,
            "generated include changes Rust MIR in test={test}"
        );
    }
    Ok(plan.changes)
}

#[cfg(test)]
pub(super) fn validate(text: &str, output: &Output) -> Result<()> {
    Plan::default().file(text, output, Path::new("lib.rs"))?;
    Ok(())
}
