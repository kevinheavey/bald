use crate::{graph::Package, reports::digest_bytes, resolve::Resolver, test_scope::TestScope};
use anyhow::{Context, Result, bail, ensure};
use proc_macro2::TokenStream;
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    ops::Range,
    path::{Path, PathBuf},
};
use syn::{Item, Token, punctuated::Punctuated, spanned::Spanned, visit::Visit};

mod assertion;
mod order;

#[derive(Default, Eq, PartialEq)]
struct Sites {
    imports: BTreeMap<usize, String>,
    calls: BTreeMap<usize, (String, String, String)>,
}

fn tokens(input: &str) -> Result<String> {
    Ok(input.parse::<TokenStream>().map_err(|_| anyhow::anyhow!("invalid macro token stream"))?.to_string())
}

fn parse(src: &Path, output: &str, tools: &BTreeSet<String>) -> Result<BTreeMap<PathBuf, Sites>> {
    let mut map = BTreeMap::<PathBuf, Sites>::new();
    let mut done = false;
    for line in output.lines() {
        ensure!(!done, "unexpected output after derive inventory");
        match line.split('\t').collect::<Vec<_>>().as_slice() {
            ["generated", tool, name, site, body] => {
                ensure!(tools.contains(*tool), "derive outside selected host tools: {tool}");
                let (path, start) = crate::storage::at(src, site).context("need a direct derive path")?;
                // The driver prints a Rust string literal, including Rust
                // Unicode escapes for non-printing characters.
                let body = syn::parse_str::<syn::LitStr>(body)?.value();
                let syntax = syn::parse_file(&body).context("derive did not return items")?;
                ensure!(
                    syntax.attrs.is_empty() && syntax.shebang.is_none() && !syntax.items.is_empty(),
                    "need explicit derive items"
                );
                let value = (tool.to_string(), name.to_string(), tokens(&body)?);
                ensure!(map.entry(path).or_default().calls.insert(start, value).is_none(), "shared derive site");
            }
            ["imports", site, names] => {
                let selected = |name: &str| name.split_once("::").is_some_and(|(tool, _)| tools.contains(tool));
                if names.split(',').any(selected) {
                    ensure!(names.split(',').all(selected), "derive import also binds another item");
                    let (path, start) = crate::storage::at(src, site).context("need a direct derive import")?;
                    ensure!(
                        map.entry(path).or_default().imports.insert(start, names.to_string()).is_none(),
                        "ambiguous derive import"
                    );
                }
            }
            ["derives-complete"] => done = true,
            _ => bail!("unexpected derive inventory output"),
        }
    }
    ensure!(done, "incomplete derive inventory");
    Ok(map)
}

#[derive(Default)]
struct Items<'a> {
    types: Vec<(&'a [syn::Attribute], usize)>,
    imports: BTreeMap<usize, &'a syn::ItemUse>,
}

impl<'a> Visit<'a> for Items<'a> {
    fn visit_item(&mut self, item: &'a Item) {
        let attrs = match item {
            Item::Use(x) => {
                if !matches!(x.vis, syn::Visibility::Inherited) {
                    self.imports.insert(x.vis.span().byte_range().start, x);
                }
                self.imports.insert(x.use_token.span.byte_range().start, x);
                None
            }
            Item::Enum(x) => Some(&x.attrs),
            Item::Struct(x) => Some(&x.attrs),
            Item::Union(x) => Some(&x.attrs),
            _ => None,
        };
        if let Some(attrs) = attrs {
            self.types.push((attrs, item.span().byte_range().end));
        }
        syn::visit::visit_item(self, item);
    }
}

fn mask(source: &str) -> String {
    source.bytes().map(|c| if c.is_ascii_whitespace() { char::from(c) } else { ' ' }).collect()
}

type Edits = Vec<(Range<usize>, String)>;

fn replace(input: &str, mut edits: Edits) -> Result<String> {
    edits.sort_by_key(|(range, _)| (range.start, range.end));
    let mut out = input.to_owned();
    let mut end = input.len();
    for (r, s) in edits.into_iter().rev() {
        ensure!(r.end <= end && input.get(r.clone()).is_some(), "overlapping derive edits");
        end = r.start;
        out.replace_range(r, &s);
    }
    Ok(out)
}

/// Use paths in the derive list identify the invocations. An attribute
/// with the same spelling in a different scope is never sufficient.
fn edit(input: &str, mut sites: Sites, rel: &Path, audit: &mut Vec<Value>) -> Result<(String, String)> {
    let tree = syn::parse_file(input)?;
    let mut items = Items::default();
    items.visit_file(&tree);
    let mut replacements = Edits::new();
    for (attrs, end) in items.types {
        let mut generated = String::new();
        for attr in attrs.iter().filter(|a| a.path().is_ident("derive")) {
            let names = attr.parse_args_with(Punctuated::<syn::Path, Token![,]>::parse_terminated)?;
            let mut erase = Vec::new();
            for pair in names.pairs() {
                let path = pair.value();
                let mut span = path.span().byte_range();
                let start = span.start;
                let Some((tool, name, body)) = sites.calls.remove(&start) else { continue };
                ensure!(tokens(&input[span.clone()])? == tokens(&name)?, "different resolved derive path");
                if let Some(comma) = pair.punct() {
                    span.end = comma.span.byte_range().end;
                }
                erase.push(span);
                generated.push(' ');
                generated.push_str(&body);
                audit.push(json!({"rule":"materialized derive", "classification":"experimental",
                    "file":rel,"offset":start,"host":tool,"path":name,"tokens_sha256":digest_bytes(body.as_bytes()),
                    "limit":"Captured the selected Cargo derive. Checked expansion and the Rust program without the macro."}));
            }
            if !erase.is_empty() && erase.len() == names.len() {
                erase = vec![attr.span().byte_range()];
            }
            for span in erase {
                replacements.push((span.clone(), mask(&input[span])));
            }
        }
        if !generated.is_empty() {
            generated.push(' ');
            replacements.push((end..end, generated));
        }
    }
    ensure!(sites.calls.is_empty(), "derive outside an ordinary struct, enum or union");
    // Compare expansion with imports still present. Only then erase
    // imports which rustc established have no type or value binding.
    let intermediate = replace(input, replacements.clone())?;
    for (start, names) in sites.imports {
        let item = items.imports.get(&start).context("unmatched derive import")?;
        let span = item.span().byte_range();
        let fixed_width = input[span.clone()].is_ascii();
        replacements.push((span.clone(), mask(&input[span])));
        audit.push(json!({"rule":"host derive import","classification":"experimental",
            "fixed_width":fixed_width,
            "file":rel,"offset":start,"imports":names.split(',').collect::<Vec<_>>(),
            "limit":"Proc macros remain Rust build tools. Rattle clients need their own materialized derives."}));
    }
    Ok((intermediate, replace(input, replacements)?))
}

pub fn apply(src: &Path, id: &str, p: &Package, resolver: &Resolver<'_>) -> Result<Vec<Value>> {
    let tools = resolver.macro_names(p)?;
    if tools.is_empty() {
        return Ok(Vec::new());
    }
    let inspect = |test| parse(src, &resolver.derives(id, p, src, test)?, &tools);
    let sites = inspect(false)?;
    let (other, _) = TestScope::inspect(id, p, resolver, || resolver.derives(id, p, src, true))?;
    ensure!(
        parse(src, &other.context("derive expansion needs the test graph")?, &tools)? == sites,
        "derive sites or output change under cfg(test)"
    );
    let mut audit = Vec::new();
    let mut files = Vec::new();
    let has_calls = sites.values().any(|s| !s.calls.is_empty());
    for (file, sites) in sites {
        let (intermediate, output) = edit(&fs::read_to_string(&file)?, sites, file.strip_prefix(src)?, &mut audit)?;
        files.push((file, intermediate, output));
    }
    let expansion = |test| tokens(&resolver.expansion(id, p, src, test, false)?);
    let mut evidence = vec![];
    for test in [false, true] {
        let expanded = has_calls.then(|| expansion(test)).transpose()?;
        evidence.push((test, expanded, resolver.derive_reference(id, p, src, test)?, Vec::new(), Vec::new()));
    }
    if has_calls {
        for (file, intermediate, _) in &files {
            fs::write(file, intermediate)?;
        }
        for (test, expanded, _, messages, moved) in &mut evidence {
            let before = expanded.as_deref().unwrap();
            let after = expansion(*test)?;
            *messages = assertion::compare_expansion(before, &after)
                .or_else(|_| {
                    let (aligned, methods) = order::align(before, &after)?;
                    *moved = methods;
                    assertion::compare_expansion(&aligned, &after)
                })
                .with_context(|| format!("materialized derive changes Rust expansion, test={test}"))?;
        }
    }
    for (file, _, output) in files {
        fs::write(file, output)?;
    }
    for (test, _, original, messages, moved) in evidence {
        let detached = resolver.materialized(id, p, src, test)?;
        order::verify_mir(&original, &detached, &moved, &messages)
            .with_context(|| format!("Rust MIR differs without derive dependencies, test={test}"))?;
        if !moved.is_empty() {
            audit.push(json!({"rule":"builtin derive order","classification":"compatibility","test":test,
                "methods":moved,"verification":"identical expanded impls and MIR bodies, including promotions and allocations"}));
        }
        if !messages.is_empty() {
            audit.push(json!({"rule":"const assertion diagnostic", "classification":"experimental",
                "test":test, "messages":messages,
                "limit":"Only the failure path of evaluated anonymous unit assertions uses edition-specific panic formatting."}));
        }
    }
    Ok(audit)
}
