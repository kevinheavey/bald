//! Rattle requires explicit implementations of default methods on str
//! and slice types. Copy only bodies belonging to the resolved local trait.
//! Validate each method after instantiating the original generic MIR.
#[cfg(test)]
mod tests;

use crate::{graph::Package, reports::digest_bytes, resolve::Resolver, storage::at, test_scope::TestScope};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};
use syn::{ItemImpl, ItemTrait, TraitItem, TraitItemFn, spanned::Spanned, visit::Visit};

#[derive(Debug, Ord, PartialOrd, Eq, PartialEq)]
struct Site {
    file: PathBuf,
    implementation: usize,
    declaration: usize,
    method: usize,
    name: String,
}

type Plan = BTreeMap<Site, String>;

fn plan(src: &Path, records: &str) -> Result<Plan> {
    let mut sites = Plan::new();
    for line in records.lines().filter(|s| s.starts_with("receiver_default\t")) {
        let row = line.split('\t').collect::<Vec<_>>();
        let [_, imp, decl, method, name, path] = row.as_slice() else { bail!("incomplete default method identity") };
        let (file, implementation) = at(src, imp).context("expanded slice or str implementation")?;
        let (owner, declaration) = at(src, decl).context("expanded trait declaration")?;
        let (method_file, method) = at(src, method).context("expanded default method")?;
        ensure!(file == owner && owner == method_file, "cross-file default method");
        let site = Site { file, implementation, declaration, method, name: name.to_string() };
        ensure!(sites.insert(site, path.to_string()).is_none(), "ambiguous slice or str implementation");
    }
    ensure!(!sites.is_empty(), "no active slice or str defaults");
    Ok(sites)
}

#[derive(Default)]
struct Items<'a> {
    traits: BTreeMap<usize, &'a ItemTrait>,
    impls: BTreeMap<usize, &'a ItemImpl>,
}

impl<'a> Visit<'a> for Items<'a> {
    fn visit_item_trait(&mut self, t: &'a ItemTrait) {
        self.traits.insert(t.ident.span().byte_range().start, t);
    }
    fn visit_item_impl(&mut self, i: &'a ItemImpl) {
        // rustc's declaration span begins at an explicit unsafe keyword.
        let start = i.unsafety.map_or(i.impl_token.span, |kw| kw.span);
        self.impls.insert(start.byte_range().start, i);
    }
}

fn ordinary(sig: &syn::Signature) -> bool {
    sig.asyncness.is_none() && sig.constness.is_none() && sig.abi.is_none() && sig.variadic.is_none()
}

// Attributes like export_name can make even a block-local function
// visible to other code. The compiler also checks the active definitions
// and every reference to them after expansion.
#[derive(Default)]
struct Helpers {
    unsupported: bool,
}

impl<'a> Visit<'a> for Helpers {
    fn visit_item_fn(&mut self, f: &'a syn::ItemFn) {
        self.unsupported |= !matches!(f.vis, syn::Visibility::Inherited)
            || !ordinary(&f.sig)
            || !f.sig.generics.params.is_empty()
            || f.attrs
                .iter()
                .any(|attr| !["doc", "cfg", "allow", "inline"].iter().any(|name| attr.path().is_ident(*name)));
        syn::visit::visit_item_fn(self, f);
    }
}

fn render(text: &str, m: &TraitItemFn) -> Result<String> {
    let sig = &m.sig;
    ensure!(
        ordinary(sig) && sig.receiver().is_none_or(|r| r.reference.is_some() && r.colon_token.is_none()),
        "expected an associated function or borrowed default method"
    );
    let body = m.default.as_ref().context("missing default body")?;
    let mut helpers = Helpers::default();
    helpers.visit_block(body);
    ensure!(!helpers.unsupported, "unsupported nested function in default {}", sig.ident);
    let mut source = String::from("\n");
    for attr in &m.attrs {
        let path = attr.path();
        // Rust inherits track_caller from the trait. A second explicit
        // attribute adds an incompatible parameter to the Rattle impl.
        // The compiler pass checks the inherited property on both methods.
        // must_use continues to apply at the trait declaration. Rust
        // warns that it has no effect on an impl of a trait method.
        if path.is_ident("doc") || path.is_ident("track_caller") || path.is_ident("must_use") {
            continue;
        }
        // The declaration and implementation are in the same module and
        // both builds selected this method. Copy the predicate as written.
        ensure!(
            path.is_ident("inline") || path.is_ident("allow") || path.is_ident("cfg"),
            "unsupported attribute on default method {}",
            sig.ident
        );
        source.push_str(text.get(attr.span().byte_range()).context("default attribute coordinates")?);
        source.push('\n');
    }
    let range = sig.span().byte_range().start..body.brace_token.span.close().byte_range().end;
    source.push_str(text.get(range).context("default method coordinates")?);
    source.push('\n');
    // Keep existing source lines intact. This includes calls after an
    // impl, which may supply a location to a #[track_caller] method.
    let tokens = source.parse::<proc_macro2::TokenStream>().map_err(|_| anyhow::anyhow!("invalid method tokens"))?;
    let compact = format!(" {tokens} ");
    ensure!(!compact.contains(['\n', '\r']), "multiline literal in a default method");
    syn::parse_str::<syn::ImplItemFn>(&compact)?;
    Ok(compact)
}

fn edit(src: &Path, plan: &Plan) -> Result<Vec<Value>> {
    let mut edits = Vec::new();
    let paths = plan.keys().map(|s| &s.file).collect::<BTreeSet<_>>();
    for file in paths {
        let mut text = fs::read_to_string(file)?;
        let syntax = syn::parse_file(&text)?;
        let mut items = Items::default();
        items.visit_file(&syntax);
        let mut additions: BTreeMap<usize, String> = BTreeMap::new();
        let mut methods = Vec::new();
        for s in plan.keys().filter(|s| s.file == *file) {
            let imp = items.impls.get(&s.implementation).context("expected explicit slice or str implementation")?;
            let owner = items.traits.get(&s.declaration).context("expected an explicit local trait")?;
            ensure!(imp.trait_.is_some() && imp.defaultness.is_none(), "unsupported slice or str implementation");
            let m = owner
                .items
                .iter()
                .find_map(|item| match item {
                    TraitItem::Fn(m) if m.sig.ident.span().byte_range().start == s.method => Some(m),
                    _ => None,
                })
                .context("default method must be explicit")?;
            ensure!(m.sig.ident == s.name, "unexpected default method name");
            let addition = render(&text, m)?;
            let byte = imp.brace_token.span.close().byte_range().start;
            additions.entry(byte).or_default().push_str(&addition);
            methods.push(json!({"method":s.name,"trait":owner.ident.to_string(),
                                "source_byte":s.method,"impl_byte":s.implementation,
                                "body_sha256":digest_bytes(addition.as_bytes())}));
        }
        let before = digest_bytes(text.as_bytes());
        for (end, addition) in additions.into_iter().rev() {
            text.insert_str(end, &addition);
        }
        edits.push(json!({"file":file.strip_prefix(src)?,"before":before,
                          "after":digest_bytes(text.as_bytes()),"methods":methods}));
        fs::write(file, text)?;
    }
    Ok(edits)
}

fn validate(expected: &Plan, records: &str) -> Result<()> {
    ensure!(records.lines().last() == Some("default-complete"), "incomplete default method comparison");
    let mut checks = BTreeMap::new();
    for row in records.lines() {
        match row.split('\t').collect::<Vec<_>>().as_slice() {
            ["default-complete"] => (),
            ["locations-complete"] | ["caller_local" | "caller_function" | "tracked_reference", ..] => (),
            ["checked", path, name, status] => {
                ensure!(
                    matches!(*status, "true" | "false") && checks.insert((*path, *name), *status == "true").is_none(),
                    "invalid default method check"
                );
            }
            _ => bail!("invalid default method record"),
        }
    }
    for (site, path) in expected {
        ensure!(
            checks.get(&(path.as_str(), site.name.as_str())) == Some(&true),
            "specialized MIR differs for {path}::{}",
            site.name
        );
    }
    Ok(())
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, facts: &str) -> Result<Value> {
    let initial = plan(src, facts)?;
    let (other, _) = TestScope::inspect(id, p, r, || r.discover_mode(id, p, src, !p.test))?;
    let second = plan(src, &other.context("slice or str defaults require both compiler configurations")?)?;
    ensure!(initial.keys().eq(second.keys()), "slice or str defaults vary under cfg(test)");
    let ordinary = r.forward(id, p, src, false)?;
    let tests = r.forward(id, p, src, true)?;
    let changes = edit(src, &initial)?;
    let mut after = vec![];
    for test in [false, true] {
        let expected = if test == p.test { &initial } else { &second };
        r.check_lints(id, p, src, test)?;
        let comparison = r.check_defaults(id, p, src, test)?;
        validate(expected, &comparison)?;
        after.push(comparison);
    }
    let tracked = crate::script::check_forward_locations(&p.src, src, &ordinary, Some(&tests), &after)?;
    Ok(json!({"rule":"slice and str defaults","classification":"experimental","files":changes,
        "tracked_references":tracked,
        "verification":"rustc specialized MIR, including direct closures, local helpers and promoted constants, library and test",
        "limit":"Same-module defaults on str and slices. New definition paths. Rust inherits track_caller from the trait. Rattle diagnostics can use different locations."}))
}
