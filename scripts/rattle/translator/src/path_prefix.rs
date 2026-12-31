//! Preserve matches on std::path::PrefixComponent::kind(). Linux has
//! no path prefixes. Rattle retains the raw field but lacks the enum.
use crate::{graph::Package, reports::digest_bytes, resolve::Resolver, storage::at, test_scope::TestScope};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};
use syn::{Expr, Pat, Stmt, UseTree, ext::IdentExt, spanned::Spanned, visit::Visit};
#[cfg(test)]
mod tests;

pub const NAME: &str = "rt_prefix";
pub const MANIFEST: &str = "path-prefix.json";
const SOURCE: &str = include_str!("path_prefix/lib.rs");
// Rust always selects the inherent method. Expect the generated import
// alone to be unused there. No lint from the original source is suppressed.
pub const REFERENCE: &str = r#"
pub use ::std::path::Prefix;
pub trait Kind<'a> { fn kind(&self) -> Prefix<'a>; }
impl<'a> Kind<'a> for ::std::path::PrefixComponent<'a> {
    fn kind(&self) -> Prefix<'a> { ::std::path::PrefixComponent::kind(self) }
}
"#;
const IMPORT: &str = "use ::rt_prefix::Prefix; #[expect(unused_imports)] use ::rt_prefix::Kind as _;";

pub fn candidate(rows: &str) -> bool {
    rows.lines().any(|row| row.starts_with("prefix_kind\t"))
}
type Site = (usize, usize);
#[derive(Default, PartialEq)]
struct Sites {
    imports: BTreeSet<Site>,
    calls: BTreeSet<Site>,
}
fn inventory(src: &Path, rows: &str) -> Result<BTreeMap<PathBuf, Sites>> {
    let mut plan = BTreeMap::<PathBuf, Sites>::new();
    for line in rows.lines().filter(|r| r.starts_with("prefix_")) {
        let fields = line.split('\t').collect::<Vec<_>>();
        let [kind, lo, hi] = fields.as_slice() else { bail!("invalid path prefix evidence") };
        let (path, start) = at(src, lo).context("expanded path prefix use")?;
        let (other, end) = at(src, hi)?;
        ensure!(path == other && start < end, "invalid path prefix span");
        let plan = plan.entry(path).or_default();
        let sites = match *kind {
            "prefix_import" => &mut plan.imports,
            "prefix_kind" => &mut plan.calls,
            _ => bail!("unknown path prefix evidence"),
        };
        ensure!(sites.insert((start, end)), "ambiguous path prefix use");
    }
    Ok(plan)
}

fn bounds(s: &impl Spanned) -> Site {
    let range = s.span().byte_range();
    (range.start, range.end)
}

// Every mention of Prefix in this scope must be the local import or a
// pattern on the resolved result. Count tokens inside opaque macros too.
fn mentions(tokens: proc_macro2::TokenStream, out: &mut BTreeSet<usize>) {
    use proc_macro2::TokenTree;
    for token in tokens {
        match token {
            TokenTree::Group(g) => mentions(g.stream(), out),
            TokenTree::Ident(id) if id.unraw() == "Prefix" || id.unraw() == "kind" => {
                out.insert(id.span().byte_range().start);
            }
            _ => (),
        }
    }
}

fn variants(pat: &Pat, allowed: &mut BTreeSet<usize>) {
    match pat {
        Pat::Or(items) => {
            for item in &items.cases {
                variants(item, allowed);
            }
        }
        Pat::TupleStruct(t)
            if t.qself.is_none()
                && t.path.leading_colon.is_none()
                && t.path.segments.len() == 2
                && t.path.segments[0].ident == "Prefix" =>
        {
            allowed.insert(bounds(&t.path.segments[0].ident).0);
        }
        _ => (),
    }
}

struct Check<'a> {
    planned: &'a Sites,
    found: Sites,
    tokens: BTreeSet<usize>,
}
impl<'a> Visit<'a> for Check<'_> {
    fn visit_block(&mut self, block: &'a syn::Block) {
        for stmt in &block.stmts {
            let Stmt::Item(syn::Item::Use(item)) = stmt else { continue };
            let site = bounds(item);
            if !self.planned.imports.contains(&site) || !item.attrs.is_empty() {
                continue;
            }
            let mut path = &item.tree;
            while let UseTree::Path(p) = path {
                path = &p.tree;
            }
            let UseTree::Name(n) = path else { continue };
            if n.ident != "Prefix" {
                continue;
            }
            let mut allowed = BTreeSet::from([bounds(&n.ident).0]);
            let mut calls = BTreeSet::new();
            for stmt in &block.stmts {
                let Stmt::Expr(Expr::Match(m), _) = stmt else { continue };
                let Expr::MethodCall(call) = m.expr.as_ref() else { continue };
                if !self.planned.calls.contains(&bounds(call))
                    || call.method != "kind"
                    || !call.args.is_empty()
                    || call.turbofish.is_some()
                    || !call.attrs.is_empty()
                {
                    continue;
                }
                allowed.insert(bounds(&call.method).0);
                for arm in &m.arms {
                    variants(&arm.pat, &mut allowed);
                }
                calls.insert(bounds(call));
            }
            let all = self.tokens.range(block.span().byte_range()).copied().collect::<BTreeSet<_>>();
            if !calls.is_empty() && all == allowed {
                self.found.imports.insert(site);
                self.found.calls.extend(calls);
            }
        }
        syn::visit::visit_block(self, block)
    }
}

fn rewrite(src: &Path, plan: &BTreeMap<PathBuf, Sites>) -> Result<Vec<Value>> {
    let mut log = vec![];
    for (path, sites) in plan {
        let mut source = fs::read_to_string(path)?;
        let mut check = Check { planned: sites, found: Sites::default(), tokens: BTreeSet::new() };
        mentions(source.parse().map_err(|_| anyhow::anyhow!("invalid prefix source"))?, &mut check.tokens);
        check.visit_file(&syn::parse_file(&source)?);
        ensure!(
            check.found == *sites,
            "expected block-local Prefix imports and direct matches on PrefixComponent::kind in {}",
            path.display()
        );
        for &(lo, hi) in sites.imports.iter().rev() {
            let before = source.get(lo..hi).context("invalid path prefix import")?;
            ensure!(!before.contains(['\n', '\r', '/']), "multiline or commented path prefix import");
            log.push(json!({"file":path.strip_prefix(src)?,"byte":lo,"before":before,"after":IMPORT}));
            source.replace_range(lo..hi, IMPORT);
        }
        fs::write(path, source)?;
    }
    Ok(log)
}

pub fn apply(root: &Path, src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<(String, Value)> {
    ensure!(
        p.edition != "2015" && p.target_env.as_deref() == Some("gnu"),
        "path prefix adapter requires Linux GNU and the extern prelude"
    );
    let plan = inventory(src, rows)?;
    let (other, _) = TestScope::inspect(id, p, r, || r.discover_mode(id, p, src, !p.test))?;
    ensure!(
        plan == inventory(src, &other.context("path prefix adapter requires test inputs")?)?,
        "path prefix uses change under cfg(test)"
    );
    let calls = plan.values().map(|s| s.calls.len()).sum::<usize>();
    ensure!(calls != 0, "missing path prefix calls");
    let mut files = vec![];
    crate::specialize::files(src, &mut files)?;
    for file in files {
        ensure!(!fs::read_to_string(file)?.contains(NAME), "path prefix helper name collision");
    }
    crate::script::check_locations(src)?;
    let original = [r.qualified_mir(id, p, src, false)?, r.qualified_mir(id, p, src, true)?];
    let sites = rewrite(src, &plan)?;
    let label = crate::support::publish(root, NAME, SOURCE)?;
    let support = json!({"library":label,"target":crate::graph::TARGET,
        "rust_facade_sha256":digest_bytes(REFERENCE.as_bytes()),"source_sha256":digest_bytes(SOURCE.as_bytes())});
    crate::save_json(&src.parent().context("missing path package")?.join(MANIFEST), &support)?;
    let mut hashes = vec![];
    for (test, before) in [false, true].into_iter().zip(original) {
        r.check_lints(id, p, src, test)?;
        let after = r.qualified_mir(id, p, src, test)?;
        ensure!(!before.is_empty() && before == after, "path prefix import changed qualified MIR in test={test}");
        hashes.push(r.mir_digest(id, p, src, test, &after)?);
    }
    Ok((
        label,
        json!({"rule":"path prefix matching","classification":"experimental","support":support,
        "sites":sites,"calls":calls,"rust_mir_sha256":hashes,
        "verification":"The Rust control keeps the original inherent method. The generated extension import alone is expected to be unused in Rust. Both configurations have identical qualified MIR.",
        "limit":"Direct local matches on prefix kinds. Linux does not produce Windows prefixes. No Windows filesystem or ABI support."}),
    ))
}
