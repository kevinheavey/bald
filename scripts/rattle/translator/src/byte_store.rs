//! Keep deliberately volatile byte stores, including page touches. Use
//! the same Rust operations in compiler comparisons, and a separately
//! checked one-store native object for the Rattle Rust dialect.
use crate::{
    graph::{Package, ident},
    reports::digest_bytes,
    resolve::Resolver,
    standard::facade::Before,
    storage::at,
    test_scope::TestScope,
};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};
use syn::{spanned::Spanned, visit::Visit};

mod native;
#[cfg(test)]
mod tests;

pub const NAME: &str = "rt_byte_store";
pub const MANIFEST: &str = "byte-store-dependency.json";
// A type alias, so UFCS still resolves to the original inherent method.
pub const REFERENCE: &str =
    "pub use ::core::ptr::write_volatile;\n#[allow(non_camel_case_types)] pub type via_ptr = *mut u8;\n";
const FUNCTION: &str = "::rt_byte_store::write_volatile";
const METHOD: &str = "::rt_byte_store::via_ptr::write_volatile";

pub fn candidate(rows: &str) -> bool {
    rows.lines().any(|s| s.starts_with("byte_store_"))
}

type Span = (usize, usize);
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Kind {
    Function,
    Method,
}
type Sites = BTreeMap<PathBuf, BTreeMap<Span, Kind>>;

fn sites(src: &Path, rows: &str) -> Result<Sites> {
    let mut sites = Sites::new();
    for row in rows.lines().filter(|s| s.starts_with("byte_store_")) {
        let parts = row.split('\t').collect::<Vec<_>>();
        match parts.as_slice() {
            ["byte_store_site", kind, start, end] => {
                let op = match *kind {
                    "function" => Kind::Function,
                    "method" => Kind::Method,
                    _ => bail!("unknown volatile byte access"),
                };
                let (file, lo) = at(src, start)?;
                let (other, hi) = at(src, end)?;
                ensure!(
                    file == other && lo < hi && sites.entry(file).or_default().insert((lo, hi), op).is_none(),
                    "ambiguous volatile byte access at {start}"
                );
            }
            ["byte_store_block", site] => bail!("expected direct write_volatile on *mut u8 and u8 at {site}"),
            _ => bail!("malformed volatile byte record"),
        }
    }
    Ok(sites)
}

// Match the exact callee or method token recorded by rustc. Change only
// the call prefix. Keep both operands in their original evaluation order.
#[derive(Default)]
struct Direct(BTreeMap<Span, Prefix>);

enum Prefix {
    Function,
    Method { start: usize, end: usize, open: usize },
}

fn cfg_only(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().all(|a| a.path().is_ident("cfg"))
}

impl<'a> Visit<'a> for Direct {
    fn visit_expr_call(&mut self, e: &'a syn::ExprCall) {
        if e.args.len() == 2
            && cfg_only(&e.attrs)
            && let syn::Expr::Path(p) = &*e.func
            && p.qself.is_none()
            && p.attrs.is_empty()
            && p.path.segments.iter().all(|s| s.arguments.is_none())
        {
            let span = p.span().byte_range();
            self.0.insert((span.start, span.end), Prefix::Function);
        }
        syn::visit::visit_expr_call(self, e);
    }

    fn visit_expr_method_call(&mut self, e: &'a syn::ExprMethodCall) {
        if e.args.len() == 1 && cfg_only(&e.attrs) && e.turbofish.is_none() && e.method == "write_volatile" {
            let m = e.method.span().byte_range();
            let recv = e.receiver.span().byte_range();
            let open = e.paren_token.span.open().byte_range();
            self.0.insert((m.start, m.end), Prefix::Method { start: recv.start, end: recv.end, open: open.end });
        }
        syn::visit::visit_expr_method_call(self, e);
    }
}

fn rewrite(src: &Path, sites: &Sites) -> Result<Vec<Value>> {
    let mut log = vec![];
    for (file, edits) in sites {
        let mut code = fs::read_to_string(file)?;
        let mut direct = Direct::default();
        direct.visit_file(&syn::parse_file(&code)?);
        let mut last = code.len();
        for (&span, op) in edits.iter().rev() {
            let (lo, hi, after) = match (op, direct.0.get(&span)) {
                (Kind::Function, Some(Prefix::Function)) => (span.0, span.1, FUNCTION.to_owned()),
                (Kind::Method, Some(&Prefix::Method { start: lo, end, open: hi })) => {
                    let recv = code.get(lo..end).context("invalid volatile receiver range")?;
                    let tail = code.get(end..hi).context("invalid volatile method range")?;
                    ensure!(!tail.contains(['\r', '\n', '/']), "multiline or commented volatile method");
                    (lo, hi, format!("{METHOD}({recv}, "))
                }
                _ => bail!("volatile byte store must be direct without macros or type arguments"),
            };
            ensure!(hi <= last, "overlapping volatile byte edits");
            let before = code.get(lo..hi).context("invalid volatile byte span")?;
            ensure!(*op == Kind::Method || !before.contains(['\r', '\n', '/']), "multiline or commented volatile path");
            log.push(json!({"file":file.strip_prefix(src)?,"byte":lo,"before":before,"after":after,
                "operation":if *op==Kind::Method {"method"} else {"function"}}));
            code.replace_range(lo..hi, &after);
            last = lo;
        }
        fs::write(file, code)?;
    }
    Ok(log)
}

pub fn apply(root: &Path, src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<(String, Value)> {
    ensure!(
        p.edition != "2015" && p.target_env.as_deref() == Some("gnu"),
        "volatile bytes need GNU/Linux and extern prelude"
    );
    ensure!(
        ident(id) != NAME && p.deps.iter().all(|key| p.extern_name(key) != NAME),
        "volatile byte crate name collision"
    );
    let found = sites(src, rows)?;
    let (other, _) = TestScope::inspect(id, p, r, || r.discover_mode(id, p, src, !p.test))?;
    let other = other.context("volatile byte store requires test inputs")?;
    ensure!(!found.is_empty() && found == sites(src, &other)?, "volatile byte stores change under cfg(test)");
    let mut files = vec![];
    crate::specialize::files(src, &mut files)?;
    for file in files {
        let text = fs::read_to_string(file)?;
        ensure!(!text.contains(NAME) && !text.contains(native::SYMBOL), "volatile byte helper name collision");
    }
    let before = Before::capture(found.keys().cloned().collect(), id, p, src, r)?;
    let edits = rewrite(src, &found)?;
    let (label, archive) = native::publish(root)?;
    let support = json!({
        "library":label,"target":crate::graph::TARGET,"archive":archive,
        "rust_facade_sha256":digest_bytes(REFERENCE.as_bytes())
    });
    crate::save_json(&src.parent().context("missing volatile byte package")?.join(MANIFEST), &support)?;
    let (removed, hashes) = before.compare("volatile byte store", id, p, src, r)?;
    Ok((
        label,
        json!({
            "rule":"volatile byte store","classification":"foreign","support":support,
            "sites":edits,"removed_imports":removed,"rust_mir_sha256":hashes,
            "limit":"One native call per volatile write. The C ABI preserves one u8 store. Original pointer validity and exclusion requirements still apply. No proof of race freedom or memory safety."
        }),
    ))
}
