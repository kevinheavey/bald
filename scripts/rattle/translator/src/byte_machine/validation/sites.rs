//! Check the targets selected by rustc at the actual call sites. After
//! introducing the child module the tables and error type must still
//! resolve to the definitions in the parent.
use super::{super::render::MODULE, Names};
use anyhow::{Context, Result, ensure};
use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
    path::Path,
};
use syn::{Expr, ExprCall, ExprPath, Item, ItemFn, Stmt, spanned::Spanned, visit::Visit};

pub(super) fn at(path: &Path, item: &syn::Ident) -> String {
    format!("{}:{}", path.display(), item.span().byte_range().start)
}

pub(super) fn find<'a>(file: &'a syn::File, name: &str) -> Option<&'a ItemFn> {
    let mut matches = file.items.iter().filter_map(|item| match item {
        Item::Fn(f) if f.sig.ident == name => Some(f),
        _ => None,
    });
    let item = matches.next()?;
    matches.next().is_none().then_some(item)
}

#[derive(Default)]
struct Calls {
    functions: Vec<(usize, String)>,
    constants: Vec<(usize, String)>,
    maxima: Vec<(usize, usize)>,
    minima: Vec<(usize, Range<usize>, usize)>,
}

impl<'a> Visit<'a> for Calls {
    fn visit_expr_call(&mut self, e: &'a ExprCall) {
        if let Expr::Path(p) = &*e.func
            && let Some(part) = p.path.segments.last()
        {
            self.functions.push((p.span().byte_range().start, part.ident.to_string()));
            if part.ident == "max" && e.args.len() == 2 {
                self.maxima.push((p.span().byte_range().start, e.args[1].span().byte_range().start));
            } else if part.ident == "min" && e.args.len() == 2 {
                self.minima.push((
                    p.span().byte_range().start,
                    e.args[0].span().byte_range(),
                    e.args[1].span().byte_range().start,
                ));
            }
        }
        syn::visit::visit_expr_call(self, e);
    }

    fn visit_expr_method_call(&mut self, e: &'a syn::ExprMethodCall) {
        if e.method == "max" || e.method == "min" {
            self.functions.push((e.method.span().byte_range().start, e.method.to_string()));
        }
        syn::visit::visit_expr_method_call(self, e);
    }

    fn visit_expr_path(&mut self, e: &'a ExprPath) {
        if let Some(id) = e.path.get_ident() {
            self.constants.push((id.span().byte_range().start, id.to_string()));
        }
        syn::visit::visit_expr_path(self, e);
    }
}

pub(super) fn project(mut rust: String) -> Result<String> {
    let mut sites = Calls::default();
    sites.visit_item_fn(&syn::parse_str(&rust)?);
    let [at] = sites.maxima.as_slice() else { anyhow::bail!("ambiguous error length") };
    let [(start, first, end)] = sites.minima.as_slice() else { anyhow::bail!("ambiguous recovery limit") };
    // Recovery precedes slow validation. Make the edits back to front
    // and retain both arguments in their original evaluation order.
    ensure!(*end < at.0 && !rust[*start..*end].contains('/'), "unsupported recovery limit");
    super::super::reader::width_method(&mut rust, at.0, at.1)?;
    let method = format!("{}.min(", &rust[first.clone()]);
    rust.replace_range(*start..*end, &method);
    Ok(rust)
}

#[derive(PartialEq, Eq)]
pub(super) struct Scanner {
    target: String,
    path: String,
}

pub(super) struct Stage<'a> {
    pub parent: &'a Path,
    pub file: &'a Path,
    pub parent_ast: &'a syn::File,
    pub moved: &'a syn::File,
    pub module: &'a str,
    pub rows: &'a str,
}

impl Stage<'_> {
    fn calls(&self, outer: &str) -> Result<BTreeMap<String, [&str; 4]>> {
        let prefix = format!("byte_validator\t{outer}\t");
        let mut calls = BTreeMap::new();
        for raw in self.rows.lines().filter_map(|l| l.strip_prefix(&prefix)) {
            let [owner, error, site, target, callee] = raw
                .split('\t')
                .collect::<Vec<_>>()
                .try_into()
                .map_err(|_| anyhow::anyhow!("invalid validator call"))?;
            ensure!(calls.insert(site.into(), [owner, error, target, callee]).is_none(), "duplicate validator call");
        }
        Ok(calls)
    }

    pub fn verify(&self, names: &Names) -> Result<Scanner> {
        let projected = self.file != self.parent;
        let validator = find(self.moved, &names["validator"]).context("missing validator")?;
        let boundary = find(self.moved, &names["boundary"]).context("missing classifier")?;
        let owner = at(self.file, &validator.sig.ident);
        let mut calls = self.calls(&owner)?;
        let mut scope = if self.module.is_empty() { String::new() } else { format!("{}::", self.module) };
        if projected {
            scope.push_str(&format!("{MODULE}::"));
        }
        let error = self
            .parent_ast
            .items
            .iter()
            .find_map(|s| match s {
                Item::Struct(s) if s.ident == names["error"] => Some(at(self.parent, &s.ident)),
                _ => None,
            })
            .context("missing validation error type")?;
        let nested = validator
            .block
            .stmts
            .iter()
            .filter_map(|s| match s {
                Stmt::Item(Item::Fn(f)) => Some((f.sig.ident.to_string(), f)),
                _ => None,
            })
            .collect::<BTreeMap<_, _>>();
        let mut loads = BTreeSet::new();
        let mut scanner = None;
        for key in ["fast", "recover", "slow"] {
            let f = nested.get(&names[key]).context("missing validation loop")?;
            let member = at(self.file, &f.sig.ident);
            let mut sites = Calls::default();
            sites.visit_block(&f.block);
            for (operation, routine) in [("max", "slow"), ("min", "recover")] {
                let count = sites.functions.iter().filter(|(_, f)| f == operation).count();
                ensure!(count == usize::from(key == routine), "unexpected validator comparison");
            }
            for (pos, name) in sites.functions {
                if matches!(name.as_str(), "Ok" | "Err" | "Some") {
                    continue;
                }
                let site = format!("{}:{pos}", self.file.display());
                let [caller, ty, to, callee] = calls.remove(&site).context("unresolved validator operation")?;
                ensure!(caller == member && ty == error, "validator owner or result type changed");
                if name == names["skip"] {
                    ensure!(to != "-" && scanner.is_none(), "expected a single local prefix scan");
                    scanner = Some(Scanner { target: to.into(), path: callee.into() });
                    continue;
                }
                let (target, path) = if name == names["boundary"] {
                    (at(self.file, &boundary.sig.ident), format!("{scope}{name}"))
                } else if matches!(name.as_str(), "min" | "max") {
                    let prefix = if projected { "Ord::" } else { "" };
                    ("-".to_owned(), format!("core::cmp::{prefix}{name}::<usize>"))
                } else {
                    let local = nested.get(&name).context("nonlocal validator call")?;
                    (at(self.file, &local.sig.ident), format!("{scope}{}::{name}", names["validator"]))
                };
                ensure!(to == target && callee == path, "wrong validator target {callee}, expected {path}");
            }
            if !projected {
                continue;
            }
            for (pos, name) in sites.constants {
                let kind = if name == names["classes"] {
                    "class"
                } else if name == names["table"] {
                    "edge"
                } else {
                    continue;
                };
                let target = self
                    .parent_ast
                    .items
                    .iter()
                    .find_map(|item| match item {
                        Item::Const(c) if c.ident == name => Some(at(self.parent, &c.ident)),
                        _ => None,
                    })
                    .context("missing parent table")?;
                loads.insert(format!(
                    "byte_lookup_import\t{kind}\t{owner}\t{member}\t{}:{pos}\t{target}",
                    self.file.display()
                ));
            }
        }
        ensure!(calls.is_empty(), "additional validator calls");
        if projected {
            let matches = self.rows.lines().filter(|line| loads.contains(*line)).count();
            ensure!(
                loads.len() == 4 && matches == 4 && loads.iter().all(|r| self.rows.lines().any(|l| l == r)),
                "lost a checked class or unchecked edge in the projected validator"
            );
        }
        let mut scanner = scanner.context("missing prefix scan")?;
        if projected {
            // Source offsets can move. Require the same resolved path
            // and the same source file, not just a matching final name.
            scanner.target = scanner.target.rsplit_once(':').context("missing scan position")?.0.to_owned();
        }
        Ok(scanner)
    }
}

impl Scanner {
    pub fn check(&self, src: &Path, copy: &Path, after: Self) -> Result<()> {
        let original = self.target.rsplit_once(':').context("missing prefix location")?.0;
        ensure!(
            self.path == after.path
                && Path::new(original).strip_prefix(src)? == Path::new(&after.target).strip_prefix(copy)?,
            "changed prefix scan implementation"
        );
        Ok(())
    }
}
