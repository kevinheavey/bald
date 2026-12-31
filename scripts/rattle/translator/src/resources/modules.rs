//! Rattle reads module files ahead of time. A private module declared
//! inside a block can be missing despite an explicit Rust path. Require
//! the resolved file, the entire expansion and the complete MIR in both
//! modes before putting its original bytes into the declaration.
use super::{Package, Path, PathBuf, Resolver, Result, Value, ensure, fs, json, resolve};
use anyhow::{Context, bail};
use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};
use syn::{spanned::Spanned, visit::Visit};

#[cfg(test)]
mod tests;

type Key = (PathBuf, usize);
type DropPath = (String, String);
type Moves = BTreeMap<Key, (PathBuf, String)>;

struct Site {
    file: PathBuf,
    ident: usize,
    name: String,
    target: String,
    attr: Range<usize>,
    semi: Range<usize>,
}

struct Candidate<'a>(&'a Path, &'a mut Vec<Site>);

impl<'ast> Visit<'ast> for Candidate<'_> {
    fn visit_stmt(&mut self, stmt: &'ast syn::Stmt) {
        if let syn::Stmt::Item(syn::Item::Mod(item)) = stmt
            && matches!(item.vis, syn::Visibility::Inherited)
            && item.unsafety.is_none()
            && let Some(semi) = item.semi
            && item.attrs.iter().all(|a| a.path().is_ident("path") || a.path().is_ident("cfg"))
            && let Some(attr) = item.attrs.iter().find(|a| a.path().is_ident("path"))
            && item.attrs.iter().filter(|a| a.path().is_ident("path")).count() == 1
            && let syn::Meta::NameValue(meta) = &attr.meta
            && let syn::Expr::Lit(value) = &meta.value
            && let syn::Lit::Str(literal) = &value.lit
        {
            self.1.push(Site {
                file: self.0.into(),
                ident: item.ident.span().byte_range().start,
                name: item.ident.to_string(),
                target: literal.value(),
                attr: attr.span().byte_range(),
                semi: semi.span.byte_range(),
            });
        }
        syn::visit::visit_stmt(self, stmt);
    }
}

fn candidates(src: &Path) -> Result<Vec<Site>> {
    let mut files = vec![];
    crate::specialize::files(src, &mut files)?;
    files.sort();
    let mut sites = vec![];
    for file in files {
        let text = fs::read_to_string(&file)?;
        if text.contains("path")
            && text.contains("mod")
            && let Ok(tree) = syn::parse_file(&text)
        {
            Candidate(&file, &mut sites).visit_file(&tree);
        }
    }
    Ok(sites)
}

pub(crate) fn unpack(output: &str) -> Result<(&str, &str)> {
    let (rows, mir) = output.split_once("modules-complete\n").context("incomplete module inventory")?;
    ensure!(!mir.is_empty(), "missing MIR for module check");
    Ok((rows, mir))
}

fn selected(src: &Path, sites: &[Site], output: &str) -> Result<Moves> {
    let mut result = Moves::new();
    let keys = sites.iter().map(|s| ((&s.file, s.ident), s)).collect::<BTreeMap<_, _>>();
    for row in unpack(output)?.0.lines() {
        if row.starts_with("macro-module\t") {
            continue;
        }
        let fields = row.split('\t').collect::<Vec<_>>();
        let ["module", decl, name, inner] = fields.as_slice() else { bail!("invalid module evidence") };
        let (file, n) = decl.rsplit_once(':').context("invalid module declaration")?;
        let key = (Path::new(file).canonicalize()?, n.parse()?);
        let Some(&site) = keys.get(&(&key.0, key.1)) else { continue };
        let rel = site.file.strip_prefix(src)?;
        let (candidate, _) = resolve(src, src, rel.parent().unwrap(), &site.target)?;
        let (file, start) = crate::storage::at(src, inner)?;
        // The inner span starts at the first token. A leading license
        // comment or blank line therefore need not start at byte zero.
        let leading = fs::read_to_string(&candidate)?;
        ensure!(
            *name == site.name
                && candidate != site.file
                && file.canonicalize()? == candidate
                && leading
                    .get(..start)
                    .is_some_and(|text| text.parse::<proc_macro2::TokenStream>().is_ok_and(|ts| ts.is_empty())),
            "unexpected module file or name"
        );
        ensure!(result.insert(key, (candidate, site.name.clone())).is_none(), "ambiguous local module");
    }
    Ok(result)
}

fn expansion(old: &str, new: &str, mut removed: BTreeSet<DropPath>) -> Result<()> {
    use crate::expansion::tokens;
    let a = tokens(old)?;
    let b = tokens(new)?;
    let (mut old, mut new) = (a.as_slice(), b.as_slice());
    while let Some((prior, tail)) = old.split_first() {
        if Some(prior) == new.first() {
            old = tail;
            new = &new[1..];
            continue;
        }
        ensure!(
            old.len() >= 9
                && old[..4] == ["#", "[", "path", "="]
                && old[5..7] == ["]", "mod"]
                && old[8] == "{"
                && new.starts_with(&old[6..9]),
            "unexpected change to expanded local module"
        );
        let path = syn::parse_str::<syn::LitStr>(&old[4])?.value();
        ensure!(removed.remove(&(path, old[7].clone())), "unmatched module attribute");
        old = &old[6..];
    }
    ensure!(new.is_empty() && removed.is_empty(), "unexpected expanded module body");
    Ok(())
}

pub(crate) fn stage(src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<Vec<Value>> {
    let sites = candidates(src)?;
    if sites.is_empty() {
        return Ok(vec![]);
    }
    ensure!(src.canonicalize()? == src, "expected a canonical module source root");
    let library = r.module_mir(id, p, src, false)?;
    let selected_library = selected(src, &sites, &library)?;
    let tests = r.module_mir(id, p, src, true)?;
    ensure!(selected_library == selected(src, &sites, &tests)?, "local module selection differs under cfg(test)");
    if selected_library.is_empty() {
        return Ok(vec![]);
    }
    crate::script::check_staged_locations(src, id, p, r)?;
    let before = [r.expansion(id, p, src, false, false)?, r.expansion(id, p, src, true, false)?];
    let mut reports = vec![];
    let mut removed = BTreeSet::new();
    let mut files = BTreeMap::<_, Vec<_>>::new();
    for site in sites {
        if let Some((file, _)) = selected_library.get(&(site.file.clone(), site.ident)) {
            ensure!(!selected_library.keys().any(|(path, _)| path == file), "nested block module files");
            files.entry(site.file.clone()).or_default().push((site, file));
        }
    }
    for (file, mut edits) in files {
        let mut source = fs::read_to_string(&file)?;
        edits.sort_by_key(|(site, _)| std::cmp::Reverse(site.semi.end));
        let mut boundary = source.len();
        for (site, target) in edits {
            ensure!(
                site.attr.end < site.ident
                    && site.ident < site.semi.start
                    && site.semi.end <= boundary
                    && source.get(site.semi.clone()) == Some(";"),
                "overlapping module edits"
            );
            boundary = site.attr.start;
            let body = fs::read_to_string(target)?;
            let parsed = syn::parse_file(&body)?;
            ensure!(
                parsed.shebang.is_none()
                    && !body.starts_with('\u{feff}')
                    && !body.contains("include_str")
                    && !body.contains("include_bytes")
                    && !body.contains("macro_export")
                    && !parsed.items.iter().any(|i| matches!(i, syn::Item::Mod(_))),
                "nested, exported or file-dependent module"
            );
            let attr = &source[site.attr.clone()];
            ensure!(!attr.contains("//") && !attr.contains("/*"), "comments inside a module path");
            let whitespace =
                attr.bytes().map(|b| if b == b'\n' || b == b'\r' { b as char } else { ' ' }).collect::<String>();
            source.replace_range(site.semi, &format!(" {{\n{body}\n}}"));
            source.replace_range(site.attr, &whitespace);
            ensure!(removed.insert((site.target, site.name.clone())), "ambiguous block module path");
            reports.push(json!({"rule":"inline block module","classification":"compatibility",
                "file":file.strip_prefix(src)?,"byte":site.ident,"module":site.name,
                "input":target.strip_prefix(src)?,"sha256":crate::reports::digest_bytes(body.as_bytes()),
                "checked":["library","test"],
                "verification":"Compiler-resolved file. Identical expansion except for the module path attribute. Unoptimized qualified MIR matched with impls identified by definition hash."}));
        }
        fs::write(file, source)?;
    }
    for (test, original, expanded) in [(false, library, &before[0]), (true, tests, &before[1])] {
        expansion(expanded, &r.expansion(id, p, src, test, false)?, removed.clone())?;
        let after = r.module_mir(id, p, src, test)?;
        ensure!(unpack(&original)?.1 == unpack(&after)?.1, "inline module changed MIR in test={test}");
    }
    Ok(reports)
}
