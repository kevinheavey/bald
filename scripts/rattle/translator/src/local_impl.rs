//! Specialize a function-local inherent implementation at Rust's opaque
//! C void type. Keep the data type, every method and all call sites. No
//! other implementation or caller can be selected silently.
use crate::{graph::Package, resolve::Resolver, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    ops::Range,
    path::{Path, PathBuf},
};
use syn::{spanned::Spanned, visit::Visit};

#[cfg(test)]
mod tests;

const VOID: &str = "::core::ffi::c_void";
type Key = (PathBuf, usize);
type Sites = BTreeMap<Key, Vec<Range<usize>>>;

#[derive(PartialEq, Debug)]
struct Instance {
    key: Key,
    generic: bool,
    uses: usize,
    paths: Vec<Range<usize>>,
}

struct Evidence<'a> {
    instances: BTreeMap<&'a str, Instance>,
    calls: Vec<&'a str>,
    mir: &'a str,
}

fn parse<'a>(src: &Path, text: &'a str) -> Result<Evidence<'a>> {
    let (rows, mir) = text.split_once("instances-complete\n").context("missing local implementation evidence")?;
    ensure!(mir.starts_with("body "), "missing instantiated MIR");
    let mut calls = vec![];
    let mut instances = BTreeMap::new();
    for row in rows.lines() {
        let fields = row.split('\t').collect::<Vec<_>>();
        match fields.as_slice() {
            ["call", _, _] => calls.push(row),
            ["impl", id, mode, site, uses] => {
                let key = at(src, site)?;
                let generic = match *mode {
                    "generic" => true,
                    "concrete" => false,
                    _ => bail!("invalid implementation mode"),
                };
                let uses = uses.parse()?;
                let instance = Instance { key, generic, uses, paths: vec![] };
                ensure!(uses > 0 && instances.insert(*id, instance).is_none(), "ambiguous local implementation");
            }
            ["path", id, lo, hi] => {
                let item = instances.get_mut(id).context("unowned type path")?;
                let (file, start) = at(src, lo)?;
                let (end_file, end) = at(src, hi)?;
                ensure!(
                    file == item.key.0 && end_file == file && start > item.key.1 && start < end,
                    "invalid parameter span"
                );
                item.paths.push(start..end);
            }
            _ => bail!("unknown local implementation evidence"),
        }
    }
    for item in instances.values_mut() {
        item.paths.sort_by_key(|s| s.start);
        ensure!(
            !item.paths.is_empty() && item.paths.windows(2).all(|w| w[0].end <= w[1].start),
            "ambiguous type paths"
        );
    }
    ensure!(!calls.is_empty() && !instances.is_empty(), "incomplete implementation evidence");
    Ok(Evidence { instances, calls, mir })
}

fn selected(before: &Evidence<'_>) -> Result<Sites> {
    let mut sites = Sites::new();
    for item in before.instances.values().filter(|item| item.generic) {
        ensure!(sites.insert(item.key.clone(), item.paths.clone()).is_none(), "repeated implementation source");
    }
    ensure!(!sites.is_empty(), "no active local implementation");
    Ok(sites)
}

impl Evidence<'_> {
    fn compare(&self, after: &Self, expected: &Sites) -> Result<()> {
        ensure!(self.calls == after.calls, "specialization changed a resolved call");
        ensure!(self.mir == after.mir, "specialization changed instantiated Rust MIR");
        ensure!(self.instances.keys().eq(after.instances.keys()), "specialization changed the set of implementations");
        for (id, item) in &self.instances {
            let now = &after.instances[id];
            ensure!(
                !now.generic && now.uses == item.uses && now.key.0 == item.key.0,
                "changed local implementation uses"
            );
            if item.generic {
                ensure!(expected.get(&item.key) == Some(&now.paths), "replacement did not resolve to the C void type");
            }
        }
        Ok(())
    }
}

#[derive(Default)]
struct ImplSyntax<'a>(BTreeMap<usize, &'a syn::ItemImpl>);
impl<'ast> Visit<'ast> for ImplSyntax<'ast> {
    fn visit_item_impl(&mut self, i: &'ast syn::ItemImpl) {
        self.0.insert(i.impl_token.span.byte_range().start, i);
        syn::visit::visit_item_impl(self, i);
    }
}

// A name in a macro, qualified path, nested item or cfg-disabled method
// could be invisible to the selected type checker. Require direct paths
// and account for every occurrence in the unexpanded method sources too.
struct Params<'a> {
    name: &'a syn::Ident,
    paths: Vec<Range<usize>>,
    identifiers: Vec<Range<usize>>,
    unsupported: bool,
}

impl<'ast> Visit<'ast> for Params<'_> {
    fn visit_ident(&mut self, id: &'ast syn::Ident) {
        if id == self.name {
            self.identifiers.push(id.span().byte_range());
        }
    }
    fn visit_type_path(&mut self, t: &'ast syn::TypePath) {
        if t.qself.is_none() && t.path.is_ident(self.name) {
            self.paths.push(t.span().byte_range());
        }
        syn::visit::visit_type_path(self, t);
    }
    fn visit_item(&mut self, _: &'ast syn::Item) {
        self.unsupported = true
    }
    fn visit_macro(&mut self, _: &'ast syn::Macro) {
        self.unsupported = true
    }
    fn visit_attribute(&mut self, a: &'ast syn::Attribute) {
        self.unsupported |= !["allow", "doc", "inline", "cold", "must_use"].iter().any(|tag| a.path().is_ident(tag));
    }
}

fn validate(i: &syn::ItemImpl, paths: &[Range<usize>], source: &str) -> Result<Range<usize>> {
    let g = &i.generics;
    ensure!(
        i.attrs.is_empty()
            && i.defaultness.is_none()
            && i.unsafety.is_none()
            && i.trait_.is_none()
            && g.params.len() == 1
            && g.where_clause.is_none(),
        "unsupported local implementation header"
    );
    let t = g.type_params().next().context("expected one local type parameter")?;
    ensure!(t.attrs.is_empty() && t.bounds.is_empty() && t.default.is_none(), "constrained local parameter");
    let syn::Type::Path(owner) = i.self_ty.as_ref() else { bail!("indirect local owner") };
    ensure!(
        owner.qself.is_none() && owner.path.leading_colon.is_none() && owner.path.segments.len() == 1,
        "expected direct local owner"
    );
    let syn::PathArguments::AngleBracketed(a) = &owner.path.segments[0].arguments else {
        bail!("indirect type arguments")
    };
    ensure!(
        a.args.len() == 1
            && matches!(a.args.first(),Some(syn::GenericArgument::Type(syn::Type::Path(param)))
             if param.qself.is_none() && param.path.is_ident(&t.ident)),
        "indirect local parameter"
    );
    let mut check = Params { name: &t.ident, paths: vec![], identifiers: vec![], unsupported: false };
    check.visit_type(&i.self_ty);
    for member in &i.items {
        let syn::ImplItem::Fn(method) = member else { bail!("non-method in local implementation") };
        ensure!(
            method.sig.abi.is_none() && method.sig.asyncness.is_none() && method.defaultness.is_none(),
            "unsupported local method ABI"
        );
        check.visit_impl_item_fn(method);
    }
    let param = g.span().byte_range();
    let header = &source[param.clone()];
    ensure!(
        !header.contains(['\n', '\r', '/'])
            && !check.unsupported
            && check.identifiers == check.paths
            && check.paths == paths
            && paths.iter().all(|p| source.get(p.clone()).is_some_and(|s| t.ident == s)),
        "unaccounted local parameter use, macro or attribute"
    );
    Ok(param)
}

fn rewrite(src: &Path, sites: &Sites) -> Result<(Sites, Vec<Value>)> {
    let mut by_file = BTreeMap::<_, Vec<_>>::new();
    for (key, paths) in sites {
        by_file.entry(&key.0).or_default().push((key, paths));
    }
    let mut expected = Sites::new();
    let mut reports = vec![];
    for (file, items) in by_file {
        let text = fs::read_to_string(file)?;
        let tree = syn::parse_file(&text)?;
        let mut syntax = ImplSyntax::default();
        syntax.visit_file(&tree);
        let mut out = String::new();
        let mut cursor = 0;
        for (key, paths) in items {
            let i = syntax.0.get(&key.1).context("missing local implementation syntax")?;
            let param = validate(i, paths, &text)?;
            out.push_str(text.get(cursor..param.start).context("overlapping implementation headers")?);
            cursor = param.end;
            if !text[cursor..].starts_with(char::is_whitespace) {
                out.push(' ');
            }
            let mut updated = vec![];
            for path in paths {
                out.push_str(text.get(cursor..path.start).context("overlapping type parameters")?);
                let start = out.len();
                out.push_str(VOID);
                updated.push(start..out.len());
                cursor = path.end;
            }
            expected.insert(key.clone(), updated);
            reports.push(json!({"rule":"function-local C void implementation","classification":"compatibility",
                "file":file.strip_prefix(src)?,"byte":key.1,"parameter":i.generics.type_params().next().unwrap().ident.to_string(),
                "type":VOID,"paths":paths.len(),"checked":["library","test"],
                "verification":"The compiler resolved all uses of the function-local implementation. Qualified MIR after instantiating the original at C void matched, including promotions, constant evaluation and callers."}));
        }
        out.push_str(&text[cursor..]);
        fs::write(file, out)?;
    }
    Ok((expected, reports))
}

pub(crate) fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<Vec<Value>> {
    let library = r.local_impl(id, p, src, false)?;
    let tests = r.local_impl(id, p, src, true)?;
    let a = parse(src, &library)?;
    let b = parse(src, &tests)?;
    let sites = selected(&a)?;
    ensure!(sites == selected(&b)?, "local type use differs under cfg(test)");
    crate::script::check_staged_locations(src, id, p, r)?;
    let (expected, reports) = rewrite(src, &sites)?;
    for (test, before) in [(false, a), (true, b)] {
        let input = r.local_impl(id, p, src, test)?;
        before
            .compare(&parse(src, &input)?, &expected)
            .with_context(|| format!("checking local implementation, test={test}"))?;
    }
    Ok(reports)
}
