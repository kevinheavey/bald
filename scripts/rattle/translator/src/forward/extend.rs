//! Specialize local Extend chains for the concrete callers whose input
//! overrides fold. Keep the original generic trait impl and all other
//! callers. The companion is restricted to a single consuming path.
use super::*;
use lower::{Edits, Items};

#[derive(Default, Serialize)]
pub(super) struct Changes {
    pub(super) roots: BTreeSet<usize>,
    methods: BTreeMap<usize, BTreeMap<usize, String>>,
    #[serde(skip)]
    bounds: BTreeSet<usize>,
}

pub(super) fn plan(plan: &mut Plan, root: &Path, facts: &str, bindings: &BTreeMap<&str, BTreeSet<&str>>) -> Result<()> {
    let Some(it) = plan.families.get("Iterator") else { return Ok(()) };
    if !facts.contains("extend_root\t") || !it.implementations.values().any(|m| m == "fold") {
        return Ok(());
    }
    let mut defs = BTreeMap::new();
    let mut ops = BTreeMap::<_, Vec<_>>::new();
    let mut flow = BTreeMap::<_, Vec<_>>::new();
    let mut calls = BTreeMap::<_, Vec<_>>::new();
    let mut totals = BTreeMap::<_, usize>::new();
    let mut bounds = BTreeSet::new();
    let mut tests = false;
    let mut ordinary = false;
    for row in facts.lines() {
        tests |= row == "--tests--";
        if !row.starts_with("extend_") && !row.starts_with("forward_binding\t") {
            continue;
        }
        match row.split('\t').collect::<Vec<_>>().as_slice() {
            ["extend_impl", key, pos] => {
                ensure!(
                    defs.insert((tests, *key), *pos).is_none_or(|old| old == *pos),
                    "ambiguous Extend implementation"
                );
            }
            ["extend_bound", pos] => {
                bounds.insert(*pos);
            }
            ["extend_op", key, pos, name, target] => {
                ops.entry((tests, *key)).or_default().push((*pos, *name, *target));
            }
            ["extend_flow", key, from, to] => {
                flow.entry((tests, *key)).or_default().push((*from, *to));
            }
            ["extend_root", pos, target, fold] => {
                if it.implementations.get(*fold).is_some_and(|m| m == "fold") {
                    calls.entry(*pos).or_default().push((tests, *target));
                    ordinary |= !tests;
                }
            }
            ["forward_binding", pos, _] => *totals.entry(*pos).or_default() += 1,
            _ => bail!("invalid Extend dispatch record"),
        }
    }
    if calls.is_empty() {
        return Ok(());
    }
    if !ordinary {
        plan.test_only.insert("Extend".into());
    }
    let mut work = Vec::new();
    let resolved = |at: &str| bindings.get(at).is_some_and(|ids| ids.len() == 1);
    for (at, selected) in calls {
        ensure!(
            resolved(at)
                && totals.get(at) == Some(&selected.len())
                && selected.iter().all(|target| defs.get(target) == defs.get(&selected[0])),
            "ambiguous Extend input at {at}"
        );
        let (path, n) = site(root, at)?;
        plan.files.entry(path).or_default().extended.roots.insert(n);
        work.extend(selected);
    }

    let mut done = BTreeSet::new();
    let mut targets = BTreeMap::new();
    while let Some(key) = work.pop() {
        if !done.insert(key) {
            continue;
        }
        let at = *defs.get(&key).context("unresolved local Extend implementation")?;
        let (file, pos) = site(root, at)?;
        let mut body = BTreeMap::new();
        let actions = ops.get(&key).context("missing Extend body")?;
        verify_flow(actions, flow.get(&key).context("missing Extend inputs")?)?;
        for &(location, name, next) in actions {
            let (path, offset) = site(root, location)?;
            ensure!(
                file == path && resolved(location) && body.insert(offset, name.to_owned()).is_none(),
                "ambiguous Extend operation at {location}"
            );
            if name == "extend" {
                let next = (key.0, next);
                let callee = *defs.get(&next).context("unresolved delegated Extend")?;
                ensure!(
                    targets.insert(location, callee).is_none_or(|old| old == callee),
                    "Extend target differs in test mode"
                );
                work.push(next);
            }
        }
        let count = |name: &str| body.values().filter(|s| *s == name).count();
        ensure!(
            count("into_iter") == 1
                && count("for_each") + count("extend") == 1
                && (count("extend") == 0 || count("map") + count("copied") > 0),
            "unsupported Extend consumer at {at}"
        );
        let edits = &mut plan.files.entry(file.clone()).or_default().extended;
        ensure!(
            edits.methods.insert(pos, body.clone()).is_none_or(|old| old == body),
            "Extend body differs in test mode"
        );
        if edits.bounds.is_empty() {
            let prefix = format!("{}:", file.display());
            for bound in &bounds {
                if let Some(n) = bound.strip_prefix(&prefix) {
                    edits.bounds.insert(n.parse()?);
                }
            }
        }
    }
    Ok(())
}

const SUPPORT: &str = "crate::__bald_dispatch::extended";

fn verify_flow(actions: &[(&str, &str, &str)], flow: &[(&str, &str)]) -> Result<()> {
    let method = |site: &str| actions.iter().find_map(|&(at, name, _)| (at == site).then_some(name));
    let mut inputs = BTreeSet::new();
    for &(from, to) in flow {
        let produced = matches!(method(from), Some("into_iter" | "map" | "copied"));
        ensure!(produced || matches!(from, "local" | "input"), "opaque Extend input");
        if to == "let" && produced {
            continue;
        }
        let (kind, site) = to.split_once(':').context("Extend input escapes the iterator chain")?;
        let ok = match (kind, method(site)) {
            ("receiver", Some("into_iter")) => from == "input",
            ("receiver", Some("size_hint" | "map" | "copied" | "for_each")) => from != "input",
            ("argument", Some("extend")) => from != "input",
            _ => false,
        };
        ensure!(ok && inputs.insert(site), "Extend input escapes the iterator chain");
    }
    ensure!(inputs.len() == actions.len(), "incomplete Extend chain");
    Ok(())
}

fn replace_trait(edits: &mut Edits, path: &syn::Path, new: &str) -> Result<()> {
    let last = path.segments.last().context("missing trait name")?;
    ensure!(matches!(last.arguments, syn::PathArguments::AngleBracketed(_)), "missing trait arguments");
    edits.put(path.span().byte_range().start..last.ident.span().byte_range().end, format!("{SUPPORT}::{new}"));
    Ok(())
}

// Copying a function can duplicate local static storage, expand a macro
// in a different context or change the identity of a nested definition.
struct Restricted<'a>(bool, &'a syn::Ident);
impl<'a> Visit<'a> for Restricted<'_> {
    fn visit_path(&mut self, path: &'a syn::Path) {
        if path.segments.first().is_some_and(|s| s.ident == *self.1) {
            self.0 = true;
        }
        syn::visit::visit_path(self, path);
    }
    fn visit_item(&mut self, _: &'a syn::Item) {
        self.0 = true;
    }
    fn visit_macro(&mut self, _: &'a syn::Macro) {
        self.0 = true;
    }
    fn visit_attribute(&mut self, _: &'a syn::Attribute) {
        self.0 = true;
    }
    fn visit_expr_const(&mut self, _: &'a syn::ExprConst) {
        self.0 = true;
    }
    fn visit_expr_unsafe(&mut self, _: &'a syn::ExprUnsafe) {
        self.0 = true;
    }
}

fn inline(a: &syn::Attribute) -> bool {
    if a.path().is_ident("inline") || a.path().is_ident("doc") {
        return true;
    }
    if !a.path().is_ident("cfg_attr") {
        return false;
    }
    let Ok(args) = a.parse_args_with(syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated) else {
        return false;
    };
    args.len() == 2 && args[1].path().is_ident("inline")
}

impl Changes {
    fn method(
        &self,
        input: &str,
        items: &Items<'_>,
        imp: &syn::ItemImpl,
        f: &syn::ImplItemFn,
        body: &BTreeMap<usize, String>,
    ) -> Result<String> {
        ensure!(
            f.sig.ident == "extend"
                && f.sig.generics.where_clause.is_none()
                && f.attrs.iter().all(inline)
                && imp.unsafety.is_none()
                && imp.defaultness.is_none()
                && imp.attrs.iter().all(|a| a.path().is_ident("cfg") || a.path().is_ident("doc")),
            "unsupported attributed or specialized Extend declaration"
        );
        let mut params = f.sig.generics.params.iter();
        let Some(syn::GenericParam::Type(param)) = params.next() else { bail!("missing Extend input") };
        let mut restricted = Restricted(false, &param.ident);
        restricted.visit_block(&f.block);
        ensure!(
            !restricted.0,
            "cannot duplicate an Extend body with explicit uses of the input type, local items, attributes, macros or unsafe code"
        );
        let Some(syn::TypeParamBound::Trait(b)) = param.bounds.first() else { bail!("missing IntoIterator") };
        ensure!(
            params.next().is_none()
                && param.bounds.len() == 1
                && param.attrs.is_empty()
                && b.lifetimes.is_none()
                && self.bounds.contains(&b.path.span().byte_range().start),
            "unsupported or unresolved Extend input bound"
        );
        let mut head = Edits::default();
        let (_, path, _) = imp.trait_.as_ref().context("Extend without a trait")?;
        replace_trait(&mut head, path, "ExtendFold")?;
        let header =
            head.within(input, imp.span().byte_range().start..imp.brace_token.span.open().byte_range().start)?;
        let mut edits = Edits::default();
        edits.put(f.sig.ident.span().byte_range(), "__bald_extend");
        replace_trait(&mut edits, &b.path, "IntoFold")?;
        let range = f.span().byte_range();
        for (&at, name) in body {
            let m = items.methods.get(&at).context("macro-generated Extend operation")?;
            let arity = usize::from(matches!(name.as_str(), "extend" | "map" | "for_each"));
            ensure!(
                range.contains(&at)
                    && m.method == name
                    && m.attrs.is_empty()
                    && m.turbofish.is_none()
                    && m.args.len() == arity,
                "unexpected Extend operation"
            );
            let replacement = match name.as_str() {
                "map" => "__bald_map",
                "copied" => {
                    edits.insert(m.paren_token.span.close().byte_range().start, "|__bald_item| *__bald_item");
                    "__bald_map"
                }
                "into_iter" => "__bald_into_fold",
                "size_hint" => "__bald_size_hint",
                "for_each" => "__bald_for_each",
                "extend" => "__bald_extend",
                _ => bail!("unknown Extend operation"),
            };
            edits.put(m.method.span().byte_range(), replacement);
        }
        let method = edits.within(input, range)?;
        Ok(format!("{header}{{ {method} }}"))
    }

    pub(super) fn rewrite(&self, input: &str, items: &Items<'_>, edits: &mut Edits, tests: bool) -> Result<()> {
        if self.roots.is_empty() && self.methods.is_empty() {
            return Ok(());
        }
        let mut imports = BTreeMap::<_, BTreeSet<_>>::new();
        let end = |at| items.modules.iter().filter(|m| m.contains(&at)).map(|m| m.end).min().unwrap_or(input.len());
        let cfg = if tests { "#[cfg(test)]\n" } else { "" };
        for n in &self.roots {
            let m = items.methods.get(n).context("Extend caller in an opaque macro")?;
            ensure!(
                m.method == "extend" && m.turbofish.is_none() && m.attrs.is_empty() && m.args.len() == 1,
                "unsupported Extend call"
            );
            let arg = m.args[0].span().byte_range();
            edits.put(m.method.span().byte_range(), "__bald_extend");
            edits.insert(arg.start, format!("{SUPPORT}::FoldInput("));
            edits.insert(arg.end, ")");
            imports.entry(end(*n)).or_default().insert("ExtendFold");
        }
        let mut seen = BTreeSet::new();
        for imp in &items.implementations {
            for item in &imp.items {
                let syn::ImplItem::Fn(f) = item else { continue };
                let n = f.sig.ident.span().byte_range().start;
                let Some(body) = self.methods.get(&n) else { continue };
                ensure!(seen.insert(n), "ambiguous Extend body");
                let code = self.method(input, items, imp, f, body)?;
                edits.insert(end(n), format!("\n{cfg}{code}\n"));
                imports.entry(end(n)).or_default().extend(["MapFold", "ExtendIter", "ExtendFold"]);
            }
        }
        ensure!(seen.len() == self.methods.len(), "missing Extend implementation");
        for (at, names) in imports {
            let list = names.into_iter().map(|n| format!("{n} as _")).collect::<Vec<_>>().join(", ");
            edits.insert(at, format!("\n{cfg}#[allow(unused_imports)]\nuse {SUPPORT}::{{{list}}};\n"));
        }
        Ok(())
    }
}
