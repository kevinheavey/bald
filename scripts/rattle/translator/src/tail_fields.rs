//! A cross-crate partial move may leave inaccessible fields to drop.
//! Keep the fields private. Move the extraction into the owner's crate,
//! only when the remaining MIR is a return and owner cleanup, or all
//! other fields are Copy and the owner has no other outstanding uses.
use crate::{
    emit,
    graph::{Graph, ident},
    resolve::Resolver,
};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};
use syn::{Expr, Item, Visibility, spanned::Spanned, visit::Visit};

pub struct Staged {
    _files: tempfile::TempDir,
    pub edits: BTreeMap<String, Value>,
}

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Site {
    start: usize,
    end: usize,
    provider: String,
    record: String,
    field: String,
    drops: Vec<String>,
}
fn inventory(graph: &Graph, name: &str, trace: &str) -> Result<BTreeSet<Site>> {
    let p = &graph[name];
    let position = |s: &str| -> Result<usize> {
        let (path, byte) = s.rsplit_once(':').context("missing move offset")?;
        ensure!(Path::new(path) == p.src.join("lib.rs"), "tail field move outside crate root");
        Ok(byte.parse()?)
    };
    let mut sites = BTreeSet::new();
    for line in trace.lines() {
        let fields = line.split('\t').collect::<Vec<_>>();
        let ["extract", lo, hi, dep, record, field, drops] = fields.as_slice() else {
            bail!("unknown tail field evidence")
        };
        let providers = p.deps.iter().filter(|n| ident(n) == *dep).collect::<Vec<_>>();
        let [provider] = providers.as_slice() else { bail!("expected a unique direct provider for {dep}") };
        let site = Site {
            start: position(lo)?,
            end: position(hi)?,
            provider: (**provider).clone(),
            record: record.to_string(),
            field: field.to_string(),
            drops: if drops.is_empty() { vec![] } else { drops.split(',').map(String::from).collect() },
        };
        ensure!(sites.insert(site), "ambiguous tail field move");
    }
    Ok(sites)
}

#[derive(Default)]
struct Reads(BTreeMap<(usize, usize), (String, String)>);
impl<'a> Visit<'a> for Reads {
    fn visit_expr_field(&mut self, f: &'a syn::ExprField) {
        if let Expr::Path(p) = f.base.as_ref()
            && let Some(local) = p.path.get_ident()
            && p.qself.is_none()
            && p.attrs.is_empty()
            && f.attrs.is_empty()
            && let syn::Member::Named(field) = &f.member
        {
            let pos = f.span().byte_range();
            self.0.insert((pos.start, pos.end), (local.to_string(), field.to_string()));
        }
        syn::visit::visit_expr_field(self, f);
    }
}

fn helper(text: &str, site: &Site, name: &str) -> Result<String> {
    let syntax = syn::parse_file(text)?;
    let records = syntax
        .items
        .iter()
        .filter_map(|i| match i {
            Item::Struct(s) if s.ident == site.record => Some(s),
            _ => None,
        })
        .collect::<Vec<_>>();
    let [s] = records.as_slice() else { bail!("expected one root struct for {}", site.record) };
    ensure!(
        matches!(s.vis, Visibility::Public(_))
            && s.generics.where_clause.is_none()
            && s.generics
                .params
                .iter()
                .all(|p| matches!(p,syn::GenericParam::Lifetime(l) if l.bounds.is_empty() && l.attrs.is_empty()))
            && s.fields.iter().all(|f| f.attrs.iter().all(|a| a.path().is_ident("doc"))),
        "expected an unconditional field list and only lifetime parameters"
    );
    let field = s
        .fields
        .iter()
        .find(|f| f.ident.as_ref().is_some_and(|id| id == &site.field))
        .context("missing public field")?;
    ensure!(matches!(field.vis, Visibility::Public(_)), "private field extraction");
    let ty = &text[field.ty.span().byte_range()];
    let args = if s.generics.params.is_empty() { "" } else { &text[s.generics.span().byte_range()] };
    Ok(format!(
        "\n#[doc(hidden)]\n#[inline(always)]\npub fn {name}{args}(owner: {}{args}) -> {ty} {{ owner.{} }}\n",
        site.record, site.field
    ))
}

// Avoid building MIR for a consumer unless a direct dependency actually
// declares a mixed-visibility record with a field read at the crate root.
fn discover(graph: &Graph, order: &[String], failures: &mut Vec<(String, String)>) -> Result<BTreeSet<String>> {
    let mut provided = BTreeMap::new();
    let mut candidates = BTreeSet::new();
    let resolver = Resolver::new(graph)?;
    for name in order {
        let p = &graph[name];
        let Ok(file) = syn::parse_file(&fs::read_to_string(p.src.join("lib.rs"))?) else { continue };
        let mut fields = BTreeSet::new();
        for item in &file.items {
            if let Item::Struct(s) = item
                && matches!(s.vis, Visibility::Public(_))
                && s.fields.iter().any(|f| !matches!(f.vis, Visibility::Public(_)))
            {
                for f in &s.fields {
                    if let Some(id) = &f.ident
                        && matches!(f.vis, Visibility::Public(_))
                    {
                        fields.insert(id.to_string());
                    }
                }
            }
        }
        provided.insert(name, fields);
        let mut reads = Reads::default();
        reads.visit_file(&file);
        if !p
            .deps
            .iter()
            .any(|dep| provided.get(dep).is_some_and(|fields| reads.0.values().any(|(_, f)| fields.contains(f))))
        {
            continue;
        }
        let inspect = |test| inventory(graph, name, &resolver.tail_fields(&ident(name), p, test)?);
        match inspect(p.test) {
            Ok(sites) if sites.is_empty() => (),
            Ok(_) => {
                candidates.insert(name.clone());
            }
            Err(e) => failures.push((name.clone(), format!("checking field moves: {e:#}"))),
        }
    }
    Ok(candidates)
}

/// Never expose a partially edited graph, even when rechecking a provider
/// fails. On a batch failure, isolate unsupported consumers so unrelated
/// packages can still be translated.
pub fn automatic<'a>(
    graph: &'a Graph,
    order: &[String],
    failures: &mut Vec<(String, String)>,
) -> Result<(std::borrow::Cow<'a, Graph>, Option<Staged>)> {
    use std::borrow::Cow;
    let candidates = discover(graph, order, failures)?;
    let unchanged = (Cow::Borrowed(graph), None);
    if candidates.is_empty() {
        return Ok(unchanged);
    }
    let attempt = |names: &BTreeSet<String>| -> Result<_> {
        let mut trial = graph.clone();
        let staged = stage(&mut trial, order, names)?;
        Ok((Cow::Owned(trial), Some(staged)))
    };
    let error = match attempt(&candidates) {
        Ok(result) => return Ok(result),
        Err(error) => error,
    };
    let mut retained = BTreeSet::new();
    if candidates.len() > 1 {
        for name in &candidates {
            match attempt(&BTreeSet::from([name.clone()])) {
                Ok(_) => {
                    retained.insert(name.clone());
                }
                Err(e) => failures.push((name.clone(), format!("tail field extraction: {e:#}"))),
            }
        }
        if retained.is_empty() {
            return Ok(unchanged);
        }
        if retained != candidates {
            return match attempt(&retained) {
                Ok(result) => Ok(result),
                Err(e) => {
                    failures.extend(retained.into_iter().map(|n| (n, format!("combined field extractions: {e:#}"))));
                    Ok(unchanged)
                }
            };
        }
    }
    failures.extend(candidates.into_iter().map(|n| (n, format!("tail field extraction: {error:#}"))));
    Ok(unchanged)
}

fn stage(graph: &mut Graph, order: &[String], selected: &BTreeSet<String>) -> Result<Staged> {
    let mut result = Staged { _files: tempfile::tempdir()?, edits: BTreeMap::new() };
    if selected.is_empty() {
        return Ok(result);
    }
    let mut changes = BTreeMap::<String, Vec<Value>>::new();
    let mut bodies = BTreeMap::new();
    let mut helpers = BTreeMap::new();
    let original = Resolver::new(graph)?;
    for name in selected {
        ensure!(order.contains(name), "tail field consumer outside generated closure: {name}");
        let p = &graph[name];
        let inspect = |test| inventory(graph, name, &original.tail_fields(&ident(name), p, test)?);
        let sites = inspect(false)?;
        ensure!(sites == inspect(true)?, "tail field moves differ in test mode");
        ensure!(!sites.is_empty(), "no eligible field extraction in {name}");
        let original_text = fs::read_to_string(p.src.join("lib.rs"))?;
        let mut text = original_text.clone();
        let mut reads = Reads::default();
        reads.visit_file(&syn::parse_file(&text)?);
        let mut limit = text.len();
        for site in sites.into_iter().rev() {
            ensure!(order.contains(&site.provider), "provider outside generated closure");
            let (local, field) =
                reads.0.get(&(site.start, site.end)).context("expected a direct local field expression")?;
            ensure!(site.end <= limit && field == &site.field, "overlapping or inconsistent field moves");
            let owner = &site.provider;
            // Generated functions must also pass providers which deny
            // non_snake_case. Distinct names can fold to the same spelling,
            // so compare helper bodies before sharing a declaration below.
            let key = format!("__rattle_extract_{}_{}", site.record, field).to_lowercase();
            syn::parse_str::<syn::Ident>(&key)?;
            let source = fs::read_to_string(graph[owner].src.join("lib.rs"))?;
            ensure!(!source.contains(&key) && !original_text.contains(&key), "field helper name collision");
            let code = helper(&source, &site, &key)?;
            let entry = helpers.entry((owner.clone(), key.clone())).or_insert_with(|| code.clone());
            ensure!(entry == &code, "ambiguous field helper");
            let dep = ident(owner);
            text.replace_range(site.start..site.end, &format!("::{dep}::{key}({local})"));
            limit = site.start;
            let reason = if site.drops.is_empty() { "sole owning field" } else { "return with ordered drops" };
            let info = json!({"consumer":name,"provider":owner,"record":site.record,"field":field,"byte":site.start,
                "reason":reason,
                "helper":key,"cleanup":site.drops});
            for package in [name, owner] {
                changes.entry(package.clone()).or_default().push(info.clone());
            }
        }
        bodies.insert(name.clone(), text);
    }
    drop(original);
    for ((owner, _), code) in helpers {
        if !bodies.contains_key(&owner) {
            bodies.insert(owner.clone(), fs::read_to_string(graph[&owner].src.join("lib.rs"))?);
        }
        bodies.get_mut(&owner).unwrap().push_str(&code);
    }
    for (name, text) in bodies {
        let p = graph.get_mut(&name).unwrap();
        crate::script::check_locations(&p.src)?;
        let hash = emit::hash(&p.src)?;
        let projected = crate::resources::snapshot(p, &result._files.path().join(ident(&name)))?;
        fs::write(projected.src.join("lib.rs"), text)?;
        *p = projected;
        let tail = changes[&name].iter().all(|c| c["reason"] == "return with ordered drops");
        let rule = if tail { "tail field extraction" } else { "owned field extraction" };
        result.edits.insert(name.clone(),json!({"rule":rule,"classification":"experimental",
            "original_sha256":hash,"sites":changes[&name],
            "verification":"rustc checked the return and ordered drops, or a fresh owner with only Copy fields left. Both revised crates are rechecked together in both modes.",
            "limit":"Adds a public hidden consuming function to the generated provider. No guarantee of inlining or identical stack use."}));
    }
    // A fresh directory is essential. Earlier metadata has no helper.
    let revised = Resolver::new(graph)?;
    for name in result.edits.keys() {
        for test in [false, true] {
            let trace = revised.tail_fields(&ident(name), &graph[name], test)?;
            if selected.contains(name) {
                ensure!(trace.is_empty(), "unresolved field move after extraction")
            }
        }
    }
    Ok(result)
}

#[cfg(test)]
mod tests;
