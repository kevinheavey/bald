//! Close the generic volatile access family over the actual consumers.
//! First add only a marker trait, its bounds and empty implementations.
//! Compile the entire application with those changes and unchanged operations.
//! Redirect the two operations only in the later Rattle generation stage.
use super::*;
use crate::{
    graph::Package,
    resolve::Resolver,
    test_scope::TestScope,
    volatile::{Caller, Family, MARKER, Projection, TRAIT},
};
use anchors::{Change, Edit};
#[cfg(test)]
mod tests;

fn candidate(ev: &Evidence) -> bool {
    ["read_volatile", "write_volatile"].iter().all(|op| {
        let suffix = format!(":core::ptr::{op}");
        ev.calls.values().flatten().any(|(name, args)| {
            name.starts_with("core:") && name.ends_with(&suffix) && args.starts_with("core::mem::MaybeUninit<")
        })
    })
}

fn bounds(p: &Package, family: &Family) -> Result<Change> {
    let original = p.cargo_source.as_ref().context("volatile bounds need a private projection")?;
    let source = &family.methods.values().next().context("missing volatile methods")?.location.file;
    let file = p.src.join(source);
    let mut code = fs::read_to_string(&file)?;
    let parsed = syn::parse_file(&code)?;
    let mut methods = BTreeMap::new();
    for item in &parsed.items {
        let syn::Item::Impl(block) = item else { continue };
        if block.trait_.is_some() || block.generics.params.len() != 1 {
            continue;
        }
        let Some(t) = block.generics.type_params().next() else { continue };
        for member in &block.items {
            let syn::ImplItem::Fn(f) = member else { continue };
            methods.insert(f.sig.ident.span().byte_range().start, (&t.ident, f));
        }
    }
    let mut edits = vec![];
    for (key, method) in &family.methods {
        ensure!(method.location.file == *source, "volatile family spans multiple files");
        let (t, f) = methods.remove(&method.location.byte).context("volatile method outside a direct inherent impl")?;
        let sig = &f.sig;
        ensure!(
            *t == method.parameter
                && sig.generics.params.is_empty()
                && sig.generics.where_clause.is_none()
                && sig.asyncness.is_none()
                && sig.constness.is_none()
                && sig.abi.is_none()
                && key.rsplit("::").next() == Some(sig.ident.to_string().as_str()),
            "unsupported volatile signature at {key}"
        );
        let pos = f.block.brace_token.span.open().byte_range().start;
        edits.push(Edit { range: pos..pos, replacement: format!(" where {t}: crate::{MARKER} "), prefix: 0 });
    }
    edits.sort_by_key(|e| e.range.start);
    for edit in edits.iter().rev() {
        code.insert_str(edit.range.start, &edit.replacement);
    }
    ensure!(!fs::read_to_string(&file)?.contains(MARKER), "volatile marker name conflict");
    syn::parse_file(&code)?;
    fs::write(&file, code)?;
    let root = p.src.join("lib.rs");
    let mut text = fs::read_to_string(&root)?;
    if root != file {
        ensure!(!text.contains(MARKER), "volatile marker root name conflict");
    }
    text.push_str(TRAIT);
    syn::parse_file(&text)?;
    fs::write(&root, text)?;
    let mut report = json!({
        "rule":"closed volatile access family","source":source,"methods":family.identity().methods,
        "volatile_sites":family.accesses.len(),"scope":"selected application only",
    });
    if root != file {
        report["additional_source"] = json!("lib.rs");
    }
    Ok(Change { file, path: original.join(source), edits, report })
}

fn implementation(p: &Package, provider: &str, caller: &Caller) -> Result<Change> {
    let ty = &caller.payload;
    let source = &ty.location.file;
    let file = p.src.join(source);
    let mut code = fs::read_to_string(&file)?;
    let (name, _) = ty.declaration(&code)?;
    ensure!(!code.contains(MARKER), "volatile marker name conflict");
    code.push_str(&format!(
        "\n// SAFETY: the selected compiler verified the two adjacent pointer words.\nunsafe impl ::{provider}::{MARKER} for {name} {{}}\n"
    ));
    syn::parse_file(&code)?;
    fs::write(&file, code)?;
    Ok(Change {
        file,
        path: p.cargo_source.as_ref().context("volatile payload needs projection")?.join(source),
        edits: vec![],
        report: json!({"rule":"closed volatile payload","source":source,"provider":provider,"calls":caller.calls,
            "payload":ty.name,"rust_fields":ty.fields,"scope":"selected application only"}),
    })
}

fn observations(r: &Resolver<'_>, p: &Package, id: &str, provider: &str) -> Result<[String; 2]> {
    let inspect = |test| r.volatile(id, p, &p.src, test, provider);
    let regular = inspect(false)?;
    let (test, _) = TestScope::inspect(id, p, r, || inspect(true))?;
    Ok([regular, test.context("volatile application requires complete test bindings")?])
}

fn control(r: &Resolver<'_>, p: &Package, id: &str) -> Result<Vec<String>> {
    [false, true]
        .into_iter()
        .map(|test| {
            r.check_lints(id, p, &p.src, test)?;
            r.qualified_mir(id, p, &p.src, test)
        })
        .collect()
}

fn propose(
    graph: &Graph,
    order: &[String],
    provider: &str,
    ev: &Evidence,
    dir: &Path,
) -> Result<BTreeMap<String, (Package, Change)>> {
    let unit = ident(provider);
    let selected = order.iter().filter(|n| graph[*n].deps.contains(provider)).collect::<Vec<_>>();
    ensure!(!selected.is_empty(), "missing direct consumer");
    let names = selected.iter().map(|n| ident(n)).collect::<BTreeSet<_>>();
    ensure!(ev.consumers.keys().all(|n| names.contains(n)), "unselected volatile consumer");
    fs::create_dir(dir)?;
    let mut work = graph.clone();
    let mut members = vec![provider.to_string()];
    members.extend(selected.iter().map(|s| (*s).clone()));
    for name in &members {
        let p = &graph[name];
        ensure!(
            p.cargo_source.is_none()
                && !p.test
                && p.binaries.is_empty()
                && p.edition != "2015"
                && p.volatile.is_none()
                && p.blockers.is_empty(),
            "require an unmodified selected library for {name}"
        );
        let copy = crate::resources::snapshot(p, &dir.join(ident(name)))?;
        work.insert(name.clone(), copy);
    }
    let r = Resolver::new(&work)?;
    let mut controls = BTreeMap::new();
    let p = &work[provider];
    let [rows, test] = observations(&r, p, &unit, &unit)?;
    let family = Family::inspect(&p.src, &rows)?;
    ensure!(family == Family::inspect(&p.src, &test)?, "test-only changes in volatile access family");
    let identity = family.identity();
    controls.insert(provider.to_owned(), control(&r, p, &unit)?);
    let mut callers = BTreeMap::new();
    for name in &selected {
        let p = &work[*name];
        let id = ident(name);
        let [rows, test] = observations(&r, p, &id, &unit)?;
        let caller = Caller::inspect(&p.src, &rows, &identity.methods)?;
        ensure!(
            caller == Caller::inspect(&p.src, &test, &identity.methods)?,
            "test-only volatile payload or calls in {name}"
        );
        callers.insert((*name).clone(), caller);
        controls.insert((*name).clone(), control(&r, p, &id)?);
    }
    drop(r);
    let mut changes = BTreeMap::new();
    changes.insert(provider.to_owned(), bounds(&work[provider], &family)?);
    work.get_mut(provider).unwrap().volatile = Some(Projection::Provider(identity.clone()));
    for (name, caller) in &callers {
        changes.insert(name.clone(), implementation(&work[name], &unit, caller)?);
        work.get_mut(name).unwrap().volatile = Some(Projection::Consumer {
            provider: unit.clone(),
            methods: identity.methods.clone(),
            payload: caller.payload.name.clone(),
            fields: caller.payload.fields.clone(),
            calls: caller.calls.clone(),
        });
    }
    let r = Resolver::new(&work)?;
    for name in &members {
        let p = &work[name];
        let id = ident(name);
        for rows in observations(&r, p, &id, &unit)? {
            if name == provider {
                ensure!(Family::inspect(&p.src, &rows)?.identity() == identity, "changed volatile family");
            } else {
                ensure!(
                    Caller::inspect(&p.src, &rows, &identity.methods)? == callers[name],
                    "changed volatile payload"
                );
            }
        }
        let mut labels = vec![];
        for (test, (before, after)) in controls[name].iter().zip(control(&r, p, &id)?).enumerate() {
            let count = crate::mir_labels::compare(before, &after).with_context(|| {
                let mismatch = before.lines().zip(after.lines()).find(|(a, b)| a != b);
                let (a, b) = mismatch.unwrap_or(("eof", "eof"));
                format!("qualified Rust MIR changed in {name}, test={test}, first difference {:.180} vs {:.180}", a, b)
            })?;
            labels.push(count);
        }
        crate::resources::verify(p)?;
        let report = &mut changes.get_mut(name).unwrap().report;
        report["qualified_mir"] = json!(["library", "test"]);
        report["renumbered_allocations"] = json!(labels);
    }
    drop(r);
    Ok(changes
        .into_iter()
        .map(|(name, edit)| {
            let copy = work.remove(&name).unwrap();
            (name, (copy, edit))
        })
        .collect())
}

pub(super) fn prepare(
    graph: &mut Graph,
    order: &[String],
    data: &BTreeMap<String, Evidence>,
    copies: &Path,
    report: &mut Value,
) -> Result<BTreeMap<String, Change>> {
    let mut changes = BTreeMap::new();
    for name in order {
        let id = ident(name);
        let Some(ev) = data.get(&id) else { continue };
        if !candidate(ev) {
            continue;
        }
        match propose(graph, order, name, ev, &copies.join(format!("volatile-{id}"))) {
            Ok(group) => {
                for (n, (p, c)) in group {
                    ensure!(changes.insert(n.clone(), c).is_none(), "overlapping volatile edits for {n}");
                    graph.insert(n, p);
                }
            }
            Err(e) => {
                report["libraries"][name]["volatile_refusal"] =
                    json!(format!("{e:#}").chars().take(1800).collect::<String>())
            }
        }
    }
    Ok(changes)
}
