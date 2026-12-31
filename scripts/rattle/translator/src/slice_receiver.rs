//! A blanket method with unsized Self is unavailable in the dialect,
//! even when it only forwards a mutable borrow. Retain the sized target,
//! calling convention, input place, reborrow and order of evaluation.
use crate::{graph::Package, resolve::Resolver, storage::at, test_scope::TestScope};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

#[cfg(test)]
mod tests;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Span {
    file: PathBuf,
    start: usize,
    end: usize,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Binding {
    owner: String,
    slice: String,
    method: String,
    implementation: String,
}
#[derive(Debug, PartialEq, Eq)]
struct Call {
    source: String,
    implementation: String,
    method: String,
    target: String,
    instances: BTreeMap<Binding, usize>,
}
type Plan = BTreeMap<Span, Call>;
type Calls = BTreeMap<(String, String), usize>;
type Checks = BTreeMap<Span, BTreeMap<Binding, usize>>;
type FileEdits = (String, Vec<(usize, usize, String)>);

fn site(src: &Path, a: &str, b: &str) -> Result<Span> {
    let (file, start) = at(src, a)?;
    let (other, end) = at(src, b)?;
    ensure!(file == other && start < end, "unsupported slice receiver location");
    Ok(Span { file, start, end })
}

fn binding(owner: &str, slice: &str, method: &str, implementation: &str) -> Binding {
    Binding { owner: owner.into(), slice: slice.into(), method: method.into(), implementation: implementation.into() }
}

fn plan(src: &Path, records: &str) -> Result<Plan> {
    let mut calls = Plan::new();
    let mut expanded = BTreeMap::<Span, usize>::new();
    for line in records.lines().filter(|l| l.starts_with("slice_reborrow\t") || l.starts_with("expanded_receiver\t")) {
        let parts = line.split('\t').collect::<Vec<_>>();
        if let ["expanded_receiver", a, b] = parts.as_slice() {
            if let Ok(span) = site(src, a, b) {
                *expanded.entry(span).or_default() += 1;
            }
            continue;
        }
        let [_, a, b, owner, slice, source, implementation, target, selected, method] = parts.as_slice() else {
            bail!("invalid slice forwarding evidence")
        };
        let span = site(src, a, b)?;
        let entry = calls.entry(span).or_insert_with(|| Call {
            source: source.to_string(),
            implementation: implementation.to_string(),
            method: method.to_string(),
            target: target.to_string(),
            instances: BTreeMap::new(),
        });
        ensure!(
            entry.source == *source
                && entry.implementation == *implementation
                && entry.target == *target
                && entry.method == *method,
            "different blanket methods in one macro"
        );
        *entry.instances.entry(binding(owner, slice, target, selected)).or_default() += 1;
    }
    for (at, call) in &calls {
        if let Some(&n) = expanded.get(at) {
            ensure!(n == call.instances.values().sum::<usize>(), "a macro expansion uses another receiver");
        }
    }
    Ok(calls)
}

fn replacement(text: &str, call: &Call) -> Result<String> {
    let syn::Expr::MethodCall(expr) = syn::parse_str(text)? else { bail!("expected a direct slice method") };
    let syn::Expr::Path(place) = *expr.receiver else { bail!("expected a simple slice binding") };
    let local = place.path.get_ident().context("expected a slice local")?;
    ensure!(
        expr.attrs.is_empty()
            && place.attrs.is_empty()
            && place.qself.is_none()
            && expr.method == call.method
            && expr.turbofish.is_none()
            && expr.args.is_empty()
            && !text.contains('/'),
        "unsupported slice method syntax"
    );
    let function = format!("crate{}", call.target);
    syn::parse_str::<syn::Path>(&function)?;
    Ok(format!("{function}(&mut *{local})"))
}

fn stage(src: &Path, calls: Plan) -> Result<(Vec<Value>, Checks, Calls)> {
    let mut edits = vec![];
    let mut checks = Checks::new();
    let mut expected = Calls::new();
    let mut files = BTreeMap::<PathBuf, FileEdits>::new();
    for (site, call) in calls {
        let file = &site.file;
        if !files.contains_key(file) {
            files.insert(file.clone(), (fs::read_to_string(src.join(file))?, vec![]));
        }
        let (text, changes) = files.get_mut(file).unwrap();
        let original = text.get(site.start..site.end).context("missing slice method")?;
        let insert = replacement(original, &call)?;
        let from = call.source.strip_prefix("::").context("missing local method")?;
        let (via, method) = from.rsplit_once("::").context("missing original trait")?;
        let to = call.target.strip_prefix("::").context("missing local target")?;
        let (trait_name, target) = to.rsplit_once("::").context("missing target trait")?;
        let mut instances = vec![];
        for (instance, n) in &call.instances {
            let ty = &instance.slice;
            let before = format!("<{ty} as {via}<'_>>::{method}");
            let after = format!("<&mut {ty} as {trait_name}>::{target}");
            *expected.entry((before, after)).or_default() += n;
            instances.push(json!({"owner":instance.owner,"slice":ty,"target_impl":instance.implementation,"count":n}));
        }
        let mut start = site.start;
        for (a, b, s) in changes.iter() {
            ensure!(*b <= site.start, "overlapping slice reborrows");
            start = start - (b - a) + s.len();
        }
        ensure!(
            checks.insert(Span { file: file.clone(), start, end: start + insert.len() }, call.instances).is_none(),
            "overlapping slice receiver sites"
        );
        edits.push(json!({"file":file.strip_prefix(src)?,"byte":site.start,"original":original,"replacement":insert,
            "source_method":call.source,"source_impl":call.implementation,"target_method":call.target,
            "instances":instances}));
        changes.push((site.start, site.end, insert));
    }
    for (file, (mut text, changes)) in files {
        for (a, b, s) in changes.into_iter().rev() {
            text.replace_range(a..b, &s);
        }
        syn::parse_file(&text)?;
        fs::write(src.join(file), text)?;
    }
    Ok((edits, checks, expected))
}

fn recheck(src: &Path, records: &str, checks: &Checks) -> Result<()> {
    ensure!(plan(src, records)?.is_empty(), "unprocessed blanket slice method");
    let mut observed = Checks::new();
    for line in records.lines().filter(|l| l.starts_with("explicit_reborrow\t")) {
        let fields = line.split('\t').collect::<Vec<_>>();
        let [_, a, b, owner, slice, target, selected] = fields.as_slice() else { bail!("invalid target reborrow") };
        let at = site(src, a, b)?;
        if checks.contains_key(&at) {
            *observed.entry(at).or_default().entry(binding(owner, slice, target, selected)).or_default() += 1;
        }
    }
    ensure!(observed == *checks, "changed slice borrow, method, selected implementation or expansion count");
    Ok(())
}

fn compare(old: &str, new: &str, mut calls: Calls) -> Result<usize> {
    // For a direct call replace only the qualified method. Every argument,
    // local, destination, cleanup and successor must still agree.
    let mut rewritten = String::with_capacity(old.len());
    let mut lines = new.split_inclusive('\n');
    for line in old.split_inclusive('\n') {
        let post = lines.next().context("lost MIR after slice forwarding")?;
        let mut matched = false;
        if line != post
            && let Some((dest, rhs)) = line.split_once(" = ")
            && crate::mir_labels::local(dest.trim())
            && let Some((f, tail)) = rhs.split_once("(move ")
            && tail.contains(") -> [return: ")
        {
            for ((source, target), count) in &mut calls {
                if f == source && post == format!("{dest} = {target}(move {tail}") {
                    ensure!(*count > 0, "unexpected slice call");
                    *count -= 1;
                    rewritten.push_str(post);
                    matched = true;
                    break;
                }
            }
        }
        if !matched {
            rewritten.push_str(line);
        }
    }
    ensure!(calls.values().all(|n| *n == 0), "missing slice call replacement in qualified MIR");
    crate::mir_labels::compare(&rewritten, new)
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, records: &str) -> Result<Value> {
    let first = plan(src, records)?;
    let (other, _) = TestScope::inspect(id, p, r, || r.discover_mode(id, p, src, !p.test))?;
    let second = plan(src, &other.context("slice forwarding requires both configurations")?)?;
    ensure!(!first.is_empty() && first == second, "slice forwarding changes under cfg(test)");
    let library = r.forward(id, p, src, false)?;
    let tests = r.forward(id, p, src, true)?;
    let before = [r.qualified_mir(id, p, src, false)?, r.qualified_mir(id, p, src, true)?];
    let (edits, checks, expected) = stage(src, first)?;
    let mut after = vec![];
    let mut hashes = vec![];
    let mut renumbered = vec![];
    for (test, old) in [false, true].into_iter().zip(before) {
        r.check_lints(id, p, src, test)?;
        recheck(src, &r.discover_mode(id, p, src, test)?, &checks)?;
        let now = r.qualified_mir(id, p, src, test)?;
        renumbered.push(compare(&old, &now, expected.clone())?);
        hashes.push(r.mir_digest(id, p, src, test, &now)?);
        after.push(r.forward(id, p, src, test)?);
    }
    let tracked = crate::script::check_forward_locations(&p.src, src, &library, Some(&tests), &after)?;
    Ok(json!({"rule":"mutable slice forwarding","classification":"compatibility","sites":edits,
        "tracked_references":tracked,"rust_mir_sha256":hashes,"renumbered_allocations":renumbered,
        "verification":"Single forwarding body. Same resolved inner method, reborrow, operands and control flow in library and test MIR."}))
}
