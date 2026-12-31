//! Passing &str to a generic method can instantiate an unsized type
//! parameter. An extra borrow is sound only for an opaque argument
//! ultimately consumed by a checked reference delegate. Inspect the
//! selected methods and compare the caller with that exact change.
use crate::{
    graph::{self, Package},
    resolve::Resolver,
    storage::at,
};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

#[cfg(test)]
mod tests;

type Providers = BTreeMap<String, BTreeSet<String>>;

// Only the direct dependency that actually emitted the delegate can
// supply it. Mere availability of a Rust blanket is insufficient.
fn providers(root: &Path, p: &Package, labels: &BTreeMap<String, String>, r: &Resolver<'_>) -> Result<Providers> {
    let mut all = Providers::new();
    for dep in &p.deps {
        let Some(label) = labels.get(dep) else { continue };
        let Some(relative) = label.strip_prefix("//bald_translated/") else { continue };
        let manifest = crate::ref_delegates::MANIFEST;
        if !root.join("bald_translated").join(relative).join(manifest).try_exists()? {
            continue;
        }
        let id = graph::ident(dep);
        let folder = crate::support::checked_package(root, label, &id)?;
        let provider = r.identity_provider(dep)?;
        let data: Value = serde_json::from_slice(&fs::read(folder.join(manifest))?)?;
        ensure!(
            data["unit"] == id
                && data["package_id"] == provider.package_id
                && data["features"] == json!(provider.features),
            "mismatched reference delegate provider"
        );
        let mut supported = BTreeSet::new();
        for entry in data["delegates"].as_array().context("missing reference delegates")? {
            if entry["pointee"] != "str" {
                continue;
            }
            let path = entry["trait"].as_str().context("missing reference trait")?;
            for method in entry["methods"].as_array().context("missing reference methods")? {
                let name = method.as_str().context("invalid reference method")?;
                ensure!(
                    path.starts_with("::") && !name.is_empty() && supported.insert(format!("{id}{path}::{name}")),
                    "invalid or repeated reference method"
                );
            }
        }
        if !supported.is_empty() {
            ensure!(all.insert(id, supported).is_none(), "duplicate reference provider");
        }
    }
    Ok(all)
}

#[derive(Clone, PartialEq, Eq, Debug)]
struct Call {
    borrowed: bool,
    owner: String,
    hash: String,
    entry: String,
    method: String,
    arity: usize,
    position: usize,
    chain: Vec<String>,
}
type Sites = BTreeMap<(PathBuf, usize), Call>;

fn inventory(src: &Path, providers: &Providers, rows: &str) -> Result<Sites> {
    let mut out = Sites::new();
    for row in rows.lines() {
        let fields = row.split('\t').collect::<Vec<_>>();
        if let ["ref_flow_unknown", mode, _, provider, target] = fields.as_slice() {
            ensure!(
                !providers.contains_key(*provider) || *mode == "borrowed",
                "unverified use of an unsized argument in {target}"
            );
            continue;
        }
        let ["ref_flow", mode, site, owner, hash, entry, method, count, index, provider, tr, leaf, chain] =
            fields.as_slice()
        else {
            bail!("invalid borrowed argument record")
        };
        let Some(supported) = providers.get(*provider) else { continue };
        let terminal = format!("{provider}{tr}::{leaf}");
        let chain = chain.split('|').map(str::to_owned).collect::<Vec<_>>();
        ensure!(
            supported.contains(&terminal) && chain.last() == Some(&terminal) && chain.len() >= 2,
            "no matching reference delegate for {terminal}"
        );
        let call = Call {
            borrowed: match *mode {
                "direct" => false,
                "borrowed" => true,
                _ => bail!("unknown borrowing mode"),
            },
            owner: (*owner).into(),
            hash: (*hash).into(),
            entry: (*entry).into(),
            method: (*method).into(),
            arity: count.parse()?,
            position: index.parse()?,
            chain,
        };
        ensure!(
            call.position > 0
                && call.position < call.arity
                && call.arity < 1024
                && !call.method.is_empty()
                && hash.starts_with("DefPathHash(")
                && owner.contains("::{impl#")
                && out.insert(at(src, site)?, call).is_none(),
            "ambiguous borrowed argument"
        );
    }
    Ok(out)
}

fn same_modes(a: &Sites, b: &Sites) -> Result<()> {
    ensure!(a.len() == b.len(), "different unsized calls under cfg(test)");
    for (site, call) in a {
        let mut other = b.get(site).context("different unsized argument site in tests")?.clone();
        // The test harness gives this crate a different stable crate ID.
        other.hash.clone_from(&call.hash);
        ensure!(call == &other, "different unsized argument dispatch under cfg(test)");
    }
    Ok(())
}

fn edit(src: &Path, before: &Sites) -> Result<(Sites, Vec<Value>)> {
    let mut after = Sites::new();
    let mut changes = vec![];
    let mut files = BTreeMap::new();
    for ((file, at), call) in before {
        let (text, delta) = match files.entry(file) {
            std::collections::btree_map::Entry::Vacant(e) => e.insert((fs::read_to_string(file)?, 0usize)),
            std::collections::btree_map::Entry::Occupied(e) => e.into_mut(),
        };
        let mut pos = at + *delta;
        let mut new = call.clone();
        if !call.borrowed {
            ensure!(
                text.get(pos..).is_some_and(|s| s.starts_with(|c: char| c.is_alphabetic() || c == '_')),
                "expected an identifier for the unsized argument"
            );
            // Prefer the space following a comma to keep positions stable.
            if pos > 1 && text.get(pos - 2..pos) == Some(", ") {
                pos -= 1;
                text.replace_range(pos..pos + 1, "&");
            } else {
                text.insert(pos, '&');
                *delta += 1;
            }
            new.borrowed = true;
            changes.push(json!({"file":file.strip_prefix(src)?,"at":at,"caller":call.owner,
                "argument":call.position,"dispatch":call.chain}));
        }
        ensure!(after.insert((file.clone(), pos), new).is_none(), "overlapping argument edits");
    }
    for (path, (text, _)) in files {
        fs::write(path, text)?;
    }
    Ok((after, changes))
}

// At level one rustc folds administrative reborrows. The argument must
// gain exactly one shared reference to the original parameter, and the
// same trait method must receive the same remaining generic arguments.
fn expected(mir: &mut String, c: &Call) -> Result<()> {
    let (_, name) = c.owner.rsplit_once("::").context("missing caller method")?;
    let key = format!(" {}>::{name}(", c.hash);
    let mut starts = mir.match_indices("fn ").filter(|(i, _)| {
        (*i == 0 || mir.as_bytes()[i - 1] == b'\n') && mir[*i..].lines().next().is_some_and(|l| l.contains(&key))
    });
    let (lo, _) = starts.next().context("missing caller MIR")?;
    ensure!(starts.next().is_none(), "ambiguous caller MIR");
    let end = lo + mir[lo..].find("\n}\n").context("unclosed caller")? + 3;
    let body = &mir[lo..end];
    let (decl, block) = body.split_once("\n    bb0: {\n").context("missing entry block")?;
    let (line, rest) = block.split_once('\n').context("missing dispatch instruction")?;
    let temp = c.arity + 1;
    let arg = c.position + 1;
    let operands = |lifted: bool| {
        (1..=c.arity)
            .map(|i| format!("copy _{}", if lifted && i == arg { temp } else { i }))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let target = format!(" as {}>::{}::<", c.entry, c.method);
    let (left, types) = line.split_once(&target).context("unexpected method target")?;
    let args = types.strip_prefix("str").context("expected an unsized first parameter")?;
    let call = format!(">({}) -> [return: ", operands(false));
    ensure!(
        left.starts_with("        _0 = <")
            && args.starts_with([',', '>'])
            && args.matches(&call).count() == 1
            && !decl.contains(&format!(" _{temp}:")),
        "expected a direct forwarding call"
    );
    let args = args.replacen(&call, &format!(">({}) -> [return: ", operands(true)), 1);
    let new = format!(
        "{decl}    let _{temp}: &&str;\n\n    bb0: {{\n        _{temp} = &_{arg};\n{left}{target}&str{args}\n{rest}"
    );
    mir.replace_range(lo..end, &new);
    Ok(())
}

pub fn apply(
    root: &Path,
    src: &Path,
    id: &str,
    p: &Package,
    labels: &BTreeMap<String, String>,
    r: &Resolver<'_>,
) -> Result<Option<Value>> {
    let providers = providers(root, p, labels, r)?;
    if providers.is_empty() {
        return Ok(None);
    }
    let inspect = |test| inventory(src, &providers, &r.ref_flow(id, p, src, test)?);
    let before = [inspect(false)?, inspect(true)?];
    same_modes(&before[0], &before[1])?;
    if before[0].values().all(|c| c.borrowed) {
        return Ok(None);
    }
    let mut wanted = vec![];
    let mut tracked = vec![];
    for (test, sites) in [false, true].into_iter().zip(&before) {
        let mut mir = r.folded_mir(id, p, src, test)?;
        for call in sites.values().filter(|c| !c.borrowed) {
            expected(&mut mir, call).with_context(|| format!("checking unsized argument in {}", call.owner))?;
        }
        wanted.push(mir);
        tracked.push(r.forward(id, p, src, test)?);
    }
    let (after, edits) = edit(src, &before[0])?;
    let mut labels = vec![];
    let mut locations = vec![];
    for (test, mir) in [false, true].into_iter().zip(wanted) {
        r.check_lints(id, p, src, test)?;
        let now = inspect(test)?;
        if test {
            same_modes(&after, &now)?;
        } else {
            ensure!(now == after, "borrow changed the selected methods");
        }
        labels.push(
            crate::mir_labels::compare(&mir, &r.folded_mir(id, p, src, test)?)
                .context("unexpected caller change when borrowing str")?,
        );
        locations.push(r.forward(id, p, src, test)?);
    }
    let observed = crate::script::check_forward_locations(&p.src, src, &tracked[0], Some(&tracked[1]), &locations)?;
    Ok(Some(
        json!({"classification":"experimental","rule":"borrow through a trait delegate","sites":edits,"tracked_references":observed,
        "renumbered_allocations":labels,"verification":"Checked the instantiated call chain, all uses of the type parameter, a concrete provider delegate and the complete caller MIR in the Rust library and tests.",
        "limit":"Requires an external provider with a checked shared str implementation. The call has a different monomorphization and one additional shared borrow."}),
    ))
}
