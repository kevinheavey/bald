//! Translate a closed private DST with shared, exclusive and owning access.
//! Keep a different nominal type for each. Only a direct, checked handoff of
//! the original Global allocation eliminates a pair of raw Box operations.
use crate::{graph::Package, reports::digest_bytes, resolve::Resolver, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

pub(crate) mod exported;
mod syntax;
#[cfg(test)]
mod tests;

type Location = (PathBuf, usize);

#[derive(Debug, Eq, PartialEq)]
struct Sites {
    decl: Location,
    implementation: Location,
    methods: BTreeMap<String, (String, Location)>,
    layouts: BTreeMap<String, (usize, usize)>,
}
struct Evidence {
    sites: Sites,
    identity: String,
    uses: Vec<String>,
    calls: Vec<String>,
}

fn read(src: &Path, rows: &str, after: bool) -> Result<Evidence> {
    let (mut decl, mut implementation, mut identity) = (None, None, None);
    let mut methods = BTreeMap::new();
    let mut layouts = BTreeMap::new();
    let mut conversions = Vec::new();
    let mut calls = Vec::new();
    let mut uses = Vec::new();
    let mut complete = false;
    for row in rows.lines() {
        ensure!(!complete, "ambiguous slice owner");
        let fields = row.split('\t').collect::<Vec<_>>();
        match fields.as_slice() {
            ["type", phase, loc, hash] => {
                ensure!(decl.is_none() && phase.parse::<bool>()? == after, "bad slice owner phase");
                decl = Some(at(src, loc)?);
                identity = Some(hash.to_string());
            }
            ["impl", site] => {
                ensure!(implementation.replace(at(src, site)?).is_none(), "additional slice owner implementation");
            }
            ["method", role, name, loc] => {
                ensure!(
                    methods.insert(role.to_string(), (name.to_string(), at(src, loc)?)).is_none(),
                    "ambiguous slice owner method {role}"
                );
            }
            ["layout", mode, size, align] => {
                ensure!(
                    layouts.insert(mode.to_string(), (size.parse()?, align.parse()?)).is_none(),
                    "duplicate carrier"
                );
            }
            ["inside", _, _, _] => conversions.push(row.to_owned()),
            ["use", _, _, _] => uses.push(row.to_owned()),
            ["call", _, _] => calls.push(row.to_owned()),
            ["unsupported", reason, loc] => bail!("unsupported slice owner at {loc}: {reason}"),
            ["foreign" | "unknown_abi", item] => bail!("slice owner in foreign interface {item}"),
            ["complete"] => complete = true,
            _ => bail!("invalid slice owner record"),
        }
    }
    ensure!(complete, "unsupported slice owner layout, method or allocation");
    for role in ["shared", "unique", "own", "release", "access"] {
        ensure!(methods.contains_key(role), "missing slice owner {role} method");
    }
    let layout = |name: &str| layouts.get(name) == Some(&(16, 8));
    ensure!(
        layouts.len() == 3 && layout("Shared") && layout("Unique") && layout("Owned"),
        "unexpected x86-64 slice owner layout"
    );
    // A matching signature and spelling don't establish the resolution
    // of an associated function. Check both ends and the order of calls
    // within each method, including the original Global box conversions.
    let mut expected = Vec::new();
    for (role, inner, op) in [("borrow", "shared", "as_ref"), ("borrow_mut", "unique", "as_mut")] {
        if methods.contains_key(role) {
            expected.push(format!("inside\t{role}\t{inner}\t{}", methods[inner].0));
            expected.push(format!("inside\t{role}\t{op}\t{op}"));
        }
    }
    if !after {
        for role in ["own", "release"] {
            for op in ["from_raw", "into_raw"] {
                expected.push(format!("inside\t{role}\tbox\t{op}"));
            }
        }
    }
    // Methods may appear in either order in the module. Source validation
    // checks the precise nesting, separately from this resolution check.
    conversions.sort();
    expected.sort();
    ensure!(conversions == expected, "changed slice owner conversions");
    let sites = Sites {
        decl: decl.context("missing slice owner declaration")?,
        implementation: implementation.context("missing owner impl")?,
        methods,
        layouts,
    };
    Ok(Evidence { sites, identity: identity.context("missing owner identity")?, uses, calls })
}

impl Evidence {
    fn verify(&self, other: Self) -> Result<Value> {
        let names = |s: &Sites| s.methods.iter().map(|(k, (n, _))| (k.clone(), n.clone())).collect::<BTreeMap<_, _>>();
        ensure!(
            self.identity == other.identity
                && self.sites.decl.0 == other.sites.decl.0
                && self.sites.layouts == other.sites.layouts
                && names(&self.sites) == names(&other.sites),
            "changed slice owner identity, layout or method set"
        );
        ensure!(
            self.uses == other.uses && self.calls == other.calls,
            "changed slice owner observations or selected calls"
        );
        Ok(json!({"uses":self.uses.len(),"calls":self.calls.len(),"identity":self.identity,
            "uses_sha256":digest_bytes(self.uses.join("\n").as_bytes()),
            "calls_sha256":digest_bytes(self.calls.join("\n").as_bytes())}))
    }
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<Option<Value>> {
    if !rows.lines().any(|row| row.starts_with("boxed_source\t")) {
        return Ok(None);
    }
    let mut candidates = rows.lines().filter_map(|s| s.strip_prefix("owner_candidate\t"));
    let Some(name) = candidates.next() else { return Ok(None) };
    ensure!(candidates.next().is_none(), "multiple slice owners require a joint translation");
    if rows.lines().any(|row| row.strip_prefix("public_owner\t") == Some(name)) {
        return exported::apply(src, id, p, r, name).map(Some);
    }
    let check = |test, after| read(src, &r.slice_owner(id, p, src, test, name)?, after);
    let before = [check(false, false)?, check(true, false)?];
    let sites = &before[0].sites;
    ensure!(sites == &before[1].sites, "slice owner API differs under cfg(test)");
    let path = &sites.decl.0;
    let text = fs::read_to_string(path)?;
    let rewritten = syntax::translate(&text, sites)?;
    let original = [r.forward(id, p, src, false)?, r.forward(id, p, src, true)?];
    fs::write(path, &rewritten)?;
    let mut checked = vec![];
    let mut after = vec![];
    for (test, evidence) in [false, true].into_iter().zip(&before) {
        r.check_lints(id, p, src, test)?;
        checked.push(evidence.verify(check(test, true)?)?);
        after.push(r.forward(id, p, src, test)?);
    }
    let tracked = crate::script::check_forward_locations(&p.src, src, &original[0], Some(&original[1]), &after)?;
    let methods = sites
        .methods
        .iter()
        .map(|(role, (name, (_, offset)))| (role, json!({"name":name,"byte":offset})))
        .collect::<BTreeMap<_, _>>();
    Ok(Some(json!({"rule":"private slice ownership","classification":"experimental","type":name,
        "source":path.strip_prefix(src)?,"layouts":sites.layouts,"methods":methods,
        "input_sha256":digest_bytes(text.as_bytes()),"output_sha256":digest_bytes(rewritten.as_bytes()),
        "library":checked[0],"test":checked[1],"tracked_references":tracked,
        "verification":"Rust checked the three carrier layouts, direct reference and Global box conversions, local uses and method selection in both builds.",
        "limit":"One private transparent byte slice. Other trait implementations, exported types, explicit type uses and escaping carriers require separate translation."})))
}
