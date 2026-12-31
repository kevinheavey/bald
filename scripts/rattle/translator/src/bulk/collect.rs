//! Borrowed OS strings collected by FromIterator. The helper has the
//! same generic convention as FromIterator and the same loop as std.
use crate::{
    graph::Package,
    projection::Executable,
    reports::digest_bytes,
    resolve::{BodyRule, Resolver},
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

const CODE: &str = include_str!("os_collect.rs.in");
const IMPORT: &str = "\nuse crate::__rt_os_collect::FromPieces as _;\n";
const METHOD: &str = "__rt_join";

#[derive(Debug, PartialEq, Eq, Ord, PartialOrd)]
struct Site {
    call: usize,
    method: usize,
    input: String,
    implementation: String,
}
type Plan = BTreeMap<PathBuf, BTreeSet<Site>>;

fn inspect(src: &Path, rows: &str, translated: bool) -> Result<(Plan, Option<String>)> {
    let mut plan = Plan::new();
    let mut fingerprint = None;
    for row in rows.lines().filter_map(|s| s.strip_prefix("os_collect\t")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let [stage, start, name, kind, imp, original, helper] = fields.as_slice() else {
            bail!("invalid OS collection evidence")
        };
        if translated {
            ensure!(
                *stage == "translated" && *helper == *original && helper.parse::<u128>().is_ok(),
                "OS collection helper differs from std"
            );
            ensure!(
                fingerprint.get_or_insert_with(|| helper.to_string()) == helper,
                "inconsistent OS string operations"
            );
        } else {
            ensure!(
                *stage == "standard" && original.is_empty() && helper.is_empty(),
                "unexpected existing OS string helper"
            );
        }
        let (file, call) = at(src, start)?;
        let (other, method) = at(src, name)?;
        ensure!(
            file == other && call < method && matches!(*kind, "array" | "vector") && !imp.is_empty(),
            "invalid OS collection site"
        );
        let site = Site { call, method, input: kind.to_string(), implementation: imp.to_string() };
        ensure!(plan.entry(file).or_default().insert(site), "duplicate OS collection site");
    }
    Ok((plan, fingerprint))
}

fn redirect(src: &Path, plan: &Plan) -> Result<Vec<Value>> {
    // Keep all subsequent byte positions, including tracked call sites.
    ensure!(METHOD.len() == "from_iter".len(), "unexpected OS helper name length");
    let mut files = vec![];
    crate::specialize::files(src, &mut files)?;
    for file in files {
        let text = fs::read_to_string(&file)?;
        ensure!(!text.contains("__rt_os_collect") && !text.contains(METHOD), "reserved OS collection name in {file:?}");
    }
    let root = src.join("lib.rs");
    let mut sites = vec![];
    for (file, calls) in plan {
        let mut text = fs::read_to_string(file)?;
        for c in calls {
            let span = c.method..c.method + METHOD.len();
            ensure!(text.get(span.clone()) == Some("from_iter"), "changed OS collection call");
            text.replace_range(span, METHOD);
            sites.push(
                json!({"file":file.strip_prefix(src)?,"byte":c.call,"input":c.input,"implementation":c.implementation}),
            );
        }
        text.push_str(IMPORT);
        syn::parse_file(&text)?;
        fs::write(file, text)?;
    }
    let main = fs::read_to_string(&root)?;
    fs::write(root, format!("{main}\nmod __rt_os_collect {{\n{CODE}}}\n"))?;
    Ok(sites)
}

// Match every optimized function-operand substitution to the original
// call site. The helper itself is compared to std on both configurations.
fn caller(src: &Path, rows: &str, plan: &Plan, translated: bool) -> Result<String> {
    let mut routes = BTreeSet::new();
    if translated {
        for (file, calls) in plan {
            for c in calls {
                ensure!(
                    routes.insert((file.clone(), c.call, c.input.as_str(), c.implementation.as_str())),
                    "repeated OS collection call"
                );
            }
        }
    }
    let mut body = String::new();
    let mut helpers = 0;
    for line in rows.split_inclusive('\n') {
        if line.starts_with("os_helper\t") {
            helpers += 1;
        } else if let Some(row) = line.strip_prefix("os_route\t") {
            let fields = row.trim_end_matches('\n').split('\t').collect::<Vec<_>>();
            let [start, input, id] = fields.as_slice() else { bail!("invalid OS collection route") };
            let (file, byte) = at(src, start)?;
            ensure!(routes.remove(&(file, byte, *input, *id)), "unexpected OS collection route");
        } else {
            body.push_str(line);
        }
    }
    ensure!(helpers == usize::from(translated) && routes.is_empty(), "missing OS collection body or call");
    Ok(body)
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<Value> {
    let (plan, _) = inspect(src, rows, false)?;
    ensure!(
        !plan.is_empty() && plan == inspect(src, &r.discover_mode(id, p, src, !p.test)?, false)?.0,
        "OS collections differ under cfg(test)"
    );
    let collect = |translated| {
        Executable::collect(|test, remap| {
            let raw = r.executable_fingerprints(id, p, src, test, remap, BodyRule::OsCalls)?;
            caller(src, &raw, &plan, translated)
        })
    };
    let before = collect(false)?;
    let sites = redirect(src, &plan)?;
    let mut bodies = vec![];
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
        let post = r.optimized_collection(id, p, src, test)?;
        let (after, body) = inspect(src, &post, true)?;
        ensure!(after == plan, "OS collection dispatch changed");
        bodies.push(body.context("missing OS collection implementation")?);
    }
    before.verify(&collect(true)?,src,p,"OS string collection",json!({
        "rule":"collect borrowed OS strings","classification":"experimental","sites":sites,"helper_sha256":digest_bytes(CODE.as_bytes()),
        "operation_fingerprints":bodies,
        "verification":"Resolved the standard impl and matched the helper's optimized Rust MIR operations, local types and control flow. Matched all caller bodies after restoring the standard trait method operand.",
        "limit":"Direct FromIterator calls on arrays and default-allocator vectors of shared OsStr references. Check runtime behavior separately."
    }))
}
