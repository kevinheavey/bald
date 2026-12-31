//! Close the C argument list over actual ABI types. A local wrapper
//! cannot appear in the provider's source. Recheck each typed operation
//! at its exact position, including in the two build configurations.
use super::{CallCheck, variants::Snapshot};
use crate::{graph::ident, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

mod record;

#[derive(Clone, Debug, Eq, PartialEq)]
struct Conversion {
    op: String,
    origin: String,
    target: String,
    record: Option<record::Record>,
}

fn parse(line: &str) -> Result<(&str, &str, Conversion)> {
    let fields = line.split('\t').collect::<Vec<_>>();
    let [tag, lo, hi, op, origin, target] = fields.as_slice() else { bail!("invalid ABI argument evidence") };
    ensure!(matches!(*tag, "expose" | "exposed") && !origin.is_empty(), "invalid ABI conversion");
    let mut record = None;
    match *op {
        "record address" => record = Some(record::Record::parse(origin, target)?),
        "get" | "bits" => {
            ensure!(matches!(*target, "usize" | "isize" | "u64" | "i64" | "i32" | "u32"), "invalid ABI word")
        }
        "pointer" => {
            let name = target
                .strip_prefix("*mut crate::")
                .or_else(|| target.strip_prefix("*const crate::"))
                .context("expected a pointer to a binding record")?;
            syn::parse_str::<syn::Ident>(name)?;
        }
        _ => bail!("unknown ABI operation"),
    }
    Ok((lo, hi, Conversion { op: op.to_string(), origin: origin.to_string(), target: target.to_string(), record }))
}

impl Conversion {
    fn key(&self) -> String {
        format!("{}\t{}\t{}", self.op, self.origin, self.target)
    }
    fn wrap(&self, provider: &str, arg: &str) -> String {
        let t = &self.target;
        if let Some(layout) = &self.record {
            return format!("{{{} ({arg}) as {} as {t}}}", layout.checks(), layout.pointer());
        }
        match self.op.as_str() {
            "get" => format!("::core::num::NonZero::<{t}>::get({arg})"),
            // Every field is initialized and the destination integer
            // accepts every bit pattern. rustc checked every layer.
            "bits" => format!("::core::mem::transmute::<_, {t}>({arg})"),
            "pointer" => format!("({arg}) as {}", t.replacen("crate::", &format!("::{provider}::"), 1)),
            _ => unreachable!(),
        }
    }
}

// A request belongs to the caller. Keep it out of the shared
// declaration catalogue. Different callers can lower to the same ABI.
pub(crate) fn call_arguments(text: &str) -> Result<(String, Vec<String>)> {
    let mut ordinary = String::new();
    let mut conversions = Vec::new();
    for row in text.split_inclusive('\n') {
        if row.starts_with("expose\t") {
            conversions.push(parse(row.trim_end_matches('\n'))?.2.key());
        } else {
            ordinary.push_str(row);
        }
    }
    conversions.sort();
    Ok((ordinary, conversions))
}

#[derive(Debug, Clone, Ord, PartialOrd, Eq, PartialEq)]
struct Position {
    path: PathBuf,
    start: usize,
    end: usize,
}
type Plan = BTreeMap<Position, Conversion>;
fn positions(source: &Path, rows: &[String]) -> Result<Plan> {
    let mut map = Plan::new();
    for row in rows {
        let (lo, hi, op) = parse(row)?;
        let (file, start) = at(source, lo)?;
        let (other, end) = at(source, hi)?;
        ensure!(file == other && start < end, "invalid ABI argument span");
        let path = file.strip_prefix(source)?.to_owned();
        ensure!(map.insert(Position { path, start, end }, op).is_none(), "repeated ABI conversion");
    }
    Ok(map)
}

impl Position {
    fn range(&self) -> (PathBuf, usize, usize) {
        (self.path.clone(), self.start, self.end)
    }
}
fn merge(plans: &[Plan; 2]) -> Result<Plan> {
    let mut both = plans[0].clone();
    for (pos, op) in &plans[1] {
        if let Some(prior) = both.insert(pos.clone(), op.clone()) {
            ensure!(prior == *op, "incompatible library and test argument conversions");
        }
    }
    Ok(both)
}

struct Changes {
    sites: BTreeMap<Position, Position>,
    report: Vec<Value>,
}

fn apply(root: &Path, provider: &str, plan: &Plan) -> Result<Changes> {
    let mut sites = BTreeMap::new();
    let mut report = Vec::new();
    let mut iter = plan.iter().peekable();
    while let Some(&(first, _)) = iter.peek() {
        let file = root.join(&first.path);
        let text = fs::read_to_string(&file)?;
        let mut result = String::new();
        let mut cursor = 0;
        while let Some((pos, op)) = iter.next_if(|(pos, _)| pos.path == first.path) {
            ensure!(pos.start >= cursor, "expected direct C argument");
            let arg = text.get(pos.start..pos.end).context("invalid C argument position")?;
            let expr = syn::parse_str::<syn::Expr>(arg)?;
            if let Some(record) = &op.record {
                record.check(&expr)?;
            } else {
                ensure!(
                    matches!(&expr,syn::Expr::Path(p) if p.attrs.is_empty() && p.qself.is_none())
                        || matches!(&expr,syn::Expr::Cast(c) if c.attrs.is_empty()),
                    "expected direct C argument"
                );
            }
            let replacement = op.wrap(provider, arg);
            result.push_str(&text[cursor..pos.start]);
            let start = result.len();
            result.push_str(&replacement);
            sites.insert(pos.clone(), Position { path: pos.path.clone(), start, end: result.len() });
            let mut detail = json!({"file":pos.path,"byte":pos.start,"original_type":op.origin,"abi_type":op.target,
                "operation":op.op,"before":arg,"after":replacement});
            if let Some(record) = &op.record {
                detail["original_type"] = json!(record.path);
                detail["layout"] = json!(record);
            }
            report.push(detail);
            cursor = pos.end;
        }
        result.push_str(&text[cursor..]);
        fs::write(file, result)?;
    }
    Ok(Changes { sites, report })
}

// An independent control for each build uses only the operands found
// by rustc in that build, with no edits at the other build's sites.
// The normal check will compare this caller with its fixed signatures.
fn control(root: &Path, provider: &str, plan: &Plan) -> Result<()> {
    let mut copies = BTreeMap::new();
    for (pos, op) in plan.iter().rev() {
        let file = root.join(&pos.path);
        let text = match copies.entry(file) {
            std::collections::btree_map::Entry::Occupied(e) => e.into_mut(),
            std::collections::btree_map::Entry::Vacant(e) => {
                let original = fs::read_to_string(e.key())?;
                e.insert(original)
            }
        };
        let arg = text.get(pos.start..pos.end).context("missing original C argument")?;
        let dest = op.target.replace("crate::", &format!("::{provider}::"));
        // Keep this independent of the publishing template. In
        // particular, a different local of the same type must fail.
        let replacement = match op.op.as_str() {
            "get" => format!("({arg}).get()"),
            "bits" => format!("::core::mem::transmute::<_,{dest}>({arg})"),
            "pointer" => format!("({arg}) as {dest}"),
            "record address" => {
                let record = op.record.as_ref().context("missing C record argument layout")?;
                let qualifier = match op.target.as_str() {
                    "*mut ::core::ffi::c_void" => "mut",
                    "*const ::core::ffi::c_void" => "const",
                    _ => bail!("invalid record pointer mutability"),
                };
                format!(
                    "{{{} (({arg}) as *{qualifier} ::{}) as *{qualifier} ::core::ffi::c_void}}",
                    record.checks(),
                    record.path
                )
            }
            _ => bail!("unknown representation in ABI control"),
        };
        text.replace_range(pos.start..pos.end, &replacement);
    }
    for (file, text) in copies {
        fs::write(file, text)?;
    }
    Ok(())
}

impl CallCheck<'_, '_> {
    pub(crate) fn arguments(&self, lib: &Path, required: &[Vec<String>; 2]) -> Result<([Snapshot; 2], Vec<Value>)> {
        let inspect = || Ok::<_, anyhow::Error>([self.sites(lib, false)?, self.sites(lib, true)?]);
        let before = inspect()?;
        let plans = [positions(self.source, &before[0].wanted)?, positions(self.source, &before[1].wanted)?];
        for (plan, expected) in plans.iter().zip(required) {
            let mut keys = plan.values().map(Conversion::key).collect::<Vec<_>>();
            keys.sort();
            ensure!(keys == *expected, "variadic representations changed after discovery");
        }
        let both = merge(&plans)?;
        if both.is_empty() {
            return Ok((before, Vec::new()));
        }
        let provider = ident(self.provider);
        let mut controls = Vec::new();
        let mut expanded = Vec::new();
        for (state, plan) in before.iter().zip(&plans) {
            let sites = plan.keys().map(Position::range).collect::<Vec<_>>();
            expanded.push(self.expansion(lib, state.test, "argument", &sites)?);
            if plan.is_empty() {
                controls.push(state.mir.clone());
                continue;
            }
            let temp = tempfile::tempdir()?;
            let copy = temp.path().join("src");
            crate::emit::copy(self.source, &copy)?;
            control(&copy, &provider, plan)?;
            controls.push(self.mir_view(lib, state.test, Some(&copy))?);
        }
        let changes = apply(self.source, &provider, &both)?;
        let after = inspect()?;
        for i in 0..2 {
            ensure!(
                after[i].wanted.is_empty() && before[i].declarations == after[i].declarations,
                "ABI conversions changed a declaration"
            );
            let observed = positions(self.source, &after[i].seen)?;
            for (input, op) in &plans[i] {
                ensure!(observed.get(&changes.sites[input]) == Some(op), "unverified conversion at {input:?}");
            }
            let sites = plans[i].keys().map(|p| changes.sites[p].range()).collect::<Vec<_>>();
            ensure!(
                expanded[i] == self.expansion(lib, after[i].test, "argument", &sites)?,
                "conversion changed expanded syntax elsewhere"
            );
            ensure!(controls[i] == after[i].mir, "variadic caller differs from the ABI control");
        }
        Ok((after, changes.report))
    }
}
