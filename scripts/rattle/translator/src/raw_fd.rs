//! Rust's IntoRawFd accepts an i32 unchanged. Preserve that operation
//! without constructing an owning descriptor or narrowing its value range.
use crate::{graph::Package, resolve::Resolver, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

#[cfg(test)]
mod tests;

const ADAPTER: &str = include_str!("raw_fd/adapter.rs");
const PREFIX: &str = "crate::__BaldRawFd(";
const RULE: &str = "raw descriptor transfer";

#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize)]
struct Constant {
    path: String,
    value: i32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Call {
    constant: Option<Constant>,
    end: usize,
    spelling: String,
    target: String,
    value: String,
    method: String,
}
type Sites = BTreeMap<PathBuf, BTreeMap<usize, Call>>;

pub(crate) fn candidate(records: &str) -> bool {
    records.lines().any(|s| s.starts_with("raw_fd\t") || s.starts_with("raw_fd_unknown\t"))
}

fn inventory(src: &Path, records: &str, wanted: &str) -> Result<(Sites, String)> {
    let mut sites = Sites::new();
    let mut implementation = None;
    let mut sources = BTreeMap::new();
    for row in records.lines() {
        if let Some(detail) = row.strip_prefix("raw_fd_unknown\t") {
            bail!(
                "unsupported raw descriptor argument at {detail}. Expected a direct, exclusive transfer to std IntoRawFd"
            );
        }
        let Some(record) = row.strip_prefix("raw_fd\t") else { continue };
        let fields = record.split('\t').collect::<Vec<_>>();
        let [mode, start, end, target, value, path, number, method, selected] = fields.as_slice() else {
            bail!("invalid raw descriptor call record");
        };
        ensure!(*mode == wanted && !fields.contains(&""), "unexpected raw descriptor argument at {start}");
        ensure!(*implementation.get_or_insert(*selected) == *selected, "inconsistent IntoRawFd implementations");
        let (file, lo) = at(src, start)?;
        let (other, hi) = at(src, end)?;
        ensure!(file == other && lo < hi, "invalid raw descriptor span at {start}");
        let text = match sources.entry(file.clone()) {
            std::collections::btree_map::Entry::Vacant(e) => e.insert(fs::read_to_string(&file)?),
            std::collections::btree_map::Entry::Occupied(e) => e.into_mut(),
        };
        let spelling = text.get(lo..hi).context("invalid descriptor argument")?.to_owned();
        let constant = match (*path, *number) {
            ("-", "-") => None,
            ("-", _) | (_, "-") => bail!("incomplete descriptor constant"),
            (path, n) => Some(Constant { path: path.into(), value: n.parse()? }),
        };
        let call = Call {
            constant,
            end: hi,
            spelling,
            target: (*target).into(),
            value: (*value).into(),
            method: (*method).into(),
        };
        ensure!(sites.entry(file).or_default().insert(lo, call).is_none(), "duplicate raw descriptor site at {start}");
    }
    Ok((sites, implementation.context("missing raw descriptor argument")?.into()))
}

// Insert only the constructor. Preserve the exact argument, including
// parentheses, comments and the original binding's scope.
fn edit(src: &Path, sites: Sites) -> Result<(Sites, Vec<Value>)> {
    let mut files = vec![];
    crate::specialize::files(src, &mut files)?;
    for file in &files {
        ensure!(
            !fs::read_to_string(file)?.contains("__BaldRawFd"),
            "reserved raw descriptor name in {}",
            file.display()
        );
    }
    let mut expected = Sites::new();
    let mut edits = vec![];
    for (file, calls) in sites {
        let old = fs::read_to_string(&file)?;
        let mut text = String::new();
        let mut pos = 0;
        for (start, call) in calls {
            text.push_str(old.get(pos..start).context("overlapping raw descriptor spans")?);
            let value = old.get(start..call.end).context("invalid raw descriptor span")?;
            ensure!(call.spelling == value, "changed descriptor argument");
            let offset = text.len();
            text.push_str(PREFIX);
            text.push_str(value);
            text.push(')');
            edits.push(json!({"file":file.strip_prefix(src)?, "start":start, "end":call.end,
                              "argument":value, "target":call.target, "source":call.value, "constant":call.constant, "method":call.method}));
            pos = call.end;
            expected
                .entry(file.clone())
                .or_default()
                .insert(offset, Call { end: text.len(), spelling: text[offset..].to_owned(), ..call });
        }
        text.push_str(&old[pos..]);
        fs::write(file, text)?;
    }
    let file = src.join("lib.rs");
    fs::write(&file, format!("{}\n{ADAPTER}", fs::read_to_string(&file)?))?;
    Ok((expected, edits))
}

#[derive(Debug)]
pub(crate) struct Verified {
    expected: Sites,
    implementations: Vec<String>,
}

// A projected binding has a separate crate identity. Only a constant
// from one direct supplier can change identity, and its path, value,
// spelling, callee and selected conversion must still match exactly.
fn projected(expected: &Sites, actual: &Sites) -> Result<(String, BTreeMap<String, String>)> {
    let mut adjusted = expected.clone();
    let mut supplier = None;
    let mut changes = BTreeMap::new();
    for (file, calls) in &mut adjusted {
        for (pos, call) in calls {
            let Some(other) = actual.get(file).and_then(|sites| sites.get(pos)) else {
                bail!("moved descriptor operand");
            };
            if call.value != other.value {
                let constant = call.constant.as_ref().context("changed nonconstant descriptor operand")?;
                let (name, _) = constant.path.split_once("::").context("missing descriptor constant path")?;
                let prefix = format!("{name}:DefPathHash(");
                ensure!(
                    call.value.starts_with(&prefix)
                        && other.value.starts_with(&prefix)
                        && *supplier.get_or_insert(name.to_owned()) == name,
                    "different descriptor constant providers"
                );
                if let Some(replacement) = changes.insert(call.value.clone(), other.value.clone()) {
                    ensure!(replacement == other.value, "inconsistent projected constant");
                }
                call.value.clone_from(&other.value);
            }
        }
    }
    ensure!(&adjusted == actual, "changed descriptor sites, constant values or method");
    Ok((supplier.context("expected a projected constant")?, changes))
}

impl Verified {
    pub(crate) fn recheck(
        &self,
        src: &Path,
        id: &str,
        p: &Package,
        r: &Resolver<'_>,
    ) -> Result<BTreeMap<String, String>> {
        ensure!(
            fs::read_to_string(src.join("lib.rs"))?.matches(ADAPTER).count() == 1,
            "changed raw descriptor adapter"
        );
        let mut mapping = None;
        for (test, implementation) in [false, true].into_iter().zip(&self.implementations) {
            let (actual, selected) = inventory(src, &r.discover_mode(id, p, src, test)?, "wrapped")?;
            ensure!(&selected == implementation, "changed final raw descriptor conversion");
            let changes = if actual == self.expected {
                BTreeMap::new()
            } else {
                let (supplier, changes) =
                    projected(&self.expected, &actual).context("changed final raw descriptor transfer")?;
                let pair = r.descriptor_binding_pair(id, p, src, test, &supplier)?;
                for (records, expected) in pair.iter().zip([&self.expected, &actual]) {
                    let (sites, method) = inventory(src, records, "wrapped")?;
                    ensure!(&sites == expected && method == selected, "unexplained descriptor binding change");
                }
                changes
            };
            if let Some(lib) = mapping.replace(changes) {
                ensure!(Some(&lib) == mapping.as_ref(), "different descriptor projections in tests");
            }
        }
        mapping.context("missing final descriptor checks")
    }
}

pub(crate) fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<(Value, Verified)> {
    let inspect = |test, mode| inventory(src, &r.discover_mode(id, p, src, test)?, mode);
    let (sites, original) = inspect(false, "direct")?;
    let (tests, test_impl) = inspect(true, "direct")?;
    ensure!(sites == tests && original == test_impl, "different raw descriptor calls in library and tests");
    let before = [r.forward(id, p, src, false)?, r.forward(id, p, src, true)?];
    let (expected, edits) = edit(src, sites)?;
    let mut after = vec![];
    let mut implementations = vec![];
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
        let (now, selected) = inspect(test, "wrapped")?;
        ensure!(now == expected && selected != original, "changed raw descriptor call or conversion");
        implementations.push(selected);
        after.push(r.forward(id, p, src, test)?);
    }
    let (tracked, unread) = crate::script::check_dispatch_locations(&p.src, src, &before, &after, None, None)?;
    let report = json!({"classification":"experimental","rule":RULE,"sites":edits,
        "original_implementation":original,"wrapped_implementations":implementations,
        "tracked_references":tracked,"unread_location_files":unread,
        "verification":"Rustc checked the selected callee, every use of its descriptor parameter and both IntoRawFd method bodies in the library and tests. Rebuilt declarations require the same resolved constant paths and values, imports and qualified MIR.",
        "limit":"One concrete i32 argument to a free function. The wrapper forwards the number unchanged and neither owns nor closes the descriptor."});
    Ok((report, Verified { expected, implementations }))
}
