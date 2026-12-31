//! Standard method spellings with a compiler comparison of the inlined
//! code. A literal macro must keep its original primitive lookup in clients.
use crate::{graph::Package, resolve::Resolver, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};
use syn::spanned::Spanned;

pub(crate) mod facade;
mod mir;
pub(crate) mod path;
#[cfg(test)]
mod path_tests;
#[cfg(test)]
mod tests;

const BYTES: &str = "::core::primitive::str::bytes";
const ALIAS: &str = "$crate::__rt_str_bytes";
const SOURCE: &str = r#"
#[doc(hidden)]
#[inline(always)]
pub fn __rt_str_bytes(s: &str) -> ::core::str::Bytes<'_> {
    str::bytes(s)
}
"#;

#[derive(Clone, Debug, PartialEq, Eq)]
enum Kind {
    Format(String, String),
    Os(bool),
    Bytes(String),
}
#[derive(Clone, Debug, PartialEq, Eq)]
struct Site {
    end: usize,
    kind: Kind,
    witness: String,
    expansions: usize,
}
type Sites = BTreeMap<(PathBuf, usize), Site>;

pub fn candidate(rows: &str) -> bool {
    rows.lines().any(|s| s.starts_with("standard_") && s.split('\t').nth(1) == Some("original"))
}

fn parse(src: &Path, rows: &str, after: bool) -> Result<Sites> {
    let mut result = Sites::new();
    for row in rows.lines().filter(|s| s.starts_with("standard_")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let Some([record, state, lo, hi, rest @ ..]) = fields.get(..) else { bail!("short standard method evidence") };
        if after == (*state == "original") {
            continue;
        }
        let (kind, witness) = match (*record, *state, rest) {
            ("standard_exp", "get" | "original", [tr @ ("LowerExp" | "UpperExp"), num, key]) => {
                (Kind::Format((*tr).into(), (*num).into()), *key)
            }
            (
                "standard_os",
                "borrow" | "original",
                [mode @ ("owned" | "reference"), "&std::ffi::os_str::OsStr", key],
            ) => (Kind::Os(*mode == "owned"), *key),
            ("standard_bytes", "alias" | "original", [name, key]) => (Kind::Bytes((*name).into()), *key),
            _ => bail!("invalid standard method evidence"),
        };
        let (file, start) = at(src, lo)?;
        let (other, end) = at(src, hi)?;
        ensure!(file == other && start < end, "invalid standard method span");
        let site = result.entry((file, start)).or_insert_with(|| Site {
            end,
            kind: kind.clone(),
            witness: witness.into(),
            expansions: 0,
        });
        ensure!(
            site.kind == kind
                && site.witness == witness
                && site.end == end
                && (site.expansions == 0 || matches!(kind, Kind::Bytes(_))),
            "conflicting macro expansions"
        );
        site.expansions += 1;
    }
    Ok(result)
}

fn compatible(a: &Sites, b: &Sites) -> bool {
    a.len() == b.len() && a.iter().all(|(key, u)| b.get(key).is_some_and(|v| u.kind == v.kind && u.end == v.end))
}

fn replacement(text: &str, start: usize, site: &Site) -> Result<String> {
    let old = text.get(start..site.end).context("invalid method location")?;
    match &site.kind {
        Kind::Format(_, _) => {
            ensure!(
                matches!(syn::parse_str::<syn::Expr>(old)?, syn::Expr::Field(_)),
                "expected a direct NonZero field"
            );
            Ok(format!("{old}.get()"))
        }
        Kind::Os(owned) => {
            ensure!(
                matches!((owned, old), (true, "(&*self)") | (false, "(**self)" | "(&**self)")),
                "expected a direct Cow<OsStr> self borrow"
            );
            let receiver = if *owned { "&self" } else { "self" };
            Ok(format!("::core::convert::AsRef::<::std::ffi::OsStr>::as_ref({receiver})"))
        }
        Kind::Bytes(name) => {
            let parsed = syn::parse_file(text)?;
            let found = parsed.items.iter().any(|item| {
                let syn::Item::Macro(m) = item else { return false };
                let span = m.mac.span().byte_range();
                m.mac.path.is_ident("macro_rules")
                    && m.ident.as_ref().is_some_and(|id| id == name)
                    && span.start < start
                    && span.end > site.end
            });
            ensure!(found && old == BYTES, "expected an absolute str::bytes lookup in a local macro");
            Ok(ALIAS.to_owned())
        }
    }
}

fn rewrite(src: &Path, lib: &Sites, tests: &Sites) -> Result<([Sites; 2], Vec<Value>)> {
    ensure!(!lib.is_empty() && compatible(lib, tests), "different standard methods under cfg(test)");
    let needs_alias = lib.values().any(|s| matches!(s.kind, Kind::Bytes(_)));
    if needs_alias {
        ensure!(
            !fs::read_to_string(src.join("lib.rs"))?.contains("__rt_str_bytes"),
            "string helper name is already in use"
        );
    }
    let mut output = [Sites::new(), Sites::new()];
    let mut edits = vec![];
    let mut files = BTreeMap::<_, Vec<_>>::new();
    for key in lib.keys() {
        files.entry(&key.0).or_default().push(key);
    }
    for (file, keys) in files {
        let old = fs::read_to_string(file)?;
        let mut text = String::new();
        let mut pos = 0;
        for key in keys {
            let start = key.1;
            let site = &lib[key];
            text.push_str(old.get(pos..start).context("overlapping standard calls")?);
            let new = replacement(&old, start, site)?;
            let at = text.len();
            text.push_str(&new);
            pos = site.end;
            for (slot, prior) in output.iter_mut().zip([lib, tests]) {
                slot.insert((file.clone(), at), Site { end: text.len(), ..prior[key].clone() });
            }
            edits.push(json!({"file":file.strip_prefix(src)?,"byte":start,"source":old[start..pos],
                "replacement":new,"library_uses":site.expansions,"test_uses":tests[key].expansions}));
        }
        text.push_str(&old[pos..]);
        syn::parse_file(&text)?;
        fs::write(file, text)?;
    }
    if needs_alias {
        let file = src.join("lib.rs");
        let mut text = fs::read_to_string(&file)?;
        text.push_str(SOURCE);
        syn::parse_file(&text)?;
        fs::write(file, text)?;
    }
    Ok((output, edits))
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, facts: &str) -> Result<Value> {
    let local = parse(src, facts, false)?;
    let alternate = parse(src, &r.discover_mode(id, p, src, !p.test)?, false)?;
    let before = if p.test { [alternate, local] } else { [local, alternate] };
    let mir = [r.inlined_mir(id, p, src, false)?, r.inlined_mir(id, p, src, true)?];
    let (expected, sites) = rewrite(src, &before[0], &before[1])?;
    for (test, prior) in [false, true].into_iter().zip(mir) {
        r.check_lints(id, p, src, test)?;
        let rows = r.discover_mode(id, p, src, test)?;
        let current = parse(src, &rows, true)?;
        let target = &expected[usize::from(test)];
        ensure!(
            !candidate(&rows) && target.iter().all(|(k, v)| current.get(k) == Some(v)),
            "standard rewrite changed the selected method or macro expansion"
        );
        mir::compare(&prior, &r.inlined_mir(id, p, src, test)?, target)?;
    }
    Ok(json!({"rule":"standard method spellings","classification":"experimental","sites":sites,
        "exported_forwarder":before[0].values().any(|site|matches!(site.kind,Kind::Bytes(_))),
        "verification":"Checked both Rust configurations, including nominal call targets and inlined MIR. Only identified inline scopes and a direct str::bytes forwarder may change.",
        "limit":"NonZero exponent formatting on fields, borrowing Cow<OsStr> through AsRef and absolute str::bytes paths used by literal macros. A macro can add a doc-hidden function to keep primitive lookup in its defining crate."}))
}
