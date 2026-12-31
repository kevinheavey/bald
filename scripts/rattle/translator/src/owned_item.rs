//! Make the inferred Self parameter of a standard ToOwned item explicit.
//! Preserve the function item, trait import, receiver and destination.
//! In particular do not replace a function pointer with a closure.
use crate::{graph::Package, projection::Executable, resolve::Resolver, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

#[cfg(test)]
mod tests;

#[derive(Debug, PartialEq, Eq, Clone)]
struct Item {
    end: usize,
    receiver: String,
    concrete: String,
}

type Site = (PathBuf, usize);
type Calls = BTreeMap<Site, Item>;

pub(super) fn candidate(rows: &str) -> bool {
    rows.lines().any(|line| line.starts_with("owned_item\tinferred\t"))
}

#[derive(Default)]
struct Inventory {
    seen: BTreeMap<Site, usize>,
    inferred: Calls,
    explicit: Calls,
}

fn inventory(src: &Path, rows: &str) -> Result<Inventory> {
    let mut out = Inventory::default();
    for row in rows.lines() {
        if let Some(loc) = row.strip_prefix("owned_seen\t") {
            *out.seen.entry(at(src, loc)?).or_default() += 1;
        } else if let Some(record) = row.strip_prefix("owned_item\t") {
            let fields = record.split('\t').collect::<Vec<_>>();
            let [state, form, concrete, start, end] = fields.as_slice() else { bail!("invalid ToOwned record") };
            if *state == "explicit" && *start == "expanded" {
                continue;
            }
            ensure!(*start != "expanded" && *end != "expanded", "ToOwned item from a macro expansion");
            let receiver = match *form {
                "str" => "str",
                // An inference hole changes rustc's user type annotation in
                // the MIR. Use an explicit element, then recheck the item.
                "slice" => {
                    let syn::Type::Slice(s) = syn::parse_str::<syn::Type>(concrete)? else {
                        bail!("invalid ToOwned slice")
                    };
                    ensure!(
                        matches!(&*s.elem,syn::Type::Path(path) if path.qself.is_none() && path.path.get_ident().is_some_and(|name|*concrete==format!("[{name}]"))),
                        "ToOwned needs a simple slice element type, got {concrete}"
                    );
                    *concrete
                }
                "Path" => "::std::path::Path",
                "OsStr" => "::std::ffi::OsStr",
                "CStr" => "::std::ffi::CStr",
                _ => bail!("unknown ToOwned receiver"),
            };
            let (file, lo) = at(src, start)?;
            let (last, hi) = at(src, end)?;
            ensure!(file == last && hi > lo && !concrete.is_empty(), "invalid ToOwned location");
            let items = match *state {
                "inferred" => &mut out.inferred,
                "explicit" => &mut out.explicit,
                _ => bail!("unknown ToOwned selection"),
            };
            let item = Item { end: hi, receiver: receiver.into(), concrete: (*concrete).into() };
            ensure!(items.insert((file, lo), item).is_none(), "ambiguous ToOwned item");
        }
    }
    Ok(out)
}

fn qualify(text: &str, receiver: &str) -> Result<String> {
    let item: syn::ExprPath = syn::parse_str(text)?;
    let segments = &item.path.segments;
    ensure!(
        item.qself.is_none()
            && item.attrs.is_empty()
            && !text.contains(['\n', '\r', '/', '!'])
            && segments.len() >= 2
            && segments.last().is_some_and(|v| v.ident == "to_owned")
            && segments.iter().all(|v| matches!(v.arguments, syn::PathArguments::None)),
        "unsupported ToOwned item syntax"
    );
    let boundary = segments[segments.len() - 2].ident.span().byte_range().end;
    let (prefix, suffix) = text.split_at(boundary);
    let updated = format!("<{receiver} as {prefix}>{suffix}");
    syn::parse_str::<syn::ExprPath>(&updated)?;
    Ok(updated)
}

fn rewrite(src: &Path, modes: &[Inventory; 2]) -> Result<([Calls; 2], Vec<Value>)> {
    let mut grouped = BTreeMap::<&Path, BTreeMap<usize, &Item>>::new();
    for mode in modes {
        for (site, item) in &mode.inferred {
            for m in modes {
                if let Some(n) = m.seen.get(site) {
                    ensure!(
                        *n == 1 && m.inferred.get(site) == Some(item),
                        "ToOwned item is repeated or resolves differently under cfg(test)"
                    );
                }
            }
            ensure!(mode.seen.contains_key(site), "unobserved ToOwned reference");
            grouped.entry(&site.0).or_default().insert(site.1, item);
        }
    }
    let mut expected = [Calls::new(), Calls::new()];
    let mut report = vec![];
    for (file, items) in grouped {
        let text = fs::read_to_string(file)?;
        let mut result = String::new();
        let mut cursor = 0;
        for (start, item) in items {
            result.push_str(text.get(cursor..start).context("overlapping ToOwned edits")?);
            let original = text.get(start..item.end).context("invalid ToOwned expression")?;
            let replacement = qualify(original, &item.receiver)?;
            let pos = result.len();
            result.push_str(&replacement);
            cursor = item.end;
            let active = modes.each_ref().map(|mode| mode.inferred.contains_key(&(file.to_owned(), start)));
            for (mode, present) in active.into_iter().enumerate() {
                if present {
                    expected[mode].insert((file.to_owned(), pos), Item { end: result.len(), ..item.clone() });
                }
            }
            report.push(json!({"file":file.strip_prefix(src)?,"byte":start,"before":original,"after":replacement,
                "receiver":item.concrete,"library":active[0],"test":active[1]}));
        }
        result.push_str(&text[cursor..]);
        fs::write(file, result)?;
    }
    Ok((expected, report))
}

pub(super) fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<Value> {
    let current = inventory(src, rows)?;
    let other = inventory(src, &r.discover_mode(id, p, src, !p.test)?)?;
    let modes = if p.test { [other, current] } else { [current, other] };
    let before =
        Executable::collect(|test, remap| r.body_fingerprints(id, p, src, test, remap, (0, "--bald-fingerprint")))?;
    let (expected, sites) = rewrite(src, &modes)?;
    ensure!(!sites.is_empty(), "empty ToOwned rewrite");
    for (test, expected) in [false, true].into_iter().zip(&expected) {
        r.check_lints(id, p, src, test)?;
        let observed = inventory(src, &r.discover_mode(id, p, src, test)?)?;
        ensure!(
            observed.inferred.is_empty()
                && expected
                    .iter()
                    .all(|(pos, call)| observed.seen.get(pos) == Some(&1) && observed.explicit.get(pos) == Some(call)),
            "qualification changed a ToOwned selection in test={test}"
        );
    }
    let after = Executable::collect(|test, remap| {
        let sites = expected[usize::from(test)].keys().map(|(file, start)| (file, *start));
        let mode = crate::projection::inserted("--bald-owned-item", sites)?;
        r.body_fingerprints(id, p, src, test, remap, (0, &mode))
    })?;
    before.verify(&after,src,p,"explicit ToOwned receiver",json!({
        "classification":"compatibility","rule":"explicit ToOwned receiver","sites":sites,
        "verification":"The standard trait item and inferred receiver were resolved again. Both Rust configurations retained their unoptimized executable MIR after reindexing lint roots across the exact inserted type nodes."
    }))
}
