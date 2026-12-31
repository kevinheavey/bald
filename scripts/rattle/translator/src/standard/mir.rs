//! Compare every optimized instruction. A forwarded call can disappear
//! into its caller and leave only its inline scope. Remove just the
//! specified frames, preserving all nested names, locals and instructions.
use super::*;
use std::collections::BTreeSet;

const BODY: &str = "fn __rt_str_bytes(_1: &str) -> core::str::iter::Bytes<'_> {
    debug s => _1;
    let mut _0: core::str::iter::Bytes<'_>;

    bb0: {
        _0 = core::str::<impl str>::bytes(move _1) -> [return: bb1, unwind continue];
    }

    bb1: {
        return;
    }
}

";

type Expected = BTreeMap<String, usize>;

fn scope(line: &str) -> Option<(usize, &str)> {
    let (id, tail) = line.trim_start_matches(' ').strip_prefix("scope ")?.split_once(' ')?;
    if !tail.ends_with("{\n") {
        return None;
    }
    let id = id.parse().ok()?;
    Some((id, tail))
}

fn flatten(body: &str, expected: &mut Expected) -> Result<String> {
    let mut skip = BTreeSet::new();
    let mut ids = BTreeSet::new();
    for line in body.split_inclusive('\n') {
        let Some((id, tail)) = scope(line) else { continue };
        ensure!(id > 0 && ids.insert(id), "ambiguous MIR scope");
        let Some(name) = tail.strip_prefix("(inlined ").and_then(|s| s.strip_suffix(") {\n")) else { continue };
        if let Some(left) = expected.get_mut(name) {
            ensure!(*left > 0, "unexpected additional inlining of {name}");
            *left -= 1;
            skip.insert(id);
        }
    }
    if skip.is_empty() {
        return Ok(body.to_owned());
    }
    let mut result = String::new();
    let mut frames = Vec::<usize>::new();
    for line in body.split_inclusive('\n') {
        let code = line.trim_start_matches(' ');
        let indent = line.len() - code.len();
        if let Some(&outer) = frames.last() {
            if outer == indent && code == "}\n" {
                frames.pop();
                continue;
            }
            ensure!(indent >= outer + 4, "unclosed MIR frame");
        }
        let keep = frames.len() * 4;
        if let Some((id, tail)) = scope(line) {
            if skip.contains(&id) {
                frames.push(indent);
                continue;
            }
            let new = id - skip.range(..id).count();
            result.push_str(&line[keep..indent]);
            result.push_str(&format!("scope {new} {tail}"));
        } else {
            result.push_str(&line[keep..]);
        }
    }
    ensure!(frames.is_empty(), "unterminated inlined scope");
    Ok(result)
}

pub(super) fn compare(old: &str, new: &str, sites: &Sites) -> Result<()> {
    let mut before = Expected::new();
    let mut after = Expected::new();
    let mut forwarder = false;
    for site in sites.values() {
        let (counts,method)=match &site.kind {
            Kind::Format(trait_name,number)=>(&mut before,format!(
                "<core::num::nonzero::NonZero<{number}> as core::fmt::{trait_name}>::fmt")),
            Kind::Os(_)=>(&mut after,"<alloc::borrow::Cow<'_, std::ffi::os_str::OsStr> as core::convert::AsRef<std::ffi::os_str::OsStr>>::as_ref".to_owned()),
            Kind::Bytes(_)=>{
                forwarder=true;
                (&mut after,"__rt_str_bytes".to_owned())
            },
        };
        *counts.entry(method).or_default() += site.expansions;
    }
    let owned;
    let current = if forwarder {
        ensure!(!old.contains(BODY) && new.matches(BODY).count() == 1, "expected one direct str::bytes forwarder");
        owned = new.replacen(BODY, "", 1);
        owned.as_str()
    } else {
        new
    };
    let mut changed = current.split_inclusive("\n}\n");
    for prior in old.split_inclusive("\n}\n") {
        let updated = changed.next().context("missing MIR body")?;
        if prior != updated {
            ensure!(
                flatten(prior, &mut before)? == flatten(updated, &mut after)?,
                "standard method changed inlined MIR in {}",
                prior.lines().find(|line| !line.is_empty()).unwrap_or_default()
            );
        }
    }
    ensure!(
        changed.next().is_none() && before.values().chain(after.values()).all(|n| *n == 0),
        "unexpected scope counts in standard method comparison: {before:?} {after:?}"
    );
    Ok(())
}
