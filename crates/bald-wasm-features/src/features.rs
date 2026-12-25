//! Shared target-feature policy for final and relocatable links.
use crate::object::FeaturePolicy;
use crate::{Options, object::Object};
use anyhow::Result;
use bald_input_archive::display_name;
use std::collections::{BTreeMap, BTreeSet};

/// As in wasm-ld, TLS in the output needs atomics and bulk-memory, with or
/// without shared memory; cooperative threading needs no atomics.
pub fn check_tls(opts: &Options, features: &BTreeSet<String>) -> Result<()> {
    if !opts.diagnostics.check_features {
        return Ok(());
    }
    let missing: Vec<_> = ["bulk-memory", "atomics"]
        .into_iter()
        .filter(|&feature| !(opts.cooperative_threading() && feature == "atomics"))
        .filter(|feature| !features.contains(*feature))
        .map(|feature| format!("'{feature}' feature must be used in order to use thread-local storage"))
        .collect();
    anyhow::ensure!(missing.is_empty(), "{}", missing.join("\n"));
    Ok(())
}

/// The features the output allows, all of them used (`+`).
pub fn collect(opts: &Options, objects: &[Object], active: &[bool]) -> Result<BTreeSet<String>> {
    collect_after(opts, objects, active, Vec::new())
}

/// Missing exports precede target-feature violations and share their error budget.
pub fn collect_after(
    opts: &Options,
    objects: &[Object],
    active: &[bool],
    earlier_errors: Vec<String>,
) -> Result<BTreeSet<String>> {
    if opts.diagnostics.error_limit != 0 && earlier_errors.len() > opts.diagnostics.error_limit {
        return Err(anyhow::Error::msg(error_report(earlier_errors, std::iter::empty(), opts.diagnostics.error_limit)));
    }
    let live = objects.iter().zip(&active[..objects.len()]).filter_map(|(object, &on)| on.then_some(object));
    let mut used = BTreeSet::new();
    let mut disallowed = BTreeSet::new();
    for object in live.clone() {
        for (policy, name) in &object.features {
            match policy {
                FeaturePolicy::Used => used.insert(name.as_str()),
                FeaturePolicy::Disallowed => disallowed.insert(name.as_str()),
            };
        }
    }
    // Inputs and options outlive the checks; only the returned map needs owners.
    let mut allowed =
        opts.features.as_ref().map(|names| names.iter().map(String::as_str).collect()).unwrap_or_else(|| used.clone());
    allowed.extend(opts.extra_features.iter().map(String::as_str));
    if opts.pic() {
        allowed.insert("mutable-globals");
    }
    if opts.diagnostics.check_features
        && (!disallowed.is_disjoint(&used)
            || (opts.features.is_some() && !used.is_subset(&allowed))
            || (opts.shared_memory()
                && (disallowed.contains("shared-mem")
                    || !allowed.contains("atomics")
                    || !allowed.contains("bulk-memory"))))
    {
        return Err(feature_errors(opts, live, &allowed, earlier_errors));
    }
    if !earlier_errors.is_empty() {
        return Err(anyhow::Error::msg(error_report(earlier_errors, std::iter::empty(), opts.diagnostics.error_limit)));
    }
    Ok(allowed.into_iter().map(str::to_owned).collect())
}

/// Recover the input names only on a failed link. wasm-ld reports shared-memory
/// requirements first, then violations of --features, then conflicts between inputs.
#[cold]
fn feature_errors<'a, 'data: 'a>(
    opts: &Options,
    live: impl Iterator<Item = &'a Object<'data>> + Clone,
    allowed: &BTreeSet<&str>,
    earlier_errors: Vec<String>,
) -> anyhow::Error {
    let mut used_by = BTreeMap::new();
    let mut denied_by = BTreeMap::new();
    for obj in live.clone() {
        for (policy, name) in &obj.features {
            let sources = match policy {
                FeaturePolicy::Used => &mut used_by,
                FeaturePolicy::Disallowed => &mut denied_by,
            };
            sources.entry(name.as_str()).or_insert(obj.name.as_str());
        }
    }
    let shared = opts.shared_memory();
    let shared_denied = denied_by.get("shared-mem").filter(|_| shared).map(|obj| {
        let obj = display_name(obj);
        format!("--shared-memory is disallowed by {obj} because it was not compiled with 'atomics' or 'bulk-memory' features.")
    });
    let missing_shared = ["atomics", "bulk-memory"]
        .into_iter()
        .filter(|name| shared && !allowed.contains(name))
        .map(|name| format!("'{name}' feature must be used in order to use shared memory"));
    let not_allowed = used_by
        .iter()
        .filter(|(name, _)| !allowed.contains(*name))
        .map(|(name, obj)| format!("Target feature '{name}' used by {} is not allowed.", display_name(obj)));
    let conflicts = live.flat_map(|obj| {
        obj.features.iter().filter_map(|(policy, name)| {
            if *policy != FeaturePolicy::Used {
                return None;
            }
            let denied = display_name(denied_by.get(name.as_str())?);
            Some(format!(
                "Target feature '{name}' used in {} is disallowed by {denied}. Use --no-check-features to suppress.",
                display_name(&obj.name)
            ))
        })
    });
    let messages = shared_denied.into_iter().chain(missing_shared).chain(not_allowed).chain(conflicts);
    anyhow::Error::msg(error_report(earlier_errors, messages, opts.diagnostics.error_limit))
}

fn error_report(earlier: Vec<String>, features: impl Iterator<Item = String>, limit: usize) -> String {
    let messages = earlier.into_iter().chain(features);
    bald_wasm_output_kind::limit_errors(messages, limit).collect::<Vec<_>>().join("\n\n")
}
