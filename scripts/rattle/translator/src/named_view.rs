//! A public unsized transparent slice cannot be defined in user Rattle.
//! Preserve its name, lifetime and fat-pointer representation. Check the
//! changed Rust interface and every consumer in this application.
use crate::{graph::Package, reports::digest_bytes, resolve::Resolver, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

mod edit;
mod evidence;
mod syntax;
#[cfg(test)]
mod tests;
use evidence::Evidence;

const LIFE: &str = "'__view";

pub(super) fn apply(src: &Path, name: &str, p: &Package, r: &Resolver<'_>, candidate: &str) -> Result<Value> {
    let id = crate::graph::ident(name);
    let source = src.join("lib.rs");
    let text = fs::read_to_string(&source)?;
    ensure!(!text.starts_with('\u{feff}'), "slice view has a byte order mark");
    let inspect = |test, plan| Evidence::read(src, &r.named_view(&id, p, src, test, candidate)?, candidate, plan);
    let before = [inspect(false, None)?, inspect(true, None)?];
    let first = &before[0];
    first.compatible(&before[1])?;
    let tracking = [r.forward(&id, p, src, false)?, r.forward(&id, p, src, true)?];
    let mut plan = syntax::plan(&text, first)?;
    let (witness, edits) = plan.finish()?;
    fs::write(&source, &witness)?;
    let mut comparisons = Vec::new();
    let mut after = Vec::new();
    for (test, old) in [false, true].into_iter().zip(before.iter()) {
        r.check_lints(&id, p, src, test)?;
        comparisons.push(old.compare(inspect(test, Some(&plan))?, &plan)?);
        after.push(r.forward(&id, p, src, test)?);
    }
    let tracked = crate::script::check_forward_locations(&p.src, src, &tracking[0], Some(&tracking[1]), &after)?;
    let digest = crate::emit::hash(src)?;
    r.register_view(name, p, src, src.parent().context("missing view package")?, &digest)?;
    // Rust has no DerefUnsized. The check used a trait with that exact
    // interface. Publish the original Rattle trait instead of the witness.
    ensure!(
        witness.matches(&plan.adapter).count() == 1 && witness.ends_with(&plan.generated),
        "ambiguous view adapter"
    );
    let added = plan.generated.replace(&plan.adapter, "pub use ::core::ops::DerefUnsized as Deref;");
    let target = format!("{}{added}", &witness[..witness.len() - plan.generated.len()]);
    syn::parse_file(&target)?;
    fs::write(&source, &target)?;
    Ok(json!({"rule":"public named slice view","classification":"experimental",
        "type":candidate,"owner":first.owner,"element":first.element,"size":first.layout.0,"align":first.layout.1,
        "edits":edits,"added":added,
        "library":comparisons[0],"test":comparisons[1],"tracking":tracked,"rust_witness":digest,
        "delegates":plan.forwards,"module":plan.module,"projections":plan.projections,
        "verification":"Rust shared-slice ABI, conversion, field access, delegation and call identities in library and test builds.",
        "limit":"Closed Rust callers only. The public type is a borrowed value and projections use explicit lifetime traits. Unchecked conversions retain their original preconditions."}))
}
