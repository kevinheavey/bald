mod attributes;
#[cfg(test)]
mod attributes_tests;
mod disabled;
pub(crate) mod forms;

use crate::{
    graph::{Package, ident},
    resolve::Resolver,
};
use anyhow::{Context, Result, ensure};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::Path};

fn walk(path: &Path) -> Result<Vec<fs::DirEntry>> {
    let mut entries = fs::read_dir(path)?.collect::<std::io::Result<Vec<_>>>()?;
    entries.sort_by_key(|e| e.file_name());
    for e in &entries {
        let ty = e.file_type()?;
        ensure!(ty.is_file() || ty.is_dir(), "unsupported source entry {:?}", e.path());
    }
    Ok(entries)
}
pub(crate) fn copy(src: &Path, dst: &Path) -> Result<()> {
    fs::create_dir(dst)?;
    for e in walk(src)? {
        let target = dst.join(e.file_name());
        if e.file_type()?.is_dir() {
            copy(&e.path(), &target)?;
        } else {
            ensure!(
                !matches!(e.file_name().to_str(), Some("BUILD" | "BUILD.bazel" | "MODULE.bazel" | "WORKSPACE")),
                "nested Bazel file {:?}",
                e.path()
            );
            fs::copy(e.path(), target)?;
        }
    }
    Ok(())
}

pub(crate) fn hash(path: &Path) -> Result<String> {
    let mut hasher = Sha256::new();
    for e in walk(path)? {
        let name = e.file_name();
        hasher.update(name.as_encoded_bytes());
        if e.file_type()?.is_dir() {
            hasher.update([0, 1]);
            hasher.update(hash(&e.path())?);
        } else {
            hasher.update([0, 2]);
            hasher.update(Sha256::digest(fs::read(e.path())?));
        }
    }
    Ok(hasher.finalize().iter().map(|b| format!("{b:02x}")).collect())
}

// Inspect nested token trees as env! commonly occurs inside other macros.
// Do not copy arbitrary process variables into a generated BUILD file.
fn collect_env(tokens: proc_macro2::TokenStream, p: &Package, env: &mut BTreeMap<String, String>) -> Result<()> {
    use proc_macro2::TokenTree as T;
    use syn::ext::IdentExt;
    let tokens = tokens.into_iter().collect::<Vec<_>>();
    for (i, token) in tokens.iter().enumerate() {
        let T::Group(group) = token else { continue };
        if let [.., T::Ident(name), T::Punct(bang)] = &tokens[..i]
            && bang.as_char() == '!'
            && matches!(name.unraw().to_string().as_str(), "env" | "option_env")
        {
            let mut args = group.stream().into_iter();
            let key = args
                .next()
                .and_then(|t| syn::parse2::<syn::LitStr>(t.into()).ok())
                .with_context(|| format!("computed environment name in {name}! at line {}", name.span().start().line))?
                .value();
            ensure!(
                args.next().is_none_or(|t| matches!(t,T::Punct(c) if c.as_char()==',')),
                "computed environment name in {name}!"
            );
            if let std::collections::btree_map::Entry::Vacant(entry) = env.entry(key) {
                let key = entry.key();
                let value = p
                    .cargo_env
                    .get(key)
                    .with_context(|| format!("unresolved compile-time environment variable {key}"))?;
                entry.insert(value.clone());
            }
        }
        collect_env(group.stream(), p, env)?;
    }
    Ok(())
}

fn scan_env(
    src: &Path,
    p: &Package,
    mut unresolved: impl FnMut(&Path, anyhow::Error) -> Result<()>,
) -> Result<BTreeMap<String, String>> {
    let mut env = p.script.as_ref().map(|s| s.env.clone()).unwrap_or_default();
    let mut paths = vec![];
    crate::specialize::files(src, &mut paths)?;
    paths.sort();
    for path in paths {
        let text = fs::read_to_string(&path)?;
        if text.contains("env") {
            let tokens = text.parse().map_err(|_| anyhow::anyhow!("invalid source {}", path.display()))?;
            if let Err(reason) = collect_env(tokens, p, &mut env).with_context(|| {
                format!("checking environment in {}", path.strip_prefix(src).unwrap_or(&path).display())
            }) {
                unresolved(&path, reason)?;
            }
        }
    }
    Ok(env)
}

pub fn crate_env(src: &Path, p: &Package) -> Result<BTreeMap<String, String>> {
    scan_env(src, p, |_, e| Err(e))
}

// The filesystem scan also visits disabled modules. Do not give Rattle a
// value for an unresolved key, even when the host happens to define it.
// Omit the *file* from staging only if both ordinary and test rustc builds
// ignore it entirely. A divergent Rattle import must fail on the missing file.
fn stage_env(
    src: &Path,
    id: &str,
    p: &Package,
    resolver: &Resolver<'_>,
    changes: &mut Vec<serde_json::Value>,
) -> Result<BTreeMap<String, String>> {
    let mut blocked = vec![];
    let env = scan_env(src, p, |path, reason| {
        blocked.push((path.to_owned(), reason));
        Ok(())
    })?;
    if blocked.is_empty() {
        return Ok(env);
    }
    omit_unread(src, id, p, resolver, changes, "omit unread environment source", blocked)?;
    crate_env(src, p)
}

// An unparsed cfg attribute in a disabled platform module is just as
// unsafe to guess as an unknown environment variable. Any access to the
// file, even as bytes or by a test-only include, precludes this omission.
pub(crate) fn omit_unread(
    src: &Path,
    id: &str,
    p: &Package,
    resolver: &Resolver<'_>,
    changes: &mut Vec<serde_json::Value>,
    kind: &str,
    blocked: Vec<(std::path::PathBuf, anyhow::Error)>,
) -> Result<()> {
    let Some(first) = blocked.first() else { return Ok(()) };
    let inventory = || -> Result<_> { Ok((resolver.inputs(id, p, src, false)?, resolver.inputs(id, p, src, true)?)) };
    let before = inventory().with_context(|| format!("cannot establish inactive files: {:#}", first.1))?;
    let mut omit = vec![];
    for (file, reason) in blocked {
        let key = format!("{:?}", file.canonicalize()?);
        if before.0.contains(&key) || before.1.contains(&key) {
            return Err(reason);
        }
        omit.push(file);
    }
    for file in omit {
        changes.push(json!({"kind":kind, "file":file.strip_prefix(src)?,
            "sha256":crate::reports::digest(&file)?, "checked":["library","test"]}));
        fs::remove_file(file)?;
    }
    ensure!(before == inventory()?, "compiler inputs changed after omitting inactive files");
    Ok(())
}

pub fn generate(
    root: &Path,
    name: &str,
    p: &Package,
    labels: &BTreeMap<String, String>,
    resolver: &Resolver<'_>,
) -> Result<(String, Vec<serde_json::Value>)> {
    let mut notes = vec![];
    let generated = generate_with_contracts(root, name, p, labels, resolver, None, &mut notes)?;
    for note in notes {
        eprintln!("{name}: {note}");
    }
    Ok(generated)
}

pub fn generate_with_contracts(
    root: &Path,
    name: &str,
    p: &Package,
    labels: &BTreeMap<String, String>,
    resolver: &Resolver<'_>,
    contracts: Option<&crate::contracts::Bundle>,
    notes: &mut Vec<String>,
) -> Result<(String, Vec<serde_json::Value>)> {
    generate_checked(root, name, p, labels, resolver, Inputs { contracts, bindings: &BTreeMap::new() }, notes)
}

#[derive(Clone, Copy)]
pub(crate) struct Inputs<'a> {
    pub contracts: Option<&'a crate::contracts::Bundle>,
    pub bindings: &'a BTreeMap<String, crate::bindings::Projection>,
}

pub(crate) fn generate_checked(
    root: &Path,
    name: &str,
    p: &Package,
    labels: &BTreeMap<String, String>,
    resolver: &Resolver<'_>,
    inputs: Inputs<'_>,
    notes: &mut Vec<String>,
) -> Result<(String, Vec<serde_json::Value>)> {
    crate::resources::verify(p)?;
    // Every pass below sees the same immutable dependency map. Reject a
    // partial plan before a pass can index an absent library or test label.
    for dependency in p.deps.union(&p.test_deps) {
        ensure!(labels.contains_key(dependency), "missing translated dependency {dependency} for {name}");
    }
    let previous = notes.len();
    let outcome = generate_once(root, name, p, labels, resolver, inputs, notes);
    if let Err(error) = &outcome
        && !p.test
        && ((!p.dev_names.is_empty()
            && error.chain().any(|cause| crate::test_scope::needs_test_metadata(p, &cause.to_string()))
            && resolver.supply_tests(&ident(name), p)?)
            || (error.chain().any(|cause| cause.to_string().contains("error[E0425]: cannot find function"))
                && resolver.supply_feature_test(&ident(name), p)?))
    {
        // Start all passes over the untouched input. New metadata is
        // available to --test queries only, never to the selected library.
        resolver.check_lints(&ident(name), p, &p.src, true)?;
        notes.truncate(previous);
        let retry = generate_once(root, name, p, labels, resolver, inputs, notes)?;
        crate::resources::verify(p)?;
        return Ok(retry);
    }
    crate::resources::verify(p)?;
    outcome
}

pub(crate) fn prepare(src: &Path, id: &str, p: &Package, resolver: &Resolver<'_>) -> Result<Vec<serde_json::Value>> {
    copy(&p.src, src)?;
    let mut changes = crate::resources::stage(src, p, id, resolver)?;
    changes.extend(crate::script::stage(src, p, id, resolver)?);
    changes.extend(crate::script::preload::stage(src, id, p, resolver)?);
    changes.extend(crate::procedures::apply(src, id, p, resolver)?);
    changes.extend(crate::script::select::apply(src, id, p, resolver)?);
    changes.extend(crate::resources::modules::stage(src, id, p, resolver)?);
    changes.extend(attributes::apply(src, id, p, resolver)?);
    Ok(changes)
}

// A captured package can have no dispatch manifest yet provide macro-free
// Rust metadata to a consumer with one. Recreate that metadata from the
// original source. Generated Rattle files may contain application cuts.
pub(crate) fn replay_derives(name: &str, p: &Package, resolver: &Resolver<'_>) -> Result<()> {
    if resolver.macro_names(p)?.is_empty() {
        return Ok(());
    }
    crate::resources::verify(p)?;
    let stage = tempfile::tempdir()?;
    let id = ident(name);
    prepare(&stage.path().join("src"), &id, p, resolver)
        .with_context(|| format!("rebuilding macro-free reference metadata for {name}"))?;
    crate::resources::verify(p)
}

fn generate_once(
    root: &Path,
    name: &str,
    p: &Package,
    labels: &BTreeMap<String, String>,
    resolver: &Resolver<'_>,
    inputs: Inputs<'_>,
    notes: &mut Vec<String>,
) -> Result<(String, Vec<serde_json::Value>)> {
    let Inputs { contracts, bindings } = inputs;
    let id = ident(name);
    ensure!(
        id.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
            && id.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_'),
        "invalid identifier {id}"
    );
    let stage = tempfile::tempdir_in(root)?;
    let src = stage.path().join("src");
    let mut changes = prepare(&src, &id, p, resolver)?;
    changes.extend(crate::derived::apply(&src, &id, p, resolver)?);
    changes.extend(crate::specialize::apply(&src, &id, p, resolver)?);
    let input = if changes.is_empty() { &p.src } else { &src };
    let identities = crate::identity::imports(root, p, labels, resolver)?;
    changes.extend(crate::coerce::apply_with_notes(&src, input, &id, p, resolver, notes, &identities)?);
    changes.extend(crate::utf8::apply(&src, &id, p, resolver)?);
    let mut deps = vec!["//library/std".to_owned()];
    deps.extend(p.deps.difference(&p.test_deps).map(|d| labels[d].clone()));
    let mut test_deps = p.test_deps.iter().map(|d| labels[d].clone()).collect::<Vec<_>>();
    let debug = if p.profile["debug_assertions"] == false { "    debug_assertions = False,\n" } else { "" };
    let env = stage_env(&src, &id, p, resolver, &mut changes)?;
    changes.extend(crate::resources::tables::stage(&src, p, &id, resolver)?);
    if p.edition == "2015" {
        changes.extend(crate::test_paths::apply(&src, &id, p, resolver)?);
    }
    if let Some(edit) = crate::test_scope::checks::apply(&src, &id, p, resolver)? {
        changes.push(edit);
    }
    // Discovery only selects validators. Each still checks the staged
    // sources in both configurations before publishing any change.
    let mut records = resolver.discover(&id, p, &src)?;
    let named_views =
        records.lines().filter_map(|s| s.strip_prefix("named_view_candidate\t").map(str::to_owned)).collect::<Vec<_>>();
    if resolver.hosted.contains(name)
        && let Some((library, change)) = crate::process_inputs::apply(root, &src, &id, p, resolver, &records)?
    {
        ensure!(contracts.is_none(), "hosted input access overlaps a manual contract bundle");
        deps.push(library);
        changes.push(change);
        records = resolver.discover(&id, p, &src)?;
    }
    let kernel = crate::cpu::leaf::stage(&src, &id, p, resolver, &records)?;
    if kernel.is_some() {
        ensure!(
            contracts.is_none() && p.volatile.is_none() && !p.deps.iter().any(|d| bindings.contains_key(d)),
            "native module overlaps another foreign adaptation"
        );
        records = resolver.discover(&id, p, &src)?;
    }
    let cyclic = crate::cyclic::candidate(&records);
    if cyclic {
        changes.push(crate::cyclic::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if crate::owned_item::candidate(&records) {
        changes.push(crate::owned_item::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if crate::byte_steps::candidate(&records) {
        changes.push(crate::byte_steps::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if let Some(report) = crate::whole_receiver::apply(&src, &id, p, resolver, &records)? {
        changes.push(report);
        records = resolver.discover(&id, p, &src)?;
    }
    if let Some(report) = crate::whole_receiver::c_strings::apply(&src, &id, p, resolver, &records)? {
        changes.push(report);
        records = resolver.discover(&id, p, &src)?;
    }
    // Check the load against the original Rust dependencies. Forwarding
    // can later add target-only re-exports to this same crate.
    let pointer = if records.lines().any(|line| line.starts_with("pointer_read\t")) {
        ensure!(
            !p.deps.iter().any(|dep| bindings.contains_key(dep))
                && crate::script::archive::dependencies(p).is_empty()
                && !changes.iter().any(|e| e["witness"] == "NotGeneric")
                && contracts.is_none(),
            "foreign pointer overlaps a native binding, archive, contract or target-only type witness"
        );
        let (rules, dep, edit) = crate::foreign_pointer::stage(&src, &id, p, resolver)?;
        changes.push(edit);
        records = resolver.discover(&id, p, &src)?;
        Some((rules, dep))
    } else {
        None
    };
    if records.lines().any(|s| s.starts_with("closure_index\tinferred\t")) {
        changes.push(crate::closure_index::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if records.lines().any(|s| s.starts_with("query_ref\tclosure\tdirect\t")) {
        changes.push(crate::query_ref::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if records.lines().any(|s| s.starts_with("family_call\t"))
        && let Some(change) = crate::family::apply(&src, &id, p, resolver, &records)?
    {
        changes.push(change);
        records = resolver.discover(&id, p, &src)?;
    }
    if records.lines().any(|s| s.starts_with("slice_forward\t")) {
        changes.push(crate::slice_forward::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if crate::shared_array::candidate(&records) {
        changes.push(crate::shared_array::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if crate::shared_callback::candidate(&records) {
        changes.push(crate::shared_callback::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if records.lines().any(|s| s.starts_with("field_capture\t"))
        && let Some(change) = crate::closure_fields::apply(&src, &id, p, resolver, &records)?
    {
        changes.push(change);
        records = resolver.discover(&id, p, &src)?;
    }
    if let Some(change) = crate::linux::barrier::apply(&src, &id, p, resolver, &records)? {
        changes.push(change);
        records = resolver.discover(&id, p, &src)?;
    }
    if let Some(change) = crate::integer_defaults::apply(&src, &id, p, resolver, &records)? {
        changes.push(change);
        records = resolver.discover(&id, p, &src)?;
    }
    if crate::callback_debug::enums::candidate(&records) {
        changes.push(crate::callback_debug::enums::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if crate::callback_debug::candidate(&records) {
        changes.push(crate::callback_debug::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if crate::projection::candidate(&records) {
        changes.push(crate::projection::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if crate::unix_string::candidate(&records) {
        changes.push(crate::unix_string::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if records.lines().any(|s| s == "local_impl_candidate") {
        changes.extend(crate::local_impl::apply(&src, &id, p, resolver)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if records.lines().any(|s| s == "vec_mut_candidate") {
        changes.push(crate::vec_mut::apply(&src, &id, p, resolver)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if let Some(change) = crate::slice_owner::apply(&src, &id, p, resolver, &records)? {
        changes.push(change);
        records = resolver.discover(&id, p, &src)?;
    }
    if let Some(change) = crate::borrowed::apply(&src, &id, p, resolver, &records)? {
        changes.push(change);
        records = resolver.discover(&id, p, &src)?;
    }
    let system = crate::system::candidate(&src, &records)?;
    let slice_bounds = records.lines().any(|line| line.starts_with("slice_index\t"));
    if p.edition == "2015"
        && records.lines().any(|line| line.starts_with("local_type_alias\t"))
        && let Some(edit) = crate::test_paths::aliases::apply(&src, &id, p, resolver, &records)?
    {
        changes.push(edit);
        records = resolver.discover(&id, p, &src)?;
    }
    if crate::fn_storage::erased::candidate(&records) {
        changes.push(crate::fn_storage::erased::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if crate::fn_storage::c_address::candidate(&records) {
        changes.push(crate::fn_storage::c_address::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if crate::fn_storage::candidate(&records) {
        changes.push(crate::fn_storage::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if crate::opaque::candidate(&records) {
        changes.push(crate::opaque::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if crate::opaque::conversions::candidate(&records) {
        changes.push(crate::opaque::conversions::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if crate::enum_views::candidate(&records) {
        changes.push(crate::enum_views::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if crate::owned_variant::candidate(&records) {
        changes.push(crate::owned_variant::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if crate::promoted::candidate(&records) {
        changes.push(crate::promoted::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if crate::standard::path::candidate(&records) {
        changes.push(crate::standard::path::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if crate::standard::candidate(&records) {
        changes.push(crate::standard::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if records.lines().any(|line| line.starts_with("scaled_constant\t")) {
        changes.push(crate::scale::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if records.lines().any(|line| line.starts_with("slice_adapter\t"))
        && let Some(edit) = crate::byte_view::apply(&src, &id, p, resolver, &records)?
    {
        changes.push(edit);
        records = resolver.discover(&id, p, &src)?;
    }
    if records.lines().any(|line| line.starts_with("borrow_input\t"))
        && let Some(edit) = crate::borrow_input::apply(&src, &id, p, resolver, &records, &changes)?
    {
        changes.push(edit);
        records = resolver.discover(&id, p, &src)?;
    }
    if records.lines().any(|line| line.starts_with("overlap_root\t")) {
        changes.push(crate::overlap::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if records.lines().any(|line| line.starts_with("slice_parameter\t")) {
        changes.push(crate::slice_params::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    // Validate the layout rewrite after making raw slice borrows
    // explicit. The recheck keeps the source crate's full lint policy.
    if let Some(change) = crate::layout_queries::apply(&src, &id, p, resolver, &records)? {
        changes.push(change);
        records = resolver.discover(&id, p, &src)?;
    }
    if records.lines().any(|s| s.starts_with("once_comparison\t")) {
        changes.push(crate::once_eq::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if crate::bounds::candidate(&records) {
        changes.push(crate::bounds::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if crate::bounds::calls::candidate(&records) {
        changes.push(crate::bounds::calls::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if crate::bounds::pair::candidate(&records) {
        changes.push(crate::bounds::pair::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if records.lines().any(|s| s.starts_with("implied_outlives\t")) {
        changes.push(crate::bounds::outlives::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if records.lines().any(|row| row.starts_with("os_collect\tstandard\t")) {
        changes.push(crate::bulk::collect::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if crate::bulk::candidate(&records) {
        changes.push(crate::bulk::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if crate::predicate::candidate(&records) {
        changes.push(crate::predicate::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if records.lines().any(|s| s.starts_with("slice_reborrow\t")) {
        changes.push(crate::slice_receiver::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if records.lines().any(|r| r.starts_with("receiver_default\t")) {
        changes.push(crate::defaults::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
        ensure!(!records.lines().any(|r| r.starts_with("receiver_default\t")), "unresolved slice or str defaults");
    }
    if records.lines().any(|r| r.starts_with("destroy_slice\t")) {
        changes.push(crate::drop_slices::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if let Some(change) = crate::compat_returns::apply(&src, &id, p, resolver, &records)? {
        changes.push(change);
        records = resolver.discover(&id, p, &src)?;
    }
    if crate::initialized::methods::candidate(&records) {
        let (dep, report) = crate::initialized::methods::apply(root, &src, &id, p, resolver)?;
        deps.push(dep);
        changes.push(report);
        records = resolver.discover(&id, p, &src)?;
    }
    if crate::path_prefix::candidate(&records) {
        let (dep, report) = crate::path_prefix::apply(root, &src, &id, p, resolver, &records)?;
        deps.push(dep);
        changes.push(report);
        records = resolver.discover(&id, p, &src)?;
    }
    if crate::byte_store::candidate(&records) {
        let (dep, report) = crate::byte_store::apply(root, &src, &id, p, resolver, &records)?;
        deps.push(dep);
        changes.push(report);
        records = resolver.discover(&id, p, &src)?;
    }
    if crate::rename::candidate(&records) {
        let (dep, report) = crate::rename::apply(root, &src, &id, p, resolver, &records)?;
        deps.push(dep);
        changes.push(report);
        records = resolver.discover(&id, p, &src)?;
    }
    if crate::errno::candidate(&records) {
        let (dep, report) = crate::errno::apply(root, &src, &id, p, resolver, &records)?;
        deps.push(dep);
        changes.push(report);
        records = resolver.discover(&id, p, &src)?;
    }
    if records.lines().any(|line| line.starts_with("boxed_call\t") || line.starts_with("boxed_source\t")) {
        changes.push(crate::box_slice::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if records.lines().any(|line| line.starts_with("slice_view\toriginal\t")) {
        changes.push(crate::initialized::views::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if records.lines().any(|line| line.starts_with("write_copy\toriginal\t")) {
        changes.push(crate::initialized::write::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if records.lines().any(|line| line.starts_with("initialized_slice\t")) {
        changes.push(crate::initialized::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if records.lines().any(|line| line.starts_with("vec_pointer\t")) {
        changes.push(crate::vec_pointer::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
    }
    if records.lines().any(|line| line.starts_with("slice_call\t"))
        && let Some(edit) = crate::slice_calls::apply(&src, &id, p, resolver, &records)?
    {
        changes.push(edit);
        records = resolver.discover(&id, p, &src)?;
    }
    if let Some(edit) = crate::slice_calls::exports::apply(&src, &id, p, resolver, &records)? {
        changes.push(edit);
        records = resolver.discover(&id, p, &src)?;
    }
    if crate::buffers::candidate(&records) {
        let (dep, report) = crate::buffers::apply(root, &src, &id, p, resolver, &records)?;
        deps.push(dep);
        changes.push(report);
        records = resolver.discover(&id, p, &src)?;
    }
    if crate::slice_ptr::candidate(&records) {
        let (dep, report) = crate::slice_ptr::apply(root, &src, &id, p, resolver, &records)?;
        deps.push(dep);
        changes.push(report);
        records = resolver.discover(&id, p, &src)?;
    }
    if crate::join::candidate(&records) {
        let (dep, report) = crate::join::apply(root, &src, &id, p, resolver, &records)?;
        deps.push(dep);
        changes.push(report);
        records = resolver.discover(&id, p, &src)?;
    }
    if records.lines().any(|line| line.starts_with("slice_layout\t")) {
        changes.push(crate::slice_layout::apply(&src, &id, p, resolver, &records)?);
        records = resolver.discover(&id, p, &src)?;
        ensure!(!records.lines().any(|l| l.starts_with("slice_layout\t")), "remaining unsized layout query");
    }
    if records.lines().any(|line| line.starts_with("typed_static\t")) {
        let other = resolver.storage(&id, p, &src, !p.test)?;
        let before = changes.len();
        changes.extend(crate::storage::rewrite(&src, &format!("{records}\n{other}"))?);
        ensure!(changes.len() > before, "missing typed storage edits");
        for test in [false, true] {
            resolver.check_lints(&id, p, &src, test)?;
        }
        records = resolver.discover(&id, p, &src)?;
        ensure!(!records.lines().any(|l| l.starts_with("typed_static\t")), "remaining initialized static");
    }
    if records.lines().any(|line| line.starts_with("mutable_static\t")) {
        let (other, scope) =
            crate::test_scope::TestScope::inspect(&id, p, resolver, || resolver.storage(&id, p, &src, !p.test))?;
        let mut edits = crate::mutable::rewrite(&src, &records, other.as_deref())?;
        if !scope.missing.is_empty() {
            for edit in &mut edits {
                edit["missing_test_dependencies"] = json!(scope.missing);
                edit["limit"] = json!("Only the selected library graph was compiled. Checked all source occurrences.");
            }
        }
        changes.extend(edits);
        resolver.check_lints(&id, p, &src, false)?;
        scope.recheck(p, resolver.check_lints(&id, p, &src, true))?;
        records = resolver.discover(&id, p, &src)?;
        ensure!(!records.lines().any(|l| l.starts_with("mutable_static\t")), "remaining mutable static");
    }
    if records.lines().any(|line| line.starts_with("checked_layout\t")) {
        let other = resolver.storage(&id, p, &src, !p.test)?;
        changes.extend(crate::layout::rewrite(&src, &records, &other)?);
        for test in [false, true] {
            resolver.check_lints(&id, p, &src, test)?;
        }
        records = resolver.discover(&id, p, &src)?;
        ensure!(!records.lines().any(|l| l.starts_with("checked_layout\t")), "remaining allocation layout");
    }
    let descriptors = if crate::raw_fd::candidate(&records) {
        let index = changes.len();
        let (edit, verified) = crate::raw_fd::apply(&src, &id, p, resolver)?;
        changes.push(edit);
        records = resolver.discover(&id, p, &src)?;
        Some((index, verified))
    } else {
        None
    };
    if let Some(change) = crate::ref_flow::apply(root, &src, &id, p, labels, resolver)? {
        changes.push(change);
        records = resolver.discover(&id, p, &src)?;
    }
    if crate::abort_joins::candidate(&records) {
        changes.push(crate::abort_joins::apply(&src, &id, p, resolver)?);
        records = resolver.discover(&id, p, &src)?;
    }
    let references = crate::ref_delegates::prepare(&src, &id, p, resolver, &records)?;
    let rows: Vec<_> = records.lines().map(|s| s.split('\t').collect::<Vec<_>>()).collect();
    let used = |kind: &str, owner: &str| rows.iter().any(|row| row.starts_with(&[kind, owner]));
    let views = |kind: &str| {
        rows.iter()
            .any(|row| matches!(row.as_slice(),["raw_decl",owner,k,"false",..] if *k==kind && used("raw_use",owner)))
    };
    let tables = rows.iter().any(|row| matches!(row.as_slice(),["cb_table",owner,"false"] if used("cb_new",owner)));
    if rows.iter().any(|row| row.starts_with(&["move_bits", "union"])) {
        changes.push(crate::union_moves::apply(&src, &id, p, resolver)?);
    }
    let raw =
        if views("shared") && views("unique") { Some(crate::raw_views::stage(&src, &id, p, resolver)?) } else { None };
    let callbacks = if tables { Some(crate::callbacks::stage(&src, &id, p, resolver)?) } else { None };
    let typed = contracts.map(|bundle| resolver.inspect(&id, p, &src).map(|facts| (bundle, facts))).transpose()?;
    changes.extend(crate::dyn_views::as_refs(&src, &id, p, resolver, &records)?);
    // Each pass publishes this count only after comparing its before
    // and after rustc inventories. A fixed-width doc relocation and a
    // single-line table ending its line, or blanked ASCII source
    // with identical whitespace preserves the line and
    // column of every executable token. An include that can change any
    // of those locations must still pass the final source check.
    let locations_checked = changes.iter().all(|edit| {
        edit["tracked_references"].is_u64()
            || (edit["rule"] == "relocate-input" && edit["fixed_width_doc"] == true)
            || (matches!(
                edit["rule"].as_str(),
                Some(
                    "include literal table"
                        | "include constant aliases"
                        | "inactive table include"
                        | "checked crate attributes"
                )
            ) && edit["retained_coordinates"] == true)
    });
    let mut checked_steps = changes.len();
    let keys = crate::slice_calls::imports::prepare(root, &src, p, labels, resolver, &records)?;
    let forwarded = crate::forward::apply(root, &src, &id, p, labels, resolver, &records)?;
    if let Some(keys) = keys {
        let dispatch = forwarded.as_ref().context("missing method metadata for key calls")?;
        ensure!(
            raw.is_none() && callbacks.is_none() && contracts.is_none() && dispatch.report["native"].is_null(),
            "text key calls overlap a native overlay"
        );
        changes.push(keys.apply(&src, &id, p, resolver, dispatch)?);
    }
    if let Some(label) = crate::forward::dependency(root, stage.path())? {
        deps.push(label);
    }
    ensure!(
        forwarded.is_none() || (raw.is_none() && callbacks.is_none() && contracts.is_none()),
        "method forwarding overlaps a native overlay or a manual contract"
    );
    let forwarding_only = forwarded.is_some() && locations_checked;
    // Other passes may have shifted a call. Always refresh resolved source
    // positions when there is a declaration or incoming selector metadata.
    let selector = crate::boolean::candidate(&records)
        || p.deps.iter().any(|dep| root.join(labels[dep].trim_start_matches("//")).join("boolean.json").is_file());
    let selected = if selector {
        ensure!(
            raw.is_none()
                && callbacks.is_none()
                && contracts.is_none()
                && forwarded.as_ref().is_none_or(|f| f.report["native"].is_null()),
            "boolean selections overlap a native overlay"
        );
        crate::boolean::apply(root, &src, &id, p, labels, resolver, forwarded.as_ref())?
    } else {
        None
    };
    if crate::scalar_values::candidate(&records)
        || p.deps
            .iter()
            .any(|dep| root.join(labels[dep].trim_start_matches("//")).join(crate::scalar_values::MANIFEST).is_file())
    {
        ensure!(
            raw.is_none()
                && callbacks.is_none()
                && contracts.is_none()
                && forwarded.as_ref().is_none_or(|f| f.report["native"].is_null()),
            "calculated integers overlap a native overlay"
        );
        changes.push(crate::scalar_values::apply(root, &src, &id, p, labels, resolver, forwarded.as_ref())?);
    }
    if crate::array_projection::candidate(&records)
        || p.deps.iter().any(|dep| {
            root.join(labels[dep].trim_start_matches("//")).join(crate::array_projection::MANIFEST).is_file()
        })
    {
        ensure!(
            raw.is_none()
                && callbacks.is_none()
                && contracts.is_none()
                && forwarded.as_ref().is_none_or(|f| f.report["native"].is_null()),
            "array projection overlaps a native overlay"
        );
        changes.push(crate::array_projection::apply(&src, &id, p, resolver, forwarded.as_ref())?);
    }
    // A partial provider can contain packed records requested only by
    // a different consumer. Consult this consumer's verified inventory.
    let packed_deps =
        p.deps.iter().filter(|d| bindings.get(*d).is_none_or(|b| b.packed.contains(name))).map(|d| labels[d].as_str());
    if crate::packed::candidate(root, packed_deps, &records)? {
        ensure!(
            raw.is_none()
                && callbacks.is_none()
                && contracts.is_none()
                && forwarded.as_ref().is_none_or(|f| f.report["native"].is_null()),
            "packed representation overlaps a native overlay"
        );
        changes.push(crate::packed::apply(root, &src, &id, p, labels, resolver, forwarded.as_ref())?);
    }
    let slice_output = crate::slice_output::candidate(root, p, labels, &records)?;
    let range_index = crate::range_index::candidate(&records);
    let word_cursors = crate::word_cursor::apply(&src, &id, p, resolver, &records)?;
    if word_cursors.is_some() {
        records = resolver.discover(&id, p, &src)?;
    }
    let mut machine = crate::byte_machine::check(&src, &id, p, resolver, &records)?;
    if let Some(plan) = &mut machine
        && let Some(edit) = plan.stage_borrowed(&src, &id, p, resolver)?
    {
        changes.push(edit);
    }
    let mut pending_accessors = None;
    if slice_output {
        ensure!(
            raw.is_none()
                && callbacks.is_none()
                && contracts.is_none()
                && forwarded.as_ref().is_none_or(|f| f.report["native"].is_null()),
            "slice indexing overlaps a native overlay"
        );
        let (edit, verified) = crate::slice_output::apply(root, &src, &id, p, labels, resolver, forwarded.as_ref())?;
        pending_accessors = Some((changes.len(), verified));
        changes.push(edit);
    }
    if crate::precedence::candidate(&records) {
        ensure!(
            raw.is_none()
                && callbacks.is_none()
                && contracts.is_none()
                && forwarded.as_ref().is_none_or(|f| f.report["native"].is_null()),
            "trait resolution overlaps a native overlay"
        );
        changes.push(crate::precedence::apply(&src, &id, p, resolver)?);
    }
    if crate::projection::cycle::candidate(&records) {
        // Resolve the final Rust declarations against every earlier
        // checked layer. A record rewrite can change impl headers.
        let edit = crate::projection::cycle::apply(&src, &id, p, resolver, forwarded.as_ref())?;
        // The record pass runs late to see the final impl headers.
        // It checks source positions and actual file reads in both
        // builds. Extend a continuous audit only across this step.
        if checked_steps == changes.len()
            && selected.is_none()
            && edit["tracked_references"].is_u64()
            && edit["unread_sources"].is_array()
        {
            checked_steps += 1;
        }
        changes.push(edit);
    }
    if let Some(edit) = crate::slice_owner::exported::overlay::apply(
        (root, labels),
        &src,
        &id,
        p,
        resolver,
        (forwarded.as_ref(), pending_accessors.as_ref().map(|(_, v)| v)),
        &changes,
    )? {
        changes.push(edit);
    }
    // Element accessors are complete Rust rewrites. Capture the range
    // module's final positions only after their caller edits have landed.
    let selectors = if range_index {
        ensure!(
            pending_accessors.as_ref().is_none_or(|(_, v)| v.element_only())
                && !slice_bounds
                && raw.is_none()
                && callbacks.is_none()
                && contracts.is_none()
                && forwarded.as_ref().is_none_or(|f| f.report["native"].is_null())
                && crate::script::archive::dependencies(p).is_empty(),
            "range selector overlaps another target-only adaptation"
        );
        Some(crate::range_index::check(&src, &id, p, resolver)?)
    } else {
        None
    };
    let vectors = records.lines().any(|r| r.starts_with("vector_import\t"));
    let cpu = crate::cpu::candidate(&records);
    let linux = crate::linux::candidate(&records);
    let command = crate::command::candidate(&records);
    let owner = crate::cow_owner::candidate(&records);
    let deref = crate::dyn_views::candidate(&records);
    let pointer_overlay = raw.is_some() || callbacks.is_some();
    let result_adapters = if pointer_overlay {
        crate::command::provider::Checked::capture(&src, &id, p, resolver, &records)?
    } else {
        Default::default()
    };
    if owner || deref {
        ensure!(
            (!pointer_overlay || (deref && !p.deps.iter().any(|dep| bindings.contains_key(dep))))
                && contracts.is_none()
                && selectors.is_none()
                && !slice_bounds
                && !slice_output
                && !vectors
                && !cpu
                && !linux
                && !command
                && !system
                && !crate::fn_address::candidate(&records)
                && p.volatile.is_none()
                && forwarded.as_ref().is_none_or(|f| f.report["native"].is_null())
                && crate::script::archive::dependencies(p).is_empty()
                && !(owner && deref),
            "borrowed representation overlaps another target-only adaptation"
        );
    }
    if vectors || system || cpu || linux || command {
        ensure!(!(vectors && system), "combined SIMD and System imports need joint facade validation");
        ensure!(
            raw.is_none()
                && callbacks.is_none()
                && contracts.is_none()
                && (!slice_bounds || slice_output)
                && forwarded.as_ref().is_none_or(|f| f.report["native"].is_null())
                && crate::script::archive::dependencies(p).is_empty(),
            "standard library imports overlap target-only source or a native archive"
        );
    }
    changes.extend(forwarded.as_ref().map(|edit| edit.report.clone()));
    changes.extend(selected);
    // Validate against the staged Rust before publishing either .rt
    // overlay. Its callback stubs can have a wider representation. Keep
    // the actual Cargo input for the reference, never those stubs.
    if deref && pointer_overlay {
        changes.extend(crate::dyn_views::dereferences(&src, &id, p, resolver, &p.src)?);
    }
    if let Some(pass) = callbacks {
        changes.extend(pass.publish(&src, &id)?);
    }
    if changes.iter().any(|c| match c["rule"].as_str() {
        Some("relocate-input") => c["fixed_width_doc"] != true,
        Some(
            "include literal table"
            | "include constant aliases"
            | "inactive table include"
            | "checked crate attributes",
        ) => c["retained_coordinates"] != true,
        Some(
            "host derive import"
            | "slice layout"
            | "boxed slice ownership"
            | "private byte view"
            | "private mutable vector bounds"
            | "mutable vector pointer forwarding"
            | "byte joins"
            | "slice conversions"
            | "initialized slice view",
        ) => c["fixed_width"] != true,
        _ => true,
    }) || contracts.is_some()
        || raw.is_some()
    {
        // Forwarding (including a subsequent selector pass) has checked
        // each pair of consecutive rustc location inventories.
        // The slice pass checks for source observation before synthesizing
        // the inherited #[track_caller] on the now-inherent methods.
        if !(slice_output
            || forwarding_only
            || (locations_checked && changes.len() == checked_steps && raw.is_none() && contracts.is_none()))
        {
            crate::script::check_staged_locations(&src, &id, p, resolver).with_context(|| {
                let rules = changes
                    .iter()
                    .map(|v| v["rule"].as_str().or_else(|| v["kind"].as_str()).unwrap_or("?"))
                    .collect::<Vec<_>>();
                format!("checking source positions after {}", rules.join(", "))
            })?;
        }
    }
    // The final MIR comparison uses a restricted re-export crate. Import
    // rewrites preserve other tokens' line and column. Moving legacy SIMD controls also requires
    // a location audit. Earlier checks see the original core bindings.
    if command {
        let (dep, change) = crate::command::apply(root, &src, &id, p, labels, resolver)?;
        deps.push(dep);
        changes.push(change);
    }
    if linux {
        let (dep, change) = crate::linux::apply(root, &src, &id, p, resolver)?;
        deps.push(dep);
        changes.push(change);
    }
    if let Some(projection) = &p.volatile {
        let (dep, change) = projection.apply(root, &src, &id, p, resolver)?;
        deps.extend(dep);
        changes.push(change);
    }
    if cpu {
        let (dep, change) = crate::cpu::apply(root, &src, &id, p, resolver)?;
        deps.extend(dep);
        changes.push(change);
    }
    if vectors {
        let (dep, change) = crate::vectors::apply(root, &src, &id, p, resolver)?;
        deps.push(dep);
        changes.push(change);
    }
    if system {
        let (dep, change) = crate::system::apply(root, &src, &id, p, resolver)?;
        deps.push(dep);
        changes.push(change);
    }
    if let Some((index, verified)) = pending_accessors {
        crate::slice_output::finish(&src, verified, &mut changes[index])?;
    }
    if let Some(pass) = raw {
        changes.push(pass.publish(&src, &id, &env)?);
    }
    if changes.iter().any(|change| change["rule"] == "slice_start") {
        changes.push(crate::slice_start::publish(&src, &id)?);
    }
    if crate::fn_address::candidate(&records) {
        ensure!(
            !slice_bounds
                && contracts.is_none()
                && !vectors
                && !cpu
                && !linux
                && !command
                && !system
                && crate::script::archive::dependencies(p).is_empty(),
            "function address overlaps target-only source"
        );
        changes.push(crate::fn_address::apply(&src, &id, p, resolver)?);
    }
    if slice_bounds && !slice_output {
        // Rattle spells the subject and output of SliceIndex as references.
        // All checks involving Rust metadata, including combined overlays,
        // must see the Rust spelling. Leave the bodies untouched.
        ensure!(
            typed.is_none() && crate::script::archive::dependencies(p).is_empty(),
            "borrowed slice bound overlaps a contract or native archive"
        );
        changes.push(crate::slice_index::apply(&src, &id, p, resolver)?);
    }
    if let Some((bundle, typed)) = typed {
        ensure!(bundle.package() == name, "wrong contract bundle for {name}");
        changes.push(bundle.apply(stage.path(), &p.src, &env, &typed)?);
    }
    let mut calls = None;
    for provider in &p.deps {
        if let Some(binding) = bindings.get(provider) {
            ensure!(labels.get(provider) == Some(&binding.label), "changed C declaration dependency");
            let check = crate::resolve::CallCheck { resolver, name, package: p, provider, source: &src };
            if let Some(change) = binding.specialize_client(&check, forwarded.as_ref(), Some((root, labels)))? {
                ensure!(
                    calls.is_none() && contracts.is_none() && crate::script::archive::dependencies(p).is_empty(),
                    "variadic specialization overlaps another provider, a contract or a native archive"
                );
                calls = Some(changes.len());
                crate::save_json(&stage.path().join(crate::bindings::CALLS), &change)?;
                changes.push(change);
            }
        }
    }
    if deref && !pointer_overlay {
        ensure!(calls.is_none(), "dereference overlaps a specialized binding");
        changes.extend(crate::dyn_views::dereferences(&src, &id, p, resolver, &src)?);
    }
    if let Some(change) = resolver.check_view_client(root, stage.path(), name, p, labels)? {
        changes.push(change);
    }
    if !named_views.is_empty() {
        ensure!(
            named_views.len() == 1
                && changes.iter().all(|c| c["rule"] == "relocate-input")
                && contracts.is_none()
                && kernel.is_none()
                && calls.is_none(),
            "a named slice view requires an independent projection"
        );
        changes.push(crate::named_view::apply(&src, name, p, resolver, &named_views[0])?);
    }
    if let Some(mut tests) = resolver.test_evidence(p)? {
        if !p.test && test_deps.is_empty() {
            let imports = resolver.translated_tests(p, root, labels)?;
            if !imports.is_empty() {
                test_deps.extend(imports.values().cloned());
                tests["rattle_test_dependencies"] = json!(imports);
            }
        }
        if let Some(gate) = tests.get("supplemental_feature") {
            resolver.check_selected_test_failure(&id, p, &src)?;
            notes.push(format!("the selected upstream unit tests remain blocked by {}. Additional compiler checks used the locked test graph with {}. Release features are unchanged.",
                gate["diagnostic"]["code"],gate["feature"]));
        }
        let mut recorded = false;
        for edit in &mut changes {
            if matches!(
                edit["rule"].as_str(),
                Some(
                    "raw static storage"
                        | "resolved method forwarding"
                        | "slice and str defaults"
                        | "slice destruction"
                        | "explicit trait bounds"
                        | "OnceLock equality"
                )
            ) {
                edit["test_graph"] = tests.clone();
                recorded = true;
            }
        }
        if !recorded {
            changes.push(json!({"rule":"locked test metadata","classification":"evidence","test_graph":tests}));
        }
    }
    if let Some(plan) = selectors {
        changes.push(plan.finish(&src)?);
    }
    if owner {
        ensure!(calls.is_none(), "owned delegation overlaps a specialized binding");
        changes.push(crate::cow_owner::apply(&src, &id, p, resolver)?);
    }
    if let Some(plan) = references {
        let edit = plan.finish()?;
        crate::save_json(
            &stage.path().join(crate::ref_delegates::MANIFEST),
            &json!({"unit":id,"package_id":p.package_id,"features":p.features,"delegates":edit["implementations"]}),
        )?;
        changes.push(edit);
    }
    if !p.aliases.is_empty() {
        ensure!(calls.is_none() && contracts.is_none(), "alias overlaps a checked call manifest or contract");
        changes.push(crate::aliases::apply(&src, &id, p, resolver)?);
    }
    let (rust_load, rust_rules, rust_deps) = if let Some(kernel) = kernel {
        let (rules, host_deps, change) = kernel.publish(&src, &id, p, resolver)?;
        if let Some(key) = change["host"]["dependency"]["package"].as_str() {
            let label = labels.get(key).context("missing native-only dependency label")?;
            ensure!(deps.iter().filter(|s| *s == label).count() == 1, "ambiguous native-only dependency");
            deps.retain(|s| s != label);
        }
        changes.push(change);
        ("load(\"@rules_rust//rust:defs.bzl\", \"rust_library\")\n", rules, host_deps)
    } else {
        ("", String::new(), String::new())
    };
    crate::identity::finalize(&src, &id, p, &changes)?;
    changes.extend(result_adapters.finish(&src)?);
    if let Some((index, verified)) = descriptors {
        changes[index]["projected_constants"] = json!(verified.recheck(&src, &id, p, resolver)?);
    }
    if let Some(plan) = machine {
        let (report, operations) = plan.publish(root, &src, &id, &env)?;
        deps.extend(operations);
        changes.push(report);
    }
    if let Some(plan) = word_cursors {
        changes.push(plan.publish(&src, &id)?);
    }
    crate::contracts::index(stage.path(), &id)?;
    let check = if p.test || !test_deps.is_empty() || stage.path().join("dispatch.json").is_file() {
        r#"rattle_test(name = "check", crate = ":{id}")"#.replace("{id}", &id)
    } else {
        String::new()
    };
    let (native, mut foreign) = match pointer {
        Some(parts) => parts,
        None => (
            crate::script::archive::stage(stage.path(), p, &id, resolver, &mut changes)?,
            crate::script::archive::dependencies(p),
        ),
    };
    // Rattle needs the C adapter for calls through function pointers,
    // including callbacks received by a generic or local API.
    let indirect = crate::fn_storage::c_address::indirect(&records)?;
    if foreign.is_empty()
        && (indirect.is_some() || p.deps.iter().any(|d| bindings.get(d).is_some_and(|b| b.indirect.contains(name))))
    {
        foreign = "    cc_deps = [],\n".to_owned();
    }
    changes.extend(indirect);
    let retain = if crate::script::archive::retained(p) {
        "load(\"@rules_cc//cc:cc_library.bzl\", \"cc_library\")\n"
    } else {
        ""
    };
    let import = if native.is_empty() { "" } else { "load(\"@rules_cc//cc:cc_import.bzl\", \"cc_import\")\n" };
    let build = format!(
        r#"# Generated by bald-rattle. Edit the Cargo source instead.
load("//bazel:rules.bzl", "rattle_library", "rattle_test")
{import}{retain}{rust_load}package(default_visibility = ["//visibility:public"])
{native}{rust_rules}rattle_library(
    name = "{id}",
    crate_edition = "{}",
    crate_features = {},
{}{debug}{foreign}{rust_deps}    const_eval = True,
    deps = {},
    test_deps = {},
)
{check}
"#,
        p.edition,
        json!(p.features),
        if env.is_empty() { String::new() } else { format!("    crate_env = {},\n", json!(env)) },
        json!(deps),
        json!(test_deps)
    );
    fs::write(stage.path().join("BUILD.bazel"), build)?;
    if cyclic {
        crate::cyclic::check_helper(&src, &changes)?;
    }
    publish_consumer(root, &id, stage, changes, calls)
}

pub(crate) fn publish_consumer(
    root: &Path,
    id: &str,
    stage: tempfile::TempDir,
    mut changes: Vec<serde_json::Value>,
    calls: Option<usize>,
) -> Result<(String, Vec<serde_json::Value>)> {
    if let Some(index) = calls {
        ensure!(
            changes[index]["output_sha256"] == hash(&stage.path().join("src"))?,
            "source changed after checking C calls"
        );
    }
    let label = publish(root, id, stage)?;
    if let Some(index) = calls {
        // The package digest includes its call record. Keep the final
        // label in the translation plan to avoid a circular digest.
        changes[index]["consumer_label"] = json!(label);
    }
    Ok((label, changes))
}

pub fn publish(root: &Path, id: &str, stage: tempfile::TempDir) -> Result<String> {
    let digest = hash(stage.path())?;
    let rel = format!("bald_translated/{digest}/{id}");
    let dest = root.join(&rel);
    fs::create_dir_all(dest.parent().unwrap())?;
    if dest.exists() {
        ensure!(hash(&dest)? == digest, "generated package modified: {}", dest.display());
    } else {
        fs::rename(stage.path(), dest)?;
    }
    Ok(format!("//{rel}"))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn environment_names_are_parsed_before_publication() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let file = tmp.path().join("lib.rs");
        let pkg = Package {
            cargo_env: BTreeMap::from([
                ("CARGO_PKG_VERSION".into(), "1".into()),
                ("CARGO_MANIFEST_DIR".into(), "private".into()),
            ]),
            ..Default::default()
        };
        fs::write(
            &file,
            r#"// env!("CARGO_MANIFEST_DIR")
const V:&str=concat!("v",env!("CARGO_PKG_\x56ERSION","missing"));"#,
        )?;
        assert_eq!(crate_env(tmp.path(), &pkg)?, BTreeMap::from([("CARGO_PKG_VERSION".into(), "1".into())]));
        for call in
            [r#"env!(concat!("CARGO_", "PKG_VERSION"))"#, r#"option_env!(name!())"#, r#"other!(core::env!($k))"#]
        {
            fs::write(&file, call)?;
            assert!(format!("{:#}", crate_env(tmp.path(), &pkg).unwrap_err()).contains("computed environment name"));
        }
        fs::write(&file, r#"option_env!("UNDECLARED")"#)?;
        assert!(format!("{:#}", crate_env(tmp.path(), &pkg).unwrap_err()).contains("unresolved compile-time"));
        Ok(())
    }

    #[test]
    fn only_unread_files_can_omit_environment_keys() -> Result<()> {
        let root = tempfile::tempdir()?;
        let src = root.path().join("source");
        fs::create_dir(&src)?;
        let file = src.join("optional.rs");
        fs::write(
            &file,
            r#"
            pub const V: &str = env!("CARGO_PKG_VERSION");
            pub const EXTRA: Option<&str> = option_env!("UNDECLARED");
        "#,
        )?;
        let pkg = Package {
            src,
            edition: "2024".into(),
            cargo_env: BTreeMap::from([("CARGO_PKG_VERSION".into(), "1".into())]),
            ..Default::default()
        };
        let g = BTreeMap::new();
        let resolver = Resolver::new(&g)?;
        let run = |input: &str| {
            fs::write(pkg.src.join("lib.rs"), input)?;
            generate(root.path(), "sample", &pkg, &BTreeMap::new(), &resolver)
        };
        let (label, edits) = run("#[cfg(any())] mod optional;")?;
        assert_eq!(edits.len(), 1);
        assert_eq!(edits[0]["file"], "optional.rs");
        assert_eq!(edits[0]["sha256"], crate::reports::digest(&file)?);
        let generated = root.path().join(label.trim_start_matches("//"));
        assert!(!generated.join("src/optional.rs").exists());
        assert!(!fs::read_to_string(generated.join("BUILD.bazel"))?.contains("crate_env"));
        assert!(file.exists());
        for source in [
            "mod optional;",
            "#[cfg(test)] mod optional;",
            "#[cfg(not(test))] mod optional;",
            r#"pub static S:&str=include_str!("optional.rs");"#,
            r#"pub static B:&[u8]=include_bytes!(concat!("op","tional.rs"));"#,
            r#"include!("optional.rs");"#,
            r#"#[path="./optional.rs"] mod renamed;"#,
            r#"macro_rules! m { () => { mod optional; } } m!();"#,
        ] {
            let why = format!("{:#}", run(source).unwrap_err());
            assert!(why.contains("unresolved compile-time environment variable UNDECLARED"), "{source}: {why}");
        }
        Ok(())
    }

    #[test]
    fn generation_is_repeatable_and_preserves_edits() -> Result<()> {
        let temp = tempfile::tempdir()?;
        let root = temp.path();
        let src = root.join("input");
        fs::create_dir(&src)?;
        fs::write(src.join("lib.rs"), "fn old() {}")?;
        let pkg = Package { src, edition: "2024".into(), ..Default::default() };
        let g = BTreeMap::new();
        let resolver = Resolver::new(&g)?;
        let run = || generate(root, "example", &pkg, &BTreeMap::new(), &resolver).map(|v| v.0);
        let first = run()?;
        assert_eq!(first, run()?);
        let file = root.join(first.trim_start_matches("//")).join("src/lib.rs");
        fs::write(&file, "local edits")?;
        assert!(run().is_err());
        assert_eq!(fs::read_to_string(&file)?, "local edits");
        fs::write(pkg.src.join("lib.rs"), "fn changed() {}")?;
        assert_ne!(first, run()?);
        Ok(())
    }
}
