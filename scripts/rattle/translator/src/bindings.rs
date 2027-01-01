//! Isolate the platform C runtime surface needed by checked consumers.
//! Distinguish declarations from projections that also contain translated
//! Rust functions. Neither constitutes a translation of the entire provider.
use crate::{
    graph::{Graph, Package, ident},
    reports::digest_bytes,
    resolve::Resolver,
    test_scope::TestScope,
};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

#[cfg(test)]
mod accessors;
#[cfg(test)]
mod alias;
#[cfg(test)]
mod array_tests;
#[cfg(test)]
mod binary_tests;
#[cfg(test)]
mod callbacks;
#[cfg(test)]
mod coexist;
mod declarations;
#[cfg(test)]
mod dispatch_tests;
#[cfg(test)]
mod exports;
pub(crate) use declarations::{Bodies, View};
#[cfg(test)]
mod inline_tests;
#[cfg(test)]
mod opaque;
use declarations::{Catalog, Entries, Request, demand, has_calls, render};
mod elf;
mod packed;
#[cfg(test)]
mod packed_tests;
pub(crate) use elf::Runtime;
mod forwarded;
#[cfg(test)]
mod forwarded_tests;
#[cfg(test)]
mod pointers;
#[cfg(test)]
mod record_refs;
#[cfg(test)]
mod records;
#[cfg(test)]
mod references;
#[cfg(test)]
mod reservation;
#[cfg(test)]
mod scalar_tests;
mod shared;
#[cfg(test)]
mod tests;
mod through;
#[cfg(test)]
mod through_tests;
#[cfg(test)]
mod trait_tests;
mod validate;
mod variants;
#[cfg(test)]
mod words;

/// (Resolved symbol, promoted argument list) -> fixed declaration.
pub(crate) type Aliases = BTreeMap<(String, String), String>;

pub(crate) const MANIFEST: &str = "foreign-bindings.json";
pub(crate) const CALLS: &str = "foreign-calls.json";
pub(crate) const CALL_RULE: &str = "variadic C imports";
pub(crate) const STAGE: &str = "native declarations";
pub(crate) const PARTIAL: &str = "partial bindings";

pub(crate) fn provider_stage(manifest: &Value) -> Result<&'static str> {
    let cases = manifest["declarations"].as_object().context("missing provider declarations")?;
    ensure!(!cases.is_empty(), "empty provider");
    Ok(if cases.values().any(|item| item.get("inline").is_some() || item["layout"]["packed"] == 1) {
        PARTIAL
    } else {
        STAGE
    })
}

pub(crate) struct Projection {
    pub label: String,
    pub report: Value,
    pub allowed: BTreeSet<String>,
    facades: BTreeSet<String>,
    pub(crate) downstream: BTreeMap<String, Value>,
    pub refused: BTreeMap<String, String>,
    specializations: Option<variants::Consumers>,
    shared: BTreeMap<String, shared::PathSet>,
    pub(crate) indirect: BTreeSet<String>,
    pub(crate) packed: BTreeSet<String>,
    pub(crate) stage: &'static str,
}

// Only a non-test import can justify using a partial provider. An
// inactive edge stays in the Cargo and generated dependency graphs.
#[derive(Clone, Debug)]
enum LibraryDemand {
    Runtime,
    Scalars(Request),
    Inactive,
}

#[derive(Clone, Debug)]
struct Inventory {
    demand_in_lib: LibraryDemand,
    shared: Option<shared::PathSet>,
    entries: Request,
    private_calls: Option<Value>,
    exports: Option<Value>,
    modules: Option<Value>,
    conversions: [Vec<String>; 2],
}

fn inventory(
    r: &Resolver<'_>,
    runtime: &Runtime,
    consumer: &str,
    p: &Package,
    provider: &str,
    bodies: &Bodies,
) -> Result<Inventory> {
    ensure!(!p.test_deps.contains(provider) && p.procedures.is_empty(), "test-only or procedural dependency");
    let id = ident(consumer);
    let mut entries = Request::new();
    let get = |test| r.binding_uses(consumer, p, provider, test);
    let (facts, normal) = crate::resolve::call_arguments(&get(false)?)?;
    let api = ident(provider);
    let unloaded = format!("unloaded\t{api}\ncomplete\t{api}\n");
    let (library, demand_in_lib) = if facts == unloaded {
        ensure!(normal.is_empty(), "conversions through an unloaded provider");
        (None, LibraryDemand::Inactive)
    } else {
        let library = demand(&mut entries, runtime, &api, &facts, bodies)?;
        let usage = if has_calls(&entries) {
            LibraryDemand::Runtime
        } else {
            ensure!(declarations::scalars_only(&entries), "no platform calls or scalar declarations in the library");
            LibraryDemand::Scalars(entries.clone())
        };
        (Some(library), usage)
    };
    if p.deps.len() == 1 && !p.test && !p.dev_names.is_empty() {
        // Even an unused dev edge can change the provider's features.
        // A --test compile of the ordinary release graph cannot tell us.
        r.binding_tests(consumer, p, provider)?;
    }
    let (other, _) = TestScope::inspect(&id, p, r, || get(true))?;
    let (facts, tests) = crate::resolve::call_arguments(&other.context("missing binding test inputs")?)?;
    let Some(library) = library else {
        ensure!(facts == unloaded && tests.is_empty(), "a test-only use of a platform dependency");
        return Ok(Inventory {
            shared: None,
            entries,
            demand_in_lib,
            private_calls: None,
            exports: None,
            modules: None,
            conversions: [normal, tests],
        });
    };
    let test = demand(&mut entries, runtime, &api, &facts, bodies)?;
    if matches!(demand_in_lib, LibraryDemand::Scalars(_)) {
        // A real test-only C call gets the same declaration and ABI
        // checks as one in a library. A pure data interface must remain
        // scalar. Neither case permits an opaque re-export.
        ensure!(
            (declarations::scalars_only(&entries) || has_calls(&entries))
                && library.modules.is_empty()
                && test.modules.is_empty(),
            "scalar library with unreviewed platform data or a provider re-export"
        );
    }
    let private_calls = (!library.private_calls.is_empty() || !test.private_calls.is_empty())
        .then(|| json!({"library":library.private_calls,"test":test.private_calls}));
    let exports = (!library.exports.is_empty() || !test.exports.is_empty())
        .then(|| json!({"library":library.exports,"test":test.exports}));
    let modules = (!library.modules.is_empty() || !test.modules.is_empty())
        .then(|| json!({"library":library.modules,"test":test.modules}));
    Ok(Inventory {
        shared: None,
        entries,
        demand_in_lib,
        private_calls,
        exports,
        modules,
        conversions: [normal, tests],
    })
}

struct Metadata {
    rust: PathBuf,
    fixed: Option<PathBuf>,
}

fn trial(
    r: &Resolver<'_>,
    consumer: &str,
    p: &Package,
    provider: &str,
    lib: &Metadata,
    client: &variants::Client,
) -> Result<Value> {
    trial_projected(r, consumer, p, provider, lib, client, (r, r))
}

fn trial_projected(
    r: &Resolver<'_>,
    consumer: &str,
    p: &Package,
    provider: &str,
    lib: &Metadata,
    client: &variants::Client,
    (rust, model): (&Resolver<'_>, &Resolver<'_>),
) -> Result<Value> {
    crate::resources::verify(p)?;
    let before = crate::emit::hash(&p.src)?;
    let check = |test| {
        let (hash, allocations) = r.compare_projection(consumer, p, provider, (rust, &lib.rust), test, View::Rust)?;
        if let Some(fixed) = &lib.fixed
            && !client.needed()
        {
            let (model, n) = r.compare_projection(consumer, p, provider, (model, fixed), test, View::Rattle)?;
            ensure!(model == hash && n == allocations, "call types changed during variadic adaptation");
        }
        Ok::<_, anyhow::Error>((hash, allocations))
    };
    let [(library, n), (test, m)] = [check(false)?, check(true)?];
    if client.needed() {
        let scratch = tempfile::tempdir()?;
        let copy = scratch.path().join("src");
        crate::emit::copy(&p.src, &copy)?;
        // Use the same checked include inputs as package generation.
        // The caller and the reborrow control both need to compile
        // without borrowing files next to the original source directory.
        crate::resources::stage(&copy, p, &ident(consumer), r)?;
        let check = crate::resolve::CallCheck { resolver: rust, name: consumer, package: p, provider, source: &copy };
        let checked = variants::specialize_projected(&check, model, lib, client)?;
        ensure!(
            ["static_reborrows", "local_reborrows", "constant_reborrows"].iter().any(|key| checked.get(*key).is_some())
                == client.reborrows,
            "missing or unexpected variadic reference"
        );
    }
    ensure!(before == crate::emit::hash(&p.src)?, "consumer changed while checking bindings");
    crate::resources::verify(p)?;
    let mut result = json!({"original_sha256":before,"mir_sha256":[library,test]});
    if n != 0 || m != 0 {
        result["renumbered_allocations"] = json!([n, m]);
    }
    Ok(result)
}

fn source(dir: &Path, r: &Resolver<'_>, provider: &str, items: &Entries) -> Result<Metadata> {
    let build = |view, path| -> Result<PathBuf> {
        let folder = dir.join(path);
        fs::create_dir(&folder)?;
        let body = render(items, view)?;
        let root = folder.join("lib.rs");
        // rustc's debug pointer checks need a panic implementation.
        // A bare no_std trial silently omits them. Require the actual
        // assertion operands and edges to match in the new MIR too.
        let prelude = if declarations::pointer_assertions(items) { "" } else { "#![no_std]\n" };
        fs::write(&root, format!("{prelude}{body}"))?;
        let lib = folder.join(format!("lib{}.rmeta", ident(provider)));
        r.binding_view(provider, &root, &lib, view)?;
        if view == View::Rattle {
            // Only the generated source is shared with the metadata
            // check. A fixed import of a variadic symbol is specific to
            // Rattle's SysV adapter. Never link this model as Rust.
            fs::write(folder.join("lib.rt"), format!("#![dialect(Rust)]\n{body}"))?;
        }
        Ok(lib)
    };
    let rust = build(View::Rust, "rust")?;
    let fixed = declarations::has_variadics(items).then(|| build(View::Rattle, "model")).transpose()?;
    Ok(Metadata { rust, fixed })
}

#[cfg(test)]
pub(crate) fn project(
    root: &Path,
    graph: &Graph,
    order: &[String],
    r: &Resolver<'_>,
    provider: &str,
) -> Result<Option<Projection>> {
    project_in(root, graph, order, r, provider, None)
}

pub(crate) fn project_in(
    root: &Path,
    graph: &Graph,
    order: &[String],
    r: &Resolver<'_>,
    provider: &str,
    application: Option<&Value>,
) -> Result<Option<Projection>> {
    let p = &graph[provider];
    if !p.external
        || p.test
        || !p.deps.is_empty()
        || !p.procedures.is_empty()
        || !p.blockers.is_empty()
        || !crate::script::archive::dependencies(p).is_empty()
        || p.target_env.as_deref() != Some("gnu")
        || !matches!(p.edition.as_str(), "2018" | "2021" | "2024")
    {
        return Ok(None);
    }
    let users = order.iter().filter(|n| graph[*n].deps.contains(provider)).collect::<Vec<_>>();
    if users.is_empty() {
        return Ok(None);
    }
    crate::resources::verify(p)?;
    let original = crate::emit::hash(&p.src)?;
    let Some(bodies) = r.binding_source(provider, p)? else {
        return Ok(None);
    };
    let runtime = Runtime::load()?;
    let mut approved = BTreeMap::new();
    let mut refused = BTreeMap::new();
    let id = ident(provider);
    let inputs = forwarded::Inputs { graph, r, provider, runtime: &runtime, bodies: &bodies };
    for name in users {
        let check = || -> Result<_> {
            let hash = crate::emit::hash(&graph[name].src)?;
            let mut required = inventory(r, &runtime, name, &graph[name], provider, &bodies)?;
            if let Some(modules) = required.modules.as_mut() {
                let scope =
                    application.context("public re-export of the binding provider outside a checked application")?;
                ensure!(
                    scope["validated"] == true
                        && scope["scope"] == "selected application only"
                        && scope["target"] == crate::graph::TARGET
                        && scope["expected_units"][ident(name)]["package_id"] == graph[name].package_id
                        && scope["expected_units"][ident(provider)]["package_id"] == p.package_id
                        && scope["application"].as_str().is_some_and(|a| !a.is_empty()),
                    "unvalidated application re-export"
                );
                modules["application"] = scope["application"].clone();
            }
            // Isolate demand from every unrelated consumer, including
            // when a shared record needs its defining dependency chain.
            let checks = shared::private(&inputs, order, application, &approved, name, &mut required)?;
            ensure!(checks["original_sha256"] == hash, "consumer changed during binding discovery");
            Ok((required, checks))
        };
        match check() {
            Ok(entries) => {
                approved.insert(name.clone(), entries);
            }
            Err(error) => {
                refused.insert(name.clone(), format!("{error:#}"));
            }
        }
    }
    let conflicts = declarations::conflicts(approved.values().map(|(inventory, _)| &inventory.entries));
    approved.retain(|name, (Inventory { entries: request, .. }, _)| {
        let overlap = request.keys().filter(|item| conflicts.contains(&item.name)).collect::<Vec<_>>();
        if !overlap.is_empty() {
            refused.insert(name.clone(), format!("conflicting C declaration requirements for {overlap:?}"));
        }
        overlap.is_empty()
    });
    // Check the union exactly as published as well. Wildcard imports
    // must still select the original items in every accepted consumer.
    // A macro or alias can prevent adapting one consumer. Rebuild the
    // exact remaining declarations and recheck every surviving user.
    let mut supplement = inputs.capture(order, &approved, application);
    let (dir, lib, items, checks, clients, additions) = 'combined: loop {
        ensure!(!approved.is_empty(), "no fully checked binding consumer: {refused:?}");
        // Recheck after each conflict or failed trial. Test-only calls,
        // withdrawn consumers and names from re-exports cannot qualify a
        // Rust dependency for replacement by a C interface.
        ensure!(
            approved.values().any(|(req, _)| matches!(req.demand_in_lib, LibraryDemand::Runtime)),
            "no checked library calls to C: {refused:?}"
        );
        let forwarded::Model { dir, lib, catalog, checks: additions } = supplement.combine(&inputs, &approved)?;
        let mut checks = BTreeMap::new();
        let mut clients = BTreeMap::new();
        for (name, (required, prior)) in &approved {
            let client = variants::Client::new(&catalog, required);
            let proof = if let Some(shared) = &required.shared {
                shared.check(&inputs, name, &approved, &catalog, &lib, &client)
            } else {
                trial(r, name, &graph[name], provider, &lib, &client)
            };
            match proof {
                Ok(evidence) if supplement.active() && &evidence != prior => {
                    supplement.withdraw(&format!("indirect names changed the binding evidence for {name}"));
                    continue 'combined;
                }
                Ok(evidence) => {
                    ensure!(
                        &evidence == prior,
                        "binding evidence changed between private and combined builds for {name}"
                    );
                    let mut record = json!({"uses":catalog.uses(&required.entries),"checks":evidence});
                    match &required.demand_in_lib {
                        LibraryDemand::Inactive => {
                            record["unloaded_with_metadata_withheld"] = json!(["library", "test"]);
                        }
                        LibraryDemand::Scalars(entries) if has_calls(&required.entries) => {
                            let library = catalog.uses(entries);
                            let all = catalog.uses(&required.entries);
                            record["library_scalar_uses"] = json!(library);
                            record["additional_test_uses"] = json!(all.difference(&library).collect::<Vec<_>>());
                        }
                        _ => {}
                    }
                    if declarations::scalars_only(&required.entries) {
                        record["scalars_only"] = json!(true);
                    }
                    if let Some(modules) = &required.modules {
                        record["provider_modules"] = modules.clone();
                    }
                    if let Some(exports) = &required.exports {
                        record["exports"] = exports.clone();
                    }
                    if let Some(calls) = &required.private_calls {
                        record["private_calls"] = calls.clone();
                    }
                    checks.insert(name.clone(), record);
                    if client.needed() {
                        clients.insert(name.clone(), client);
                    }
                }
                // An indirect name can capture an unqualified reference
                // in a direct user. Retry the direct inventory by itself
                // before attributing any failure to that user.
                Err(err) if supplement.active() => {
                    supplement.withdraw(&format!("combined replay failed for {name}: {err:#}"));
                    continue 'combined;
                }
                Err(err) if required.shared.is_some() => {
                    refused.insert(name.clone(), format!("shared binding replay failed: {err:#}"));
                }
                Err(err) if client.needed() => {
                    refused.insert(name.clone(), format!("cannot specialize C calls: {err:#}"));
                }
                Err(err) => return Err(err),
            }
        }
        if approved.len() == checks.len() {
            break (dir, lib, catalog.items, checks, clients, additions);
        }
        approved.retain(|k, _| checks.contains_key(k));
    };
    ensure!(original == crate::emit::hash(&p.src)?, "supplier changed while checking bindings");
    crate::resources::verify(p)?;
    let stage = tempfile::tempdir_in(root)?;
    fs::create_dir(stage.path().join("src"))?;
    let converted = packed::convert(provider, p, r, dir.path(), &lib, &items)?;
    let adapters = declarations::traits::has_adapters(&items);
    let split = lib.fixed.is_some() || converted.is_some() || adapters;
    let src = if split {
        fs::create_dir(stage.path().join("rust"))?;
        fs::copy(dir.path().join("rust/lib.rs"), stage.path().join("rust/lib.rs"))?;
        if let Some(records) = &converted {
            records.publish(stage.path())?;
        } else if lib.fixed.is_some() {
            fs::copy(dir.path().join("model/lib.rt"), stage.path().join("src/lib.rt"))?;
        } else {
            let body = render(&items, View::Rattle)?;
            fs::write(stage.path().join("src/lib.rt"), format!("#![dialect(Rust)]\n{body}"))?;
        }
        let file = stage.path().join("src/lib.rt");
        let mut text = fs::read_to_string(&file)?;
        if adapters {
            // Keep the derived Rust control intact. Check the alternate
            // methods with the exact Rust view underlying this dialect,
            // including any packed field and fixed import conversions.
            let check = converted.as_ref().map_or(&lib, |c| &c.metadata);
            let model = check.fixed.as_ref().unwrap_or(&check.rust).with_file_name("lib.rs");
            let body = declarations::traits::adapt(&items, fs::read_to_string(model)?)?;
            let tmp = dir.path().join("callbacks");
            fs::create_dir(&tmp)?;
            let root = tmp.join("lib.rs");
            fs::write(&root, &body)?;
            r.binding_metadata(provider, &root, &tmp.join(format!("lib{id}.rmeta")))?;
            text = declarations::traits::adapt(&items, text)?;
        }
        fs::write(file, declarations::traits::dialect(text))?;
        "src/lib.rt"
    } else {
        fs::copy(dir.path().join("rust/lib.rs"), stage.path().join("src/lib.rs"))?;
        "src/lib.rs"
    };
    let mut manifest = json!({"target":crate::graph::TARGET,"crate":id,"original_sha256":original,
        "package_id":p.package_id,"features":p.features,"edition":p.edition,
        "source_sha256":crate::reports::digest(&stage.path().join(src))?,
        "runtime_sha256":runtime.sha256,"declarations":items,"consumers":checks});
    if !additions.is_empty() {
        manifest["forwarded_consumers"] = json!(additions);
    }
    let packed =
        if let Some(records) = &converted { records.describe(stage.path(), &mut manifest)? } else { BTreeSet::new() };
    if split {
        manifest["rust_sha256"] = crate::reports::digest(&stage.path().join("rust/lib.rs"))?.into();
    }
    if let Some(proof) = declarations::sentinel_proofs(&id, &items)? {
        fs::create_dir(stage.path().join("proofs"))?;
        fs::write(stage.path().join("proofs/Lib.antt"), &proof)?;
        manifest["proof_sha256"] = digest_bytes(proof.as_bytes()).into();
    }
    crate::save_json(&stage.path().join(MANIFEST), &manifest)?;
    let build = format!(
        r#"load("//bazel:rules.bzl", "rattle_library")
package(default_visibility = ["//visibility:public"])
rattle_library(
    name = "{id}",
    crate_edition = "{}",
    crate_features = {},
    cc_deps = [],
    const_eval = True,
    debug_assertions = {},
    deps = ["//library/std"],
)
"#,
        p.edition,
        json!(p.features),
        if p.profile["debug_assertions"] == false { "False" } else { "True" }
    );
    fs::write(stage.path().join("BUILD.bazel"), build)?;
    ensure!(Runtime::load()?.sha256 == runtime.sha256, "C runtime changed during binding discovery");
    let label = crate::emit::publish(root, &id, stage)?;
    let stage = provider_stage(&manifest)?;
    let (rule, limit) = if !packed.is_empty() {
        (
            "C declarations and packed record access",
            "Preserves packed integer layout behind pointers. Every consumer of those records needs checked field accesses. The generated field types differ. Foreign code still requires link, ABI and contract review.",
        )
    } else if stage == PARTIAL {
        (
            "C declarations and selected Rust functions",
            "Only the listed consumers and items are covered. Handwritten method fingerprints describe the Rust control. Rattle-specific callback adaptations are separate. Const functions also match compile-time MIR. Foreign code still requires link, ABI and contract review.",
        )
    } else {
        (
            "native C declarations",
            "Only the listed C declarations, constants and record layouts, for the listed consumers. No supplier Rust bodies or foreign guarantees are translated. Requires link, ABI and contract review.",
        )
    };
    let mut report = json!({"rule":rule,"classification":"foreign","bindings":manifest,"limit":limit});
    // A refusal can be hidden in the generation order by a different
    // dependency that failed earlier. Keep it visible on the provider,
    // separate from the manifest of accepted declarations.
    if !refused.is_empty() {
        report["direct_refusals"] = json!(refused);
    }
    if !supplement.refused.is_empty() {
        report["forwarded_refusals"] = json!(supplement.refused);
    }
    let lib = if let Some(packed) = converted {
        r.install_packed_binding(provider, &packed.metadata.rust)?;
        packed.metadata
    } else {
        lib
    };
    let specializations =
        (!clients.is_empty()).then_some(variants::Consumers { _metadata_dir: dir, metadata: lib, clients });
    let indirect =
        approved.iter().filter(|(_, (i, _))| i.private_calls.is_some()).map(|(name, _)| name.clone()).collect();
    let facades = approved.iter().filter(|(_, (i, _))| i.modules.is_some()).map(|(name, _)| name.clone()).collect();
    let shared =
        approved.iter().filter_map(|(name, (req, _))| req.shared.as_ref().map(|s| (name.clone(), s.clone()))).collect();
    Ok(Some(Projection {
        shared,
        facades,
        downstream: BTreeMap::new(),
        label,
        report,
        allowed: approved.into_keys().collect(),
        refused,
        specializations,
        indirect,
        packed,
        stage,
    }))
}
