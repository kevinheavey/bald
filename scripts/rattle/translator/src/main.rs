mod abort_joins;
mod aliases;
mod array_projection;
mod bindings;
mod boolean;
mod borrow_input;
mod borrowed;
mod bounds;
mod box_slice;
mod bridge;
mod buffers;
mod bulk;
mod byte_machine;
mod byte_steps;
mod byte_store;
mod byte_view;
mod callback_debug;
mod callbacks;
#[cfg(test)]
mod cargo_tests;
mod checked_edits;
mod closure_fields;
mod closure_index;
mod coerce;
mod command;
mod compare;
mod compat_returns;
mod contracts;
mod coverage;
mod cow_owner;
mod cpu;
mod cyclic;
mod defaults;
mod derived;
mod drop_slices;
mod dyn_views;
mod emit;
mod entry;
mod enum_views;
mod equality;
mod errno;
mod expansion;
mod family;
mod fn_address;
mod fn_storage;
mod foreign_pointer;
mod forward;
mod graph;
mod host_archive;
mod identity;
mod import_cleanup;
mod initialized;
mod integer_defaults;
mod join;
mod layout;
mod layout_queries;
mod linux;
mod local_impl;
mod mir_labels;
mod mutable;
mod named_view;
mod once_eq;
mod opaque;
mod overlap;
mod owned_item;
mod owned_variant;
mod packed;
mod path_prefix;
mod precedence;
mod predicate;
mod probe;
mod procedures;
mod process_inputs;
mod projection;
mod promoted;
mod qualify;
mod query_ref;
mod range_index;
mod raw_fd;
mod raw_views;
mod reach;
mod ref_delegates;
mod ref_flow;
mod registry_tests;
mod rename;
mod reports;
mod resolve;
mod resources;
mod scalar_values;
mod scale;
mod script;
mod shared_array;
mod shared_callback;
mod slice_calls;
mod slice_forward;
mod slice_index;
mod slice_layout;
mod slice_output;
mod slice_owner;
mod slice_params;
mod slice_ptr;
mod slice_receiver;
mod slice_start;
mod specialize;
mod staging;
mod standard;
mod storage;
mod support;
mod system;
mod tail_fields;
mod test_paths;
mod test_scope;
mod union_moves;
mod unix_string;
mod utf8;
mod vec_mut;
mod vec_pointer;
mod vectors;
mod volatile;
mod whole_receiver;
mod word_cursor;

use anyhow::{Context, Result, ensure};
use serde_json::json;
use std::{
    collections::{BTreeMap, BTreeSet},
    env,
    path::{Path, PathBuf},
    process::Command,
};

fn main() -> Result<()> {
    let mut args = env::args().skip(1);
    let action = args.next().unwrap_or_default();
    if action == "bridge" {
        let args: Vec<_> = args.collect();
        ensure!((1..=2).contains(&args.len()), "bridge SHIM.rs [PRODUCER.rs]");
        let file = &args[0];
        let name = Path::new(file)
            .file_stem()
            .and_then(|s| s.to_str())
            .ok_or_else(|| anyhow::anyhow!("expected a Rust module name"))?;
        let source = std::fs::read_to_string(file)?;
        let mut result = match args.get(1) {
            None => bridge::imports(name, &source)?,
            Some(path) => bridge::packed(name, &source, &std::fs::read_to_string(path)?)?,
        };
        bridge::attach(Path::new(file), &source, &mut result)?;
        println!("{}", serde_json::to_string_pretty(&result)?);
        return Ok(());
    }
    let mut roots = Vec::new();
    let mut flags = Vec::new();
    let mut comparison = compare::Options::default();
    let mut bundles = Vec::new();
    let generating = matches!(action.as_str(), "generate" | "probe" | "build" | "test" | "compare");
    for a in args {
        if let Some(path) = a.strip_prefix("--stdin=") {
            ensure!(
                action == "compare" && comparison.stdin.is_none() && !path.is_empty(),
                "--stdin=FILE is allowed once with compare"
            );
            comparison.stdin = Some(path.into());
        } else if let Some(code) = a.strip_prefix("--expect-exit=") {
            ensure!(
                action == "compare" && comparison.expected_exit.is_none(),
                "--expect-exit is allowed once with compare"
            );
            comparison.expected_exit = Some(code.parse::<u8>()?);
        } else if let Some(path) = a.strip_prefix("--contracts=") {
            ensure!(generating && !path.is_empty(), "--contracts=DIR requires generate, probe, build, test or compare");
            bundles.push(PathBuf::from(path));
        } else if a == "--release"
            || a == "--no-default-features"
            || a == "--all-features"
            || a.starts_with("--features=")
        {
            flags.push(a);
        } else {
            ensure!(!a.starts_with('-'), "unknown flag {a}");
            roots.push(a);
        }
    }
    if matches!(action.as_str(), "" | "-h" | "--help") {
        println!("bald-rattle bridge SHIM.rs [PRODUCER.rs] prints imports and any paired modules for review.");
        println!(
            "bald-rattle export PACKAGE::FUNCTION ... [--release] checks and generates a native caller, Rust control and Rattle producer."
        );
        println!(
            "bald-rattle inventory APPLICATION CRATE... [--release] lists compiler-selected items without rewriting."
        );
        println!(
            "bald-rattle plan|generate|probe|build|test [PACKAGE ...] [--release] [--features=...] [--all-features|--no-default-features]\nbald-rattle reach APPLICATION [LIBRARY...]\nbald-rattle focus PACKAGE DRIVER.rs [TEST_NAME]\nbald-rattle compare PACKAGE_OR_REACH_RUN DRIVER.rs [--expect-exit=N] [--stdin=FILE]\nAdd --contracts=DIR per proof bundle for generate, probe, build, test or compare.\nSet RATTLE_TOOLCHAIN to the compiler checkout, or RATTLE_ROOT to a prepared staging workspace. plan and generate default to the entire workspace."
        );
        return Ok(());
    }
    let target = Path::new(env!("CARGO_MANIFEST_DIR")).join("target");
    let latest = if matches!(action.as_str(), "reach" | "inventory") {
        let app = roots.first().ok_or_else(|| anyhow::anyhow!("missing application"))?;
        ensure!(
            !app.is_empty() && app.chars().all(|c| c.is_alphanumeric() || matches!(c, '-' | '_')),
            "invalid application name"
        );
        target.join(&action).join(graph::ident(app))
    } else if action == "focus" {
        target.join("focus")
    } else {
        target.join(if roots.is_empty() { "workspace" } else { "selection" })
    };
    reports::run(&latest, |output| execute(action, roots, flags, bundles, comparison, output))
}

fn execute(
    action: String,
    mut roots: Vec<String>,
    flags: Vec<String>,
    bundles: Vec<PathBuf>,
    comparison: compare::Options,
    output: &Path,
) -> Result<()> {
    if action == "focus" {
        ensure!(roots.len() == 2 || roots.len() == 3, "focus PACKAGE DRIVER.rs [TEST_NAME]");
        return reach::focus::run(&roots[0], Path::new(&roots[1]), roots.get(2).map(String::as_str), &flags, output);
    }
    if action == "reach" {
        ensure!(!roots.is_empty(), "reach APPLICATION [LIBRARY...] (application must match its binary name)");
        return reach::run(&roots[0], &roots[1..], &flags, output);
    }
    if action == "inventory" {
        ensure!(roots.len() >= 2, "inventory APPLICATION CRATE... (use Cargo target names)");
        return reach::inventory(&roots[0], &roots[1..], &flags, output);
    }
    ensure!(
        matches!(action.as_str(), "plan" | "generate" | "probe" | "build" | "test" | "compare" | "export"),
        "unknown command: {action}"
    );
    if action == "compare" && roots.len() == 2 && Path::new(&roots[0]).is_dir() {
        ensure!(
            flags.is_empty() && bundles.is_empty(),
            "an application projection already fixes its graph and settings"
        );
        return reach::client::compare(Path::new(&roots[0]), Path::new(&roots[1]), comparison, output);
    }
    let driver = if action == "compare" {
        ensure!(roots.len() == 2, "compare PACKAGE DRIVER.rs [--expect-exit=N] [--stdin=FILE]");
        Some(PathBuf::from(roots.pop().unwrap()))
    } else {
        None
    };
    let exports = if action == "export" { Some(bridge::exports::select(&mut roots)?) } else { None };
    let run = matches!(action.as_str(), "build" | "test");
    ensure!(!run || !roots.is_empty(), "specify one or more workspace library names");
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let mut registry_test = false;
    let (mut graph, inventory) = match graph::resolve(repo, &roots, action == "test", &flags) {
        Ok(g) => g,
        Err(err)
            if action == "test"
                && roots.len() == 1
                && err.to_string().contains(
                    "cannot be tested because it requires dev-dependencies and is not a member of the workspace",
                ) =>
        {
            let (mut g, inventory) = graph::resolve(repo, &roots, false, &flags)?;
            let key = graph::root_key(&g, &roots[0])?;
            let Some(p) = g.get_mut(&key) else { return Err(err) };
            if !p.external || !p.deps.is_empty() || !p.blockers.is_empty() {
                return Err(err);
            }
            eprintln!("Testing the registry library with its selected features and no additional dev-dependencies");
            p.test = true;
            registry_test = true;
            (g, inventory)
        }
        Err(e) => return Err(e),
    };
    save_json(&output.join("cargo-units.json"), &inventory)?;
    drop(inventory);
    let cargo_roots = roots;
    let roots = cargo_roots.iter().map(|request| graph::root_key(&graph, request)).collect::<Result<Vec<_>>>()?;
    let selected = if roots.is_empty() { graph.keys().cloned().collect() } else { graph::closure(&graph, &roots)? };
    let mut manual = BTreeMap::new();
    for path in bundles {
        let bundle = contracts::Bundle::load(&path)?;
        let name = bundle.package().to_owned();
        ensure!(selected.contains(&name), "contract package outside selected closure: {name}");
        ensure!(manual.insert(name.clone(), bundle).is_none(), "duplicate contracts for {name}");
    }
    if action != "plan" {
        let scripts = script::collect(repo, &mut graph, &cargo_roots, action == "test", &flags)?;
        save_json(&output.join("cargo-build.json"), &scripts)?;
    }
    translate(
        graph,
        selected,
        output,
        Translation { action, roots, flags, manual, driver, comparison, registry_test, application: None, exports },
    )
}

struct Translation<'a> {
    action: String,
    roots: Vec<String>,
    flags: Vec<String>,
    manual: BTreeMap<String, contracts::Bundle>,
    driver: Option<PathBuf>,
    comparison: compare::Options,
    registry_test: bool,
    application: Option<&'a serde_json::Value>,
    exports: Option<bridge::exports::Request>,
}

fn translate(
    mut graph: graph::Graph,
    selected: BTreeSet<String>,
    output: &Path,
    options: Translation<'_>,
) -> Result<()> {
    let Translation { action, roots, flags, manual, driver, comparison, registry_test, application, exports } = options;
    ensure!(
        manual.keys().all(|name| graph.get(name).is_some_and(|p| p.binaries.is_empty())),
        "manual contracts require a library target"
    );
    let export_inputs = exports.as_ref().map(|_| bridge::exports::capture(&graph, &selected)).transpose()?;
    if let Some(scope) = application {
        ensure!(
            action == "reach"
                && scope["validated"] == true
                && scope["flags"] == json!(flags)
                && scope["target"] == graph::TARGET
                && manual.is_empty()
                && driver.is_none(),
            "application evidence does not match generation"
        );
    }
    let mut order: Vec<_> = graph::order(&graph).into_iter().filter(|n| selected.contains(n)).collect();

    let (root, toolchain) = if action == "plan" { Default::default() } else { staging::workspace()? };
    let mut labels = BTreeMap::new();

    let mut edits = BTreeMap::new();
    let mut notes = BTreeMap::new();
    let mut declarations = BTreeMap::<String, bindings::Projection>::new();
    let mut binding_refusals = BTreeMap::new();
    let inputs;
    let staged;
    let mut compiler = None;
    if action != "plan" {
        ensure!(root.join("bazel/rules.bzl").is_file(), "invalid RATTLE_ROOT {}", root.display());
        let mut failures = Vec::new();
        // Never let any staged source become the reference implementation.
        let (resolved, overlay) = tail_fields::automatic(&graph, &order, &mut failures)?;
        staged = overlay;
        inputs = resolved.into_owned();
        ensure!(
            !manual.keys().any(|n| staged.as_ref().is_some_and(|s| s.edits.contains_key(n))),
            "manual contract bundle overlaps a tail field move"
        );
        let resolver = compiler.insert(resolve::Resolver::for_translation(&inputs, &order)?);
        let binaries = matches!(action.as_str(), "generate" | "probe" | "reach" | "build");
        let consumers = entry::binding_order(&inputs, &order, |n| binaries && selected.contains(n));
        entry::plan_startup(&inputs, &consumers[order.len()..], resolver)?;
        let mut checkpoint = std::time::Instant::now();
        for (index, n) in order.iter().enumerate() {
            if failures.iter().any(|(name, _)| name == n) || graph[n].deps.iter().any(|d| !labels.contains_key(d)) {
                continue;
            }
            if let Some((dep, surface)) = graph[n]
                .deps
                .iter()
                .filter_map(|dep| declarations.get(dep).map(|s| (dep, s)))
                .find(|(_, s)| !s.allowed.contains(n))
            {
                let reason = surface.refused.get(n).context("missing consumer binding decision")?;
                failures.push((n.clone(), format!("{dep} supplies only {}: {reason}", surface.stage)));
                continue;
            }
            if index == 0 && order.len() >= 50 || checkpoint.elapsed().as_secs() >= 90 {
                eprintln!(
                    "Generating {n} (candidate {} of {}, {} provisional outputs before review)",
                    index + 1,
                    order.len(),
                    labels.len()
                );
                checkpoint = std::time::Instant::now();
            }
            let mut messages = vec![];
            let mut outcome = emit::generate_checked(
                &root,
                n,
                &inputs[n],
                &labels,
                resolver,
                emit::Inputs { contracts: manual.get(n), bindings: &declarations },
                &mut messages,
            );
            if let Err(original) = &outcome
                && !roots.contains(n)
                && manual.is_empty()
                && exports.is_none()
                && !staged.as_ref().is_some_and(|s| s.edits.contains_key(n))
            {
                match bindings::project_in(&root, &inputs, &consumers, resolver, n, application) {
                    Ok(Some(mut projection)) => {
                        projection.report["full_library_blocker"] = json!(format!("{original:#}"));
                        outcome = Ok((projection.label.clone(), vec![projection.report.clone()]));
                        declarations.insert(n.clone(), projection);
                    }
                    Ok(None) => {}
                    Err(error) => {
                        binding_refusals.insert(n.clone(), format!("{error:#}"));
                    }
                }
            }
            match outcome {
                Ok((label, mut changes)) => {
                    if let Some(scope) = application {
                        let library = &scope["libraries"][n];
                        let widths = &scope["widths"][n];
                        if !widths.is_null() {
                            ensure!(
                                widths["validated"] == true && scope["validated"] == true,
                                "unchecked width projection"
                            );
                            let mut edit = widths.clone();
                            edit["application"] = scope["application"].clone();
                            edit["classification"] = json!("experimental");
                            edit["source_sha256"] = scope["expected_units"][graph::ident(n)]["original_sha256"].clone();
                            edit["reduced_sha256"] = json!(emit::hash(&graph[n].src)?);
                            changes.insert(0, edit);
                        }
                        if library["decision"] == "application subset" || library["layout_validated"] == true {
                            changes.insert(0, json!({"rule":"closed application","classification":"experimental",
                                "application":scope["application"],"source_sha256":library["original_sha256"],
                                "reduced_sha256":emit::hash(&graph[n].src)?,
                                "limit":"Only valid inside the captured application. See report.json for edits and compiler checks."}));
                        }
                    }
                    if let Some(edit) = staged.as_ref().and_then(|s| s.edits.get(n)) {
                        changes.insert(0, edit.clone());
                    }
                    for change in &changes {
                        if change["classification"] == "foreign" {
                            messages.push(format!(
                                "foreign {}. {}",
                                change["rule"].as_str().unwrap_or("native input"),
                                change["limit"].as_str().unwrap_or("Requires an explicit ABI and contract review.")
                            ));
                        } else if change["classification"] == "experimental" {
                            messages.push(format!(
                                "automatic {}. {}",
                                change["rule"].as_str().unwrap_or("rewrite"),
                                change["limit"].as_str().unwrap_or("See plan.json for evidence.")
                            ));
                        }
                    }
                    for message in &messages {
                        eprintln!("{n}: {message}");
                    }
                    notes.insert(n.clone(), messages);
                    labels.insert(n.clone(), label);
                    edits.insert(n.clone(), changes);
                }
                Err(e) => {
                    eprintln!("{n}: {e:#}");
                    failures.push((n.clone(), format!("{e:#}")));
                }
            }
        }
        // Generate terminals last so that re-export review below also
        // checks every emitted binary against the same library graph.
        if binaries {
            for n in &selected {
                let p = &inputs[n];
                if p.binaries.is_empty() {
                    continue;
                }
                let task = graph.get_mut(n).context("missing binary package")?;
                task.blockers.remove(graph::BINARY_HOST);
                if !entry::candidate(p) {
                    continue;
                }
                match entry::generate(&root, n, &inputs, &labels, resolver, &declarations) {
                    Ok(None) => continue,
                    Ok(Some((label, changes))) => {
                        if action == "build" && changes.iter().any(|c| c["classification"] == "foreign") {
                            failures.push((
                                n.clone(),
                                "the generated executable has foreign dependencies and no proof verdict".to_owned(),
                            ));
                            continue;
                        }
                        labels.insert(n.clone(), label);
                        edits.insert(n.clone(), changes);
                        order.push(n.clone());
                    }
                    Err(e) => failures.push((n.clone(), format!("binary entry point: {e:#}"))),
                }
            }
        }
        // Resolution through a public provider module is closed over
        // emitted clients only. Remove any failed client and dependent
        // labels before writing a plan or invoking a compiler probe.
        for (provider, surface) in &mut declarations {
            let mut refused = surface.review(&root, &inputs, &order, &labels, resolver, provider)?;
            if refused.is_empty() && surface.downstream.is_empty() {
                continue;
            }
            for n in &order {
                if !labels.contains_key(n) {
                    continue;
                }
                let reason = refused.remove(n);
                if reason.is_some() || inputs[n].deps.iter().any(|dep| !labels.contains_key(dep)) {
                    if let Some(error) = reason {
                        failures.push((n.clone(), error));
                    }
                    labels.remove(n);
                    edits.remove(n);
                    notes.remove(n);
                } else if let Some(record) = surface.downstream.get(n) {
                    edits.get_mut(n).context("missing re-export consumer changes")?.push(record.clone());
                }
            }
        }
        for (n, e) in failures {
            graph.get_mut(&n).unwrap().blockers.insert(e);
        }
        order.retain(|n| labels.contains_key(n));
    } else {
        inputs = graph::Graph::new();
    }
    let verify_declarations = || -> Result<()> {
        for (provider, surface) in &declarations {
            surface.verify(
                &root,
                &inputs,
                &labels,
                &edits,
                compiler.as_ref().context("missing resolver")?,
                provider,
            )?;
        }
        Ok(())
    };
    verify_declarations()?;
    let ready: BTreeSet<_> = order.iter().cloned().collect();
    let mut report = BTreeMap::new();
    for n in &selected {
        let p = &graph[n];
        let missing: Vec<_> = p.deps.difference(&ready).collect();
        let class = if !ready.contains(n) {
            "unsupported"
        } else if action == "plan" {
            "unexamined"
        } else if let Some(surface) = declarations.get(n) {
            surface.stage
        } else if manual.contains_key(n) {
            "manual"
        } else if edits[n].iter().all(|e| e["classification"] == "compatibility") && !edits[n].is_empty() {
            "compatibility"
        } else if edits[n].is_empty() {
            "identity"
        } else {
            "experimental"
        };
        report.insert(
            n,
            json!({
                "eligible": ready.contains(n),"external":p.external,"package_id":p.package_id,"binaries":p.binaries,
                "label": labels.get(n),
                "blockers": p.blockers,
                "binding_refusal":binding_refusals.get(n),
                "blocked_by": missing,
                "dependencies": p.deps,
                "dependency_aliases": p.target_aliases(),
                "test": p.test,"test_dependencies":p.test_deps,"cargo_profile":p.profile,
                "edition": p.edition,
                "features": p.features, "target_features":p.target_features, "target_env":p.target_env,
                "build_script": p.script.as_ref().map(script::Output::report).or_else(|| p.binary_link.as_ref().map(|v|json!({"binary_link":v.report()}))),
                "host_macros": p.procedures,
                "classification":class,"transformations":edits.get(n),"notes":notes.get(n)
            }),
        );
    }
    let path = output.join("plan.json");
    let mut blockers = BTreeMap::<_, usize>::new();
    for name in &selected {
        for b in &graph[name].blockers {
            *blockers.entry(b).or_default() += 1;
        }
    }
    let mut summary = BTreeMap::<_, BTreeMap<_, usize>>::new();
    for n in &selected {
        let subset = if graph[n].external { "external" } else { "workspace" };
        let status = report[n]["classification"].as_str().unwrap();
        *summary.entry(subset).or_default().entry(status).or_default() += 1;
    }
    let partial = declarations.values().filter(|p| p.stage == bindings::PARTIAL).count();
    let mut plan = json!({"summary":summary,"action":action,"roots":roots,"cargo_flags":flags,"target":graph::TARGET,"packages":report,"direct_blocker_counts":blockers,
        "eligible_count":ready.len(),"native_declarations":declarations.len()-partial,"partial_bindings":partial});
    if let Some(scope) = application {
        plan["scope"] = json!({"application":scope["application"],"report":"report.json","reusable_libraries":false});
    }
    if action != "plan" {
        let forms = emit::forms::inventory(&root, &labels)?;
        println!("Staged library roots by source form {}", forms["root_counts"]);
        println!(
            "Additional .rt modules {}. Shared support roots {} and additional .rt modules {}.",
            forms["module_counts"], forms["support_root_counts"], forms["support_module_counts"]
        );
        plan["source_forms"] = forms;
    }
    save_json(&path, &plan)?;
    for name in manual.keys() {
        ensure!(ready.contains(name), "contracts could not be applied to {name} (see plan.json)");
    }
    println!("{} of {} packages eligible for generation. Plan: {}", ready.len(), selected.len(), path.display());
    for n in &roots {
        if let Some(label) = labels.get(n) {
            println!("{n} {label}");
        }
        if !ready.contains(n) {
            eprintln!("{n}: {}", report[n]);
        }
    }
    if action == "probe" || application.is_some() || exports.is_some() {
        // An unsupported binary or native dependency should not hide
        // independent interface and MIR failures in the same closure.
        let artifact = if let Some((exports, inputs)) = exports.zip(export_inputs)
            && selected == ready
        {
            Some(bridge::exports::build(&root, &graph, &labels, &exports, inputs)?)
        } else {
            None
        };
        let target_graph = probe::target_graph(&root, &graph, &labels)?;
        let result = probe::with_exports(&root, &toolchain, &target_graph, &order, &labels, output, artifact.as_ref());
        verify_declarations()?;
        if output.join("probes.json").is_file() {
            coverage::write(&target_graph, &selected, output, &plan)?;
        }
        result?;
        ensure!(selected == ready, "incomplete probe (see coverage.json)");
        if let Some(exports) = artifact {
            exports.record(&root, output)?;
        }
    }
    if action != "plan" && !roots.is_empty() {
        ensure!(selected == ready, "requested closure has unresolved dependencies or targets (see plan.json)");
    }
    if let Some(driver) = driver {
        ensure!(order.last() == roots.first(), "comparison root missing from build order");
        let units = order.iter().map(|n| (graph::ident(n), &graph[n], labels[n].as_str())).collect::<Vec<_>>();
        compare::run_units(&root, &units, &driver, comparison, output, compiler.as_ref().context("missing resolver")?)?;
    }
    if matches!(action.as_str(), "build" | "test") {
        let mut bazel = Command::new("bazel");
        bazel.current_dir(&root).args([&action, "--jobs=3", "--keep_going"]);
        for n in &roots {
            let suffix = if action == "test" { ":check" } else { "" };
            bazel.arg(format!("{}{suffix}", labels[n]));
        }
        ensure!(bazel.status()?.success(), "Bazel {action} failed");
        verify_declarations()?;
        if registry_test {
            let n = &roots[0];
            registry_tests::compare(&root, &labels[n], n, &graph[n], output)?;
        }
    }
    Ok(())
}

fn save_json(path: &Path, value: &serde_json::Value) -> Result<()> {
    let mut tmp = tempfile::NamedTempFile::new_in(path.parent().unwrap())?;
    serde_json::to_writer_pretty(&mut tmp, value)?;
    tmp.persist(path)?;
    Ok(())
}
