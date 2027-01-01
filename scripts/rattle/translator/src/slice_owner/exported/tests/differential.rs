//! Both sides of this test are optimized Rust. Isolate the byte and shared slice rules
//! from such later, Rattle-only changes as the vector import facade.
mod allocations;
mod downstream;
mod suites;
mod upstream;

use super::*;
use crate::graph::{Graph, TARGET, ident};
use std::process::{Command, Output};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Scope<'a> {
    Direct,
    Release,
    Clients(&'a [String]),
}

const CASES: &[(&str, &[&str], usize)] = &[
    ("byte_strings", &["bstr"], 3202),
    ("byte_owners", &["bstr"], 1048),
    ("byte_transfers", &["bstr"], 783),
    ("byte_comparisons", &["bstr"], 520),
    ("byte_assertions", &["bstr"], 514),
    ("byte_traits", &["bstr"], 520),
    ("byte_forwarding", &["bstr"], 256),
    ("byte_copies", &["bstr"], 260),
    ("byte_identity", &["bstr"], 260),
    ("byte_formatting", &["bstr"], 1340),
    ("byte_unicode", &["bstr"], 272),
    ("byte_result_text", &["bstr"], 528),
    ("byte_ascii", &["bstr"], 5600),
    ("byte_word_search", &["bstr"], 2048),
    ("byte_text_cast", &["bstr"], 65_544),
    ("byte_insertions", &["bstr"], 8312),
    ("byte_ranges", &["bstr"], 256),
    ("byte_records", &["bstr"], 600),
    ("byte_inputs", &["bstr"], 640),
    ("byte_arguments", &["bstr"], 320),
    ("byte_index_calls", &["bstr"], 256),
    ("byte_references", &["bstr"], 257),
    ("byte_cow", &["bstr"], 1048),
    ("byte_roundtrips", &["bstr"], 1287),
    ("byte_queries", &["bstr"], 769),
    ("symbol_patterns", &["bald_symbol_pattern"], 3010),
    ("raw_symbols", &["bald_symbol_pattern"], 36),
    ("symbol_storage", &["bald_symbol_pattern", "bstr"], 15),
    ("symbol_lists", &["bald_symbol_pattern", "bald_llvm_glob"], 532),
    ("symbol_core", &["bald_symbol_pattern", "bald_llvm_glob"], 1319),
    ("macho_patterns", &["bald_args_macho", "bald_symbol_pattern"], 527),
    ("filename_bytes", &["bald_posix_glob", "bald_symbol_pattern"], 291),
    ("file_patterns", &["bald_input_origin", "bald_script_file_match"], 2240),
    ("script_locations", &["bald_script_parse", "bald_script_locations", "bald_args_script_aliases"], 1024),
    (
        "script_phdr",
        &[
            "bald_elf_abi",
            "bald_error_core",
            "bald_layout_script_phdr_expr",
            "bald_script_env",
            "bald_script_expr",
            "bald_script_parse",
        ],
        1088,
    ),
    (
        "script_selectors",
        &["bald_input_origin", "bald_script", "bald_script_pattern_order", "bald_script_claim", "bald_script_sections"],
        560,
    ),
    ("version_scripts", &["bald_version_script", "bald_version_script_lex"], 939),
    ("version_quoted", &["bald_symbol_pattern", "bald_version_script_quoted"], 1064),
    ("version_implicit", &["bald_version_script_lex"], 1349),
    ("version_index", &["bald_symbol_pattern", "bald_version_script_exact"], 12),
    (
        "version_tokens",
        &["bald_version_script_lex", "bald_version_script_exact", "bald_version_script_parse", "bstr"],
        1024,
    ),
    ("version_files", &["bald_args_implicit_directives", "bald_version_script"], 766),
    (
        "implicit_scripts",
        &[
            "bald_input_script",
            "bald_version_script",
            "bald_version_script_lex",
            "bald_script_pattern_order",
            "bald_script_sort_section",
        ],
        598,
    ),
    (
        "version_spans",
        &["bald_script_bytes", "bald_symbol_pattern", "bald_version_script", "bald_version_script_lex", "memmap2"],
        20,
    ),
    (
        "version_words",
        &[
            "bald_symbol_pattern",
            "bald_version_collating",
            "bald_version_script_exact",
            "bald_version_script_lex",
            "bald_version_script_parse",
            "bald_version_script_quoted",
            "bald_version_wildcards",
        ],
        2332,
    ),
    ("coff_tail_merge", &["bald_coff_tail_merge", "bald_par"], 11),
    ("coff_suffixes", &["bald_coff_tail_merge", "bald_par"], 12),
    ("pe_tables", &["bald_pe_export", "bald_pe_import"], 139),
    ("cache_keys", &["bald_input_cache_index", "bstr"], 512),
    ("policy_records", &["bald_pe_export_request", "bald_pe_write_types"], 1024),
    (
        "policy_names",
        &["bald_pe_definition_types", "bald_pe_export_request", "bald_pe_write_types", "bald_version_script_quoted"],
        2112,
    ),
    ("coff_import_names", &["bald_coff_archive"], 2115),
    ("pe_export_requests", &["bald_pe_export_request"], 792),
    ("pe_import_renames", &["bald_pe_implib", "bald_pe_write_types"], 140),
    ("pe_definitions", &["bald_pe_definition", "bald_pe_implib", "bald_pe_implib_names", "bald_pe_dll_import"], 642),
];

fn checked(c: &mut Command) -> Result<()> {
    let out = c.output()?;
    ensure!(out.status.success(), "{c:?}: {}", String::from_utf8_lossy(&out.stderr));
    Ok(())
}

fn search(dir: &Path) -> String {
    format!("dependency={}", dir.display())
}
fn externs(dir: &Path, libs: &[&str]) -> Vec<String> {
    libs.iter().map(|id| format!("{id}={}", dir.join(format!("lib{id}.rlib")).display())).collect()
}

pub(super) fn check_case(
    dir: &Path,
    libraries: &[&str],
    source: &Path,
    graph: &Graph,
    resolver: &Resolver<'_>,
) -> Result<Output> {
    check_profile(dir, libraries, source, graph, resolver, false)
}

fn check_profile(
    dir: &Path,
    libraries: &[&str],
    source: &Path,
    graph: &Graph,
    resolver: &Resolver<'_>,
    debug_assertions: bool,
) -> Result<Output> {
    let executable = dir.join("fixture");
    let mut rustc = Command::new("rustc");
    for id in libraries {
        let (_, dep) = graph.iter().find(|(name, _)| ident(name) == *id).context("missing fixture library")?;
        resolver.host_tools(&mut rustc, dep, false)?;
    }
    rustc.args(["--target", TARGET, "--edition=2024", "--crate-name", "driver_compare", "-O", "-L", &search(dir)]);
    if debug_assertions {
        rustc.arg("-Cdebug-assertions=yes");
    }
    for arg in externs(dir, libraries) {
        rustc.arg("--extern").arg(arg);
    }
    checked(rustc.arg(source).arg("-o").arg(&executable))?;
    let out = Command::new(&executable).output()?;
    ensure!(
        out.status.success() && !out.stdout.is_empty(),
        "failed byte fixture {}: {}",
        source.display(),
        String::from_utf8_lossy(&out.stderr)
    );
    ensure!(Command::new(&executable).output()? == out, "unstable byte fixture {}", source.display());
    Ok(out)
}

pub(super) const BOUNDS_PREFIXES: [&str; 4] = ["index out of bounds", "range end", "range start", "slice index"];
pub(super) const INSERTION_FAILURES: [&str; 4] = [
    "expected 1 to be <= 0\n",
    "expected 4 to be <= 3\n",
    "expected 18446744073709551615 to be <= 3\n",
    "rejected before bounds check\n",
];
pub(super) const ASSERTION_PREFIXES: [&str; 4] =
    ["assertion `left == right` failed", "assertion `left != right` failed", "assertion failed: ", "compared "];

// The backtrace hint belongs to Rust's panic hook. Keep the complete
// assertion text, operands, terminating newline and user message.
pub(super) fn assertion_payload(payload: &str) -> &str {
    let hint = "note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n";
    payload.strip_suffix(hint).unwrap_or(payload)
}

// The location changes after projection and the panic header includes
// a process-specific thread id. Compare the diagnostics after the header
// (including the offending index) and require the panic exit code.
pub(super) fn failure_messages(dir: &Path, count: usize, prefixes: &[&str]) -> Result<Vec<String>> {
    (0..count)
        .map(|i| {
            let run = || -> Result<String> {
                let out = Command::new(dir.join("fixture")).arg(i.to_string()).env("RUST_BACKTRACE", "0").output()?;
                ensure!(out.status.code() == Some(101) && out.stdout.is_empty(), "panic case {i}: {out:?}");
                let message = String::from_utf8(out.stderr)?;
                let (header, payload) = message.trim_start().split_once('\n').context("missing bounds failure")?;
                ensure!(
                    header.starts_with("thread 'main' ") && header.contains("panicked at "),
                    "not a panic: {message}"
                );
                ensure!(prefixes.iter().any(|s| payload.starts_with(s)), "unexpected panic {message}");
                Ok(payload.to_owned())
            };
            let out = run()?;
            ensure!(out == run()?, "unstable diagnostics in case {i}");
            Ok(out)
        })
        .collect()
}

fn units(graph: &Graph) -> Result<Value> {
    let mut units = json!({});
    for name in &graph::order(graph) {
        let p = &graph[name];
        let key = ident(name);
        ensure!(units[&key].is_null(), "ambiguous library {key}");
        units[key] = json!({
            "package_id":p.package_id, "features":p.features,
            "original_sha256":crate::emit::hash(&p.src).with_context(||format!("source of {name} at {}",p.src.display()))?, "profile":p.profile["name"]
        });
    }
    Ok(units)
}

fn initial_edits(src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<Vec<Value>> {
    r.supply_tests(id, p)?;
    let rows = r.discover(id, p, src)?;
    let change = super::super::super::apply(src, id, p, r, &rows)?.context("missing byte provider")?;
    let rows = r.discover(id, p, src)?;
    let inputs = crate::borrow_input::apply(src, id, p, r, &rows, std::slice::from_ref(&change))?
        .context("missing borrowed inputs")?;
    ensure!(inputs["parameters"] == 13, "missing selected generic byte inputs: {inputs}");
    Ok(vec![change, inputs])
}

fn slice_defaults(src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<()> {
    let rows = r.discover(id, p, src)?;
    let defaults = crate::defaults::apply(src, id, p, r, &rows)?;
    ensure!(defaults["files"][0]["methods"].as_array().is_some_and(|m| m.len() == 59), "review slice defaults");
    Ok(())
}

fn word_search(src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<Value> {
    let rows = r.discover(id, p, src)?;
    let edit = crate::word_cursor::apply(src, id, p, r, &rows)?.context("missing inverse byte searches")?.report;
    ensure!(
        edit["native_reads"][0]["obligations"].as_array().is_some_and(|a| a.len() == 10),
        "expected both exact results and all eight load obligations"
    );
    let ops = &edit["files"][0]["operations"];
    ensure!(
        ops["word"] == 4 && ops["unaligned"] == 1 && ops["read"] == 2 && ops["input"] == 4 && ops["helper"] == 4,
        "review scalar search operations {ops}"
    );
    let tail = &edit["scalar_tails"][0];
    ensure!(
        tail["first_at_least"] == 128 && tail["release_calls"] == 2 && tail["test_calls"] == 4,
        "missing scalar suffix, dispatch or fallback sites: {tail}"
    );
    Ok(edit)
}

fn provider_edits(src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<Vec<Value>> {
    let mut changes = initial_edits(src, id, p, r)?;
    slice_defaults(src, id, p, r)?;
    changes.push(word_search(src, id, p, r)?);
    changes.push(crate::byte_machine::project_validation(src, id, p, r)?);
    Ok(changes)
}

fn labels_with_views(
    root: &Path,
    graph: &Graph,
    order: &[String],
    r: &Resolver<'_>,
    original: &Path,
    projected: &Path,
    scope: Scope<'_>,
) -> Result<BTreeMap<String, String>> {
    let provider = graph::root_key(graph, "bstr@1.13.1")?;
    ensure!(graph[&provider].features == ["alloc", "std"], "unexpected bstr features");
    let mut affected = BTreeSet::new();
    let mut labels = BTreeMap::new();
    let mut changed = BTreeSet::new();
    let mut checked_clients = BTreeMap::new();
    let mut shared_arrays = BTreeSet::new();
    for name in order {
        let p = &graph[name];
        let id = ident(name);
        let mut build = crate::compare::reference_library(original, &search(original), &id, p, r)?;
        crate::script::archive::reference_link(p, original, &mut build)?;
        checked(&mut build)?;
        // Exercise the independent generic byte-key provider with the
        // same feature resolution as the application and its PE clients.
        let keys = name == "bald-input-cache-index";
        if name != &provider && !keys && p.deps.is_disjoint(&affected) {
            let lib = format!("lib{id}.rlib");
            fs::hard_link(original.join(&lib), projected.join(&lib))?;
            labels.insert(name.clone(), format!("//reference/{id}"));
            continue;
        }
        // Preserve relative include_str! and include_bytes! inputs even for
        // a client that also reads a file from a different workspace member.
        let stage = crate::resources::snapshot(p, &root.join("byte_views").join(&id))?;
        let src = stage.src.clone();
        let label = format!("//{}", src.parent().unwrap().strip_prefix(root)?.display());
        let edits = if name == &provider {
            provider_edits(&src, &id, p, r)?
        } else if keys {
            let rows = r.discover(&id, p, &src)?;
            let input = crate::borrow_input::apply(&src, &id, p, r, &rows, &[])?.context("missing byte keys")?;
            ensure!(
                input["parameters"] == 3
                    && input["forwarded"] == 2
                    && input["indices"] == 1
                    && input["key_parameters"] == 3,
                "changed input cache key signatures {input}"
            );
            vec![input]
        } else {
            let rows = r.discover(&id, p, &src)?;
            if crate::shared_array::candidate(&rows) {
                let edit = crate::shared_array::apply(&src, &id, p, r, &rows)?;
                eprintln!("shared array conversions in {name}: {}", edit["sites"]);
                shared_arrays.insert(name.clone());
                vec![edit]
            } else {
                vec![]
            }
        };
        if overlay::apply((root, &labels), &src, &id, p, r, (None, None), &edits)
            .with_context(|| format!("byte metadata for {name}"))?
            .is_some()
        {
            eprintln!("byte view client edits in {name}");
            changed.insert(name.clone());
        }
        checked(&mut crate::compare::reference_library(projected, &search(projected), &id, &stage, r)?)?;
        crate::resources::verify(&stage)?;
        if downstream::CLIENTS.iter().any(|(client, _)| client == name) {
            checked_clients.insert(name.clone(), stage);
        }
        labels.insert(name.clone(), label);
        affected.insert(name.clone());
        if affected.len().is_multiple_of(100) {
            eprintln!("{} libraries checked through {name}", affected.len());
        }
    }
    ensure!(
        !affected.contains("bald-version-script-exact") || shared_arrays.contains("bald-version-script-exact"),
        "the release index did not exercise the shared slice rule"
    );
    if scope != Scope::Release {
        ensure!(
            affected.contains(&provider) && (affected.len() == 1) == (scope == Scope::Direct),
            "unexpected byte client closure"
        );
        return Ok(labels.into_iter().map(|(key, label)| (ident(&key), label)).collect());
    }
    for name in [
        "bald-symbol-pattern",
        "bald-script",
        "bald-script-file-match",
        "bald-script-sections",
        "bald-script-parse",
        "bald-script-parse-selectors",
        "bald-script-pattern-order",
        "bald-script-claim",
        "bald-version-script",
        "bald-version-script-lex",
        "bald-version-script-parse",
        "bald-version-script-quoted",
        "bald-version-collating",
        "bald-version-wildcards",
        "bald-version-script-exact",
        "bald-coff-tail-merge",
        "bald-pe-export",
        "bald-pe-import",
        "bald-coff-archive",
        "bald-pe-definition",
        "bald-pe-definition-types",
        "bald-pe-implib",
        "bald-pe-implib-names",
        "bald-pe-export-request",
        "bald-pe-write-types",
        "bald-pe-dll-import",
    ] {
        ensure!(affected.contains(name), "untested byte consumer {name}");
    }
    // A unit test may import a sibling library compiled later in the
    // application order. Finish both graphs before compiling test targets.
    let tests = downstream::compare(graph, &checked_clients, (original, projected), r)?;
    eprintln!(
        "{} Rust libraries in byte-string graph, {} clients edited, {tests} unit tests",
        affected.len(),
        changed.len()
    );
    Ok(labels.into_iter().map(|(key, label)| (ident(&key), label)).collect())
}

pub(super) fn release_graph() -> Result<Graph> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let roots = ["bald".into()];
    let flags = ["--release".into()];
    let (mut graph, _) = graph::reach(repo, &roots, &flags)?;
    let check = crate::script::collect(repo, &mut graph, &roots, false, &flags)?;
    ensure!(check["successful"] == true, "Cargo application check failed");
    Ok(graph)
}

#[test]
#[ignore = "checks the byte-string layer of all release application libraries with rustc-dev"]
fn application_metadata() -> Result<()> {
    let graph = release_graph()?;
    let tmp = tempfile::tempdir()?;
    // A test module can use a temporary projected view even when the
    // release library has no such call. Resolve both before generating
    // the shared snapshot that Cargo will use for the two units.
    let requested: Vec<String> = match std::env::var_os("BALD_BYTE_UNIT_TESTS") {
        Some(names) => serde_json::from_str(names.to_str().context("invalid unit test names")?)?,
        None => vec![],
    };
    let tests = graph.keys().filter(|key| requested.contains(&ident(key))).cloned().collect::<BTreeSet<_>>();
    ensure!(
        tests.iter().map(|name| ident(name)).collect::<BTreeSet<_>>().into_iter().eq(requested),
        "expected sorted distinct application unit tests"
    );
    let changed = check_metadata(&graph, tmp.path(), &tests)?;
    ensure!(changed.len() == 18, "review release byte edits");
    Ok(())
}

fn check_metadata(graph: &Graph, root: &Path, tests: &BTreeSet<String>) -> Result<BTreeSet<String>> {
    let order = graph::order(graph);
    eprintln!("{} eligible release libraries", order.len());
    let r = Resolver::new(graph)?;
    let provider = graph::root_key(graph, "bstr@1.13.1")?;
    let mut affected = BTreeSet::from([provider.clone()]);
    loop {
        let previous = affected.len();
        for (name, p) in graph {
            if p.binaries.is_empty() && !p.deps.is_disjoint(&affected) {
                affected.insert(name.clone());
            }
        }
        if previous == affected.len() {
            break;
        }
    }
    let order = order.into_iter().filter(|n| affected.contains(n)).collect::<Vec<_>>();
    ensure!(order.len() == affected.len(), "incomplete application closure");
    let application = graph.contains_key("bald");
    ensure!(order.len() == if application { 1030 } else { 276 }, "review byte graph");
    ensure!(tests.is_subset(&affected), "requested test is not a byte client");
    ensure!(graph.values().filter(|p| p.deps.contains(&provider)).count() == 47, "review direct byte clients");
    let mut checked = graph.clone();
    let mut changed = BTreeSet::new();
    let mut imports = BTreeMap::new();
    let mut provider_info: Option<(String, vector::Queries)> = None;
    let mut inputs = BTreeMap::new();
    // Resolve against one unmodified release graph, then build all the
    // new metadata in a fresh graph. Include the selected unit test
    // configurations in the same edit plan as the normal library.
    for name in &order {
        let p = &graph[name];
        let id = ident(name);
        let stage = crate::resources::snapshot(p, &root.join(&id))?;
        if *name == provider {
            let edits = provider_edits(&stage.src, &id, p, &r)?;
            let details = &edits[0]["details"];
            let family = details["family"].as_str().context("missing byte provider")?;
            let mut keys: super::vector::Queries = serde_json::from_value(details.clone())?;
            keys.select_receiver(&edits)?;
            provider_info = Some((family.to_owned(), keys));
            inputs = serde_json::from_value(edits[1]["shared_inputs"].clone())?;
        } else {
            let mut plan = consumer::Plan::with_inputs(inputs.clone());
            let (family, keys) = provider_info.as_ref().context("missing byte provider")?;
            let rows = r
                .byte_strings(&id, p, &stage.src, false, "client")
                .with_context(|| format!("checking original {name}"))?;
            plan.add(&stage.src, &rows, family, keys).with_context(|| format!("inspecting {name}"))?;
            let both = tests.contains(name);
            if both {
                let (other, scope) = crate::test_scope::TestScope::inspect(&id, p, &r, || {
                    r.byte_strings(&id, p, &stage.src, true, "client")
                })
                .with_context(|| format!("original test inputs for {name}"))?;
                ensure!(scope.missing.is_empty(), "missing original test inputs for {name}");
                plan.add(&stage.src, &other.context("no test evidence")?, family, keys)?;
            }
            let alias = p.deps.contains(&provider).then(|| p.extern_name(&provider));
            let prior =
                plan.imports(family, alias.as_deref(), both, |test| r.byte_unused(&id, p, &stage.src, test, false))?;
            let files =
                plan.rewrite(&stage.src, family, alias.as_deref()).with_context(|| format!("projecting {name}"))?;
            if !files.is_empty() {
                changed.insert(name.clone());
                imports.insert(name.clone(), (prior, files));
                eprintln!("projected {name}");
            }
        }
        checked.insert(name.clone(), stage);
    }
    eprintln!("{} release libraries, {} byte client edits", order.len(), changed.len());
    // Only the locked test inputs are replayed. Use the original package
    // identity to find them, and newly compiled metadata for every import.
    let after = Resolver::for_binding_replay(&checked, &r)?;
    let mut tested = BTreeSet::new();
    let mut helpers = 0;
    for (i, name) in order.iter().enumerate() {
        let p = &graph[name];
        let stage = &checked[name];
        let id = ident(name);
        if let Some((prior, mut files)) = imports.remove(name) {
            prior.clean(&stage.src, &mut files, |test| after.byte_unused(&id, p, &stage.src, test, false))?;
        }
        after.check_lints(&id, p, &stage.src, false).with_context(|| format!("checking projected {name}"))?;
        if tests.contains(name) {
            after.check_lints(&id, p, &stage.src, true).with_context(|| format!("checking projected {name} tests"))?;
            helpers += usize::from(r.test_evidence(p)?.is_some());
            tested.insert(name.clone());
            eprintln!("checked {name} in both configurations");
        }
        crate::resources::verify(stage)?;
        if (i + 1).is_multiple_of(100) {
            eprintln!("{} projected libraries checked", i + 1);
        }
    }
    eprintln!("checked all {} affected libraries in release mode", order.len());
    ensure!(tested == *tests, "missing direct byte test configuration");
    eprintln!("{} test configurations, {helpers} supplemental graphs", tested.len());
    if application && let Some(path) = std::env::var_os("BALD_BYTE_PROGRAM") {
        // Supply the exact rechecked inputs, including relative resources,
        // to Cargo in a private build of the whole executable.
        let out = PathBuf::from(path);
        fs::create_dir(&out)?;
        let mut records = units(graph)?;
        for name in changed.iter().chain([&provider]) {
            let id = ident(name);
            let root = root.join(&id);
            let dest = out.join(&id);
            crate::emit::copy(&root, &dest)?;
            let digest = crate::emit::hash(&dest)?;
            ensure!(digest == crate::emit::hash(&root)?, "byte export changed for {id}");
            records[&id]["projection"] = json!({
                "original":graph[name].src,
                "source":checked[name].src.strip_prefix(&root)?,
                "projected_sha256":digest,
            });
        }
        let app = &graph["bald"];
        ensure!(app.binaries.len() == 1, "expected one application binary");
        records["bald"] = json!({"package_id":app.package_id,"features":app.features,
            "original_sha256":crate::emit::hash(&app.src)?,"profile":app.profile["name"]});
        let configurations = tested.iter().map(|name| ident(name)).collect::<BTreeSet<_>>();
        crate::save_json(
            &out.join("units.json"),
            &json!({"target":TARGET,"units":records,"test_configurations":configurations}),
        )?;
    }
    Ok(changed)
}

fn release_family(extra: &[&str]) -> Result<Graph> {
    // Select after feature unification. Passing just the client names to
    // Cargo would for example omit the application's bytemuck derives.
    let mut graph = release_graph()?;
    let mut roots = downstream::cohort(&graph)?;
    roots.extend(
        ["bald-coff-archive", "bald-pe-definition", "bald-pe-dll-import", "bald-input-cache-index"].map(String::from),
    );
    for name in extra {
        roots.push(graph::root_key(&graph, name)?);
    }
    let needed = graph::closure(&graph, &roots)?;
    graph.retain(|k, _| needed.contains(k));
    ensure!(graph::order(&graph).len() == graph.len(), "incomplete Rust fixture closure");
    Ok(graph)
}

#[test]
#[ignore = "requires all locked release dependencies, upstream test metadata and rustc-dev"]
fn byte_overlay_vs_original_rust() -> Result<()> {
    drivers(Scope::Release)
}

#[test]
#[ignore = "checks the direct drivers against the selected provider and its locked dependencies"]
fn selected_byte_drivers() -> Result<()> {
    drivers(Scope::Direct)
}

fn client_imports(names: &[String]) -> Result<BTreeSet<&'static str>> {
    let mut selected = BTreeSet::new();
    let mut libraries = BTreeSet::new();
    ensure!(!names.is_empty(), "missing byte client name");
    for name in names {
        ensure!(selected.insert(name), "duplicate byte client {name}");
        let &(_, imports, _) =
            CASES.iter().find(|(id, _, _)| name == id).with_context(|| format!("unknown byte client {name}"))?;
        ensure!(imports != ["bstr"], "use the standalone probe for {name}");
        libraries.extend(imports.iter().copied());
    }
    Ok(libraries)
}

#[test]
fn only_known_application_clients_can_request_a_smaller_closure() {
    for list in [vec![], vec!["missing"], vec!["byte_ranges"], vec!["symbol_patterns", "symbol_patterns"]] {
        assert!(client_imports(&list.into_iter().map(String::from).collect::<Vec<_>>()).is_err());
    }
    let libs = client_imports(&["symbol_patterns".into(), "version_tokens".into()]).unwrap();
    assert!(libs.contains("bald_symbol_pattern") && libs.contains("bald_version_script_lex") && libs.contains("bstr"));
}

#[test]
#[ignore = "compares selected application drivers with the actual Cargo release features"]
fn requested_byte_clients() -> Result<()> {
    let names = match std::env::var("BALD_BYTE_CASES") {
        Ok(value) => serde_json::from_str::<Vec<String>>(&value)?,
        Err(std::env::VarError::NotPresent) => vec!["raw_symbols".into(), "symbol_storage".into()],
        Err(error) => return Err(error.into()),
    };
    drivers(Scope::Clients(&names))
}

pub(super) fn direct_graph(translator: &Path) -> Result<Graph> {
    let repo = translator.ancestors().nth(3).unwrap();
    let mut graph = graph::load(repo, &["bstr@1.13.1".into()], false, &["--release".into()])?;
    // Cargo metadata also describes unselected workspace members.
    let provider = graph::root_key(&graph, "bstr@1.13.1")?;
    let needed = graph::closure(&graph, &[provider])?;
    graph.retain(|k, _| needed.contains(k));
    let dep = graph::root_key(&graph, "memchr")?;
    ensure!(
        graph.len() == 2 && graph[&dep].features == ["alloc", "default", "std"],
        "review selected byte graph {needed:?} and memchr features {:?}",
        graph[&dep].features
    );
    Ok(graph)
}

pub(super) fn original_libraries(dir: &Path, graph: &Graph, r: &Resolver<'_>) -> Result<()> {
    for key in graph::order(graph) {
        let p = &graph[&key];
        let mut build = crate::compare::reference_library(dir, &search(dir), &ident(&key), p, r)?;
        crate::script::archive::reference_link(p, dir, &mut build)?;
        checked(&mut build)?;
    }
    Ok(())
}

fn drivers(scope: Scope<'_>) -> Result<()> {
    let translator = Path::new(env!("CARGO_MANIFEST_DIR"));
    let (graph, export) = match scope {
        Scope::Release => (release_family(&[])?, "BALD_BYTE_DRIVERS"),
        Scope::Clients(names) => {
            // Resolve all features in the application first. A client can
            // need features selected through an unrelated release root.
            let imports = client_imports(names)?;
            let mut graph = release_graph()?;
            let roots: Vec<_> = graph.keys().filter(|k| imports.contains(ident(k).as_str())).cloned().collect();
            ensure!(roots.len() == imports.len(), "unresolved byte client imports");
            let needed = graph::closure(&graph, &roots)?;
            graph.retain(|k, _| needed.contains(k));
            ensure!(graph::order(&graph).len() == graph.len(), "incomplete byte client closure");
            (graph, "BALD_BYTE_CLIENTS")
        }
        Scope::Direct => {
            let graph = direct_graph(translator)?;
            (graph, "BALD_BYTE_DIRECT")
        }
    };
    // The isolated audit requests the actual checked driver from the
    // byte pass. No second translation or edits in the audit script.
    let output = std::env::var_os(export).map(PathBuf::from);
    let mut records = json!({"target":TARGET,"units":units(&graph)?,"cases":{}});
    if let Some(dir) = &output {
        fs::create_dir(dir)?;
    }
    let order = graph::order(&graph);
    let r = Resolver::for_translation(&graph, &order)?;
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let [original, projected, src] = ["original", "projected", "src"].map(|s| root.join(s));
    for dir in [&original, &projected, &src] {
        fs::create_dir(dir)?;
    }
    let labels = labels_with_views(root, &graph, &order, &r, &original, &projected, scope)?;
    let mut direct = 0;
    for &(fixture, libs, lines) in CASES {
        if libs == ["bstr"] {
            direct += 1;
        } else if scope == Scope::Direct {
            continue;
        }
        if let Scope::Clients(names) = scope
            && !names.iter().any(|name| name == fixture)
        {
            continue;
        }
        let source = translator.join("fixtures").join(format!("{fixture}.rs"));
        let source_hash = crate::reports::digest(&source)?;
        let before = check_case(&original, libs, &source, &graph, &r)?;
        let client = src.join("main.rs");
        fs::copy(&source, &client)?;
        let linked = libs.iter().map(|&id| (id, labels[id].as_str())).collect::<Vec<_>>();
        let args = externs(&original, libs);
        crate::forward::client(root, &linked, &args, &search(&original), &src, &r)?;
        if fixture == "cache_keys" {
            let calls = fs::read_to_string(&client)?;
            assert!(calls.contains("index.get::<&[u8]>"));
            assert!(calls.contains("index.contains_key::<&str>"));
            assert_eq!(calls.matches("index.get(&*(unique))").count(), 2);
        }
        if fixture == "byte_ascii" {
            let calls = fs::read_to_string(&client)?;
            assert!(calls.contains("<[u8] as ByteSlice>::is_ascii(bytes)"));
            assert!(calls.contains("ByteSlice::is_ascii(&storage)"));
        }
        if fixture == "byte_result_text" {
            assert_eq!(fs::read_to_string(&client)?.matches("mod __bald_quoted").count(), 2);
        }
        if fixture == "byte_text_cast" {
            let calls = fs::read_to_string(&client)?;
            assert_eq!(calls.matches("::__BaldBorrowedText").count(), 10);
            assert_eq!(calls.matches("other.to_str_unchecked()").count(), 1);
            assert_eq!(calls.matches("keep(bytes, &mut once)").count(), 1);
            assert_eq!(
                digest_bytes(&before.stdout),
                "5f2a13b4a29425f1ed6fdd0d0db1130dac8301b44ae791b34cd33fc724ed7ae3"
            );
        }
        let after = check_case(&projected, libs, &client, &graph, &r)?;
        let mut assertions = Vec::new();
        if fixture == "byte_index_calls" {
            let prefixes = BOUNDS_PREFIXES;
            assert_eq!(failure_messages(&original, 10, &prefixes)?, failure_messages(&projected, 10, &prefixes)?);
        } else if fixture == "byte_insertions" {
            let errors = failure_messages(&original, 4, &INSERTION_FAILURES)?;
            assert_eq!(errors, failure_messages(&projected, 4, &INSERTION_FAILURES)?);
            assertions = errors.iter().map(|s| assertion_payload(s).to_owned()).collect();
            assert_eq!(assertions, INSERTION_FAILURES);
        } else if fixture == "byte_assertions" {
            let prefixes = ASSERTION_PREFIXES;
            let errors = failure_messages(&original, 8, &prefixes)?;
            ensure!(errors[..6].iter().all(|s| s.contains(r#""\xffx\0""#)), "expected escaped invalid bytes");
            ensure!(errors[6].starts_with("assertion failed: value == *word"), "missing original expression");
            assert_eq!(errors, failure_messages(&projected, 8, &prefixes)?);
            assertions = errors.iter().map(|s| assertion_payload(s).to_owned()).collect();
            for (dir, input) in [(&original, &source), (&projected, &client)] {
                for i in 8..11 {
                    let out = Command::new(dir.join("fixture")).arg(i.to_string()).output()?;
                    ensure!(
                        out.status.success() && out.stdout.is_empty() && out.stderr.is_empty(),
                        "debug assertion ran"
                    );
                }
                // Only the driver enables its debug assertions. All
                // library units keep the same release configuration.
                assert_eq!(before, check_profile(dir, libs, input, &graph, &r, true)?);
            }
            let enabled = failure_messages(&original, 11, &prefixes)?;
            assert_eq!(enabled, failure_messages(&projected, 11, &prefixes)?);
            assert_eq!(enabled[8], errors[6]);
            assert_eq!(enabled[10], errors[4]);
        }
        ensure!(
            before == after,
            "{fixture} differs at byte {:?}",
            before.stdout.iter().zip(&after.stdout).position(|(a, b)| a != b)
        );
        ensure!(before.stdout.iter().filter(|&&c| c == b'\n').count() == lines, "changed {fixture} coverage");
        let warnings = if fixture == "version_words" { 300 } else { 0 };
        ensure!(before.stderr.iter().filter(|&&c| c == b'\n').count() == warnings, "changed {fixture} warnings");
        ensure!(crate::reports::digest(&source)? == source_hash, "changed byte driver {fixture}");
        if let Some(dir) = &output {
            fs::copy(&client, dir.join(format!("{fixture}.rs")))?;
            fs::write(dir.join(format!("{fixture}.out")), &before.stdout)?;
            fs::write(dir.join(format!("{fixture}.err")), &before.stderr)?;
            records["cases"][fixture] = json!({
                "libraries":libs, "source":source_hash, "client":crate::reports::digest(&client)?,
                "stdout":digest_bytes(&before.stdout),"stderr":digest_bytes(&before.stderr),"rows":lines,"warnings":warnings,
                "assertions": assertions,
            });
        }
        eprintln!("{fixture}: {lines} rows, {warnings} warning lines {}", digest_bytes(&before.stdout));
    }
    ensure!(direct == 25, "review direct byte coverage");
    ensure!(units(&graph)? == records["units"], "original Rust graph changed");
    if let Some(dir) = output {
        crate::save_json(&dir.join("reference.json"), &records)?;
    }
    Ok(())
}
