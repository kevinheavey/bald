//! Run the front end independently of Bazel proofs, retaining per-crate errors.
use crate::graph::{self, Graph, ident};
use anyhow::{Result, ensure};
use serde_json::json;
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
    process::Command,
};

// The writer and invocation manifest must always cover the same files.
pub(crate) const HELPER_REPORTS: &[(&str, &str)] = &[
    (crate::vectors::NAME, "vector-probe.json"),
    (crate::forward::NAME, "dispatch-probe.json"),
    (crate::system::NAME, "system-probe.json"),
    (crate::cpu::NAME, "cpu-probe.json"),
    (crate::linux::NAME, "linux-probe.json"),
    (crate::volatile::NAME, "volatile-probe.json"),
    (crate::command::NAME, "command-probe.json"),
    (crate::process_inputs::NAME, "process-inputs-probe.json"),
    (crate::byte_store::NAME, "byte-store-probe.json"),
    (crate::byte_machine::operations::NAME, "byte-operations-probe.json"),
    (crate::rename::NAME, "rename-probe.json"),
    (crate::errno::NAME, "errno-probe.json"),
    (crate::initialized::methods::NAME, "initialized-probe.json"),
    (crate::path_prefix::NAME, "prefix-probe.json"),
    (crate::buffers::NAME, "buffer-probe.json"),
    (crate::slice_ptr::NAME, "slice-pointer-probe.json"),
    (crate::join::NAME, "join-probe.json"),
    (crate::bridge::exports::NAME, "exports-probe.json"),
];

fn helper_report(name: &str) -> Result<&'static str> {
    HELPER_REPORTS
        .iter()
        .find_map(|&(id, file)| (id == name).then_some(file))
        .ok_or_else(|| anyhow::anyhow!("unknown generated library {name}"))
}

// The Cargo plan still accounts for both libraries. A Rust-only edge
// belongs to rust_library in the generated build. Its independent Rattle
// probe must not decide whether this caller can reach Rattle MIR.
pub(crate) fn target_graph<'a>(
    root: &Path,
    graph: &'a Graph,
    labels: &BTreeMap<String, String>,
) -> Result<std::borrow::Cow<'a, Graph>> {
    use crate::cpu::leaf::MANIFEST;
    use anyhow::Context;
    let mut target = std::borrow::Cow::Borrowed(graph);
    for (name, label) in labels {
        let path = root.join(label.trim_start_matches("//")).join(MANIFEST);
        if !path.try_exists()? {
            continue;
        }
        let dir = crate::support::checked_package(root, label, &ident(name))?;
        let module: serde_json::Value = serde_json::from_slice(&std::fs::read(path)?)?;
        let dep = &module["host"]["dependency"];
        if dep.is_null() {
            continue;
        }
        let key = dep["package"].as_str().context("missing native dependency")?;
        let p = graph.get(name).context("missing importing crate")?;
        let library = graph.get(key).context("unknown native dependency")?;
        let checks = dep["native_only"]["checks"].as_array().context("missing Rust-only checks")?;
        let build = std::fs::read_to_string(dir.join("BUILD.bazel"))?;
        ensure!(
            p.deps.difference(&p.test_deps).eq(std::iter::once(key))
                && dep["package_id"] == library.package_id
                && dep["features"] == json!(library.features)
                && checks.len() == 2
                && checks[0]["test"] == false
                && checks[1]["test"] == true
                && checks.iter().all(|c| ["mir_sha256", "namespaces_sha256"].iter().all(|&field| c[field]
                    .as_str()
                    .is_some_and(|s| s.len() == 64 && s.bytes().all(|c| c.is_ascii_hexdigit()))))
                && !build.contains(labels.get(key).context("missing native library label")?)
                && build.contains("deps = [\":cpu_module_dep\"]"),
            "inconsistent Rust-only dependency of {name}"
        );
        target.to_mut().get_mut(name).unwrap().deps.remove(key);
    }
    Ok(target)
}

pub fn run(
    root: &Path,
    toolchain: &Path,
    graph: &Graph,
    order: &[String],
    labels: &BTreeMap<String, String>,
    output: &Path,
) -> Result<()> {
    let target = target_graph(root, graph, labels)?;
    with_exports(root, toolchain, &target, order, labels, output, None)
}

pub fn with_exports(
    root: &Path,
    toolchain: &Path,
    graph: &Graph,
    order: &[String],
    labels: &BTreeMap<String, String>,
    output: &Path,
    exports: Option<&crate::bridge::exports::Artifact>,
) -> Result<()> {
    use crate::bridge::exports::NAME;
    let mut helpers = BTreeMap::<_, BTreeMap<_, _>>::new();
    for (name, label) in labels {
        let dir = root.join(label.trim_start_matches("//"));
        for dep in crate::support::libraries(root, &dir)? {
            helpers.entry(dep.name).or_default().insert(name, dep.label);
        }
    }
    if helpers.is_empty() && exports.is_none() {
        return survey(root, toolchain, graph, order, labels, output, &[]);
    }
    let mut links = labels.clone();
    let mut graph = graph.clone();
    let mut extended = vec![];
    for (name, users) in helpers {
        let label = users.values().next().unwrap();
        ensure!(
            users.values().all(|s| s == label) && !graph.keys().any(|n| ident(n) == name),
            "inconsistent generated dependency {name}"
        );
        links.insert(name.to_string(), label.clone());
        graph.insert(
            name.into(),
            graph::Package {
                src: root.join(label.trim_start_matches("//")).join("src"),
                profile: json!({"debug_assertions":false}),
                edition: "2024".into(),
                ..graph::Package::default()
            },
        );
        for p in users.keys() {
            graph.get_mut(*p).unwrap().deps.insert(name.into());
        }
        extended.push(name.to_owned());
    }
    let mut generated = extended.clone();
    extended.extend_from_slice(order);
    if let Some(exports) = exports {
        ensure!(!graph.keys().any(|key| ident(key) == NAME), "export producer name collision");
        graph.insert(NAME.into(), exports.package(root));
        links.insert(NAME.into(), exports.label.clone());
        extended.push(NAME.into());
        generated.push(NAME.into());
    }
    survey(root, toolchain, &graph, &extended, &links, output, &generated)
}

fn survey(
    root: &Path,
    toolchain: &Path,
    graph: &Graph,
    order: &[String],
    labels: &BTreeMap<String, String>,
    output: &Path,
    helpers: &[String],
) -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let lib = "core,os,access,heap,global,alloc,std";
    let mut base = Vec::new();
    for name in lib.split(',') {
        let path = toolchain.join(format!("bazel-bin/library/{name}/{name}.rti"));
        ensure!(
            path.is_file() && path.with_extension("rtc").is_file(),
            "build //library/std first: missing {}",
            path.display()
        );
        base.push(path);
    }
    let mut environments = BTreeMap::new();
    for name in order {
        let Some(label) = labels.get(name) else { continue };
        let dir = root.join(label.trim_start_matches("//"));
        let env = if dir.join("contract-env.json").is_file() {
            serde_json::from_slice(&std::fs::read(dir.join("contract-env.json"))?)?
        } else {
            crate::emit::crate_env(&dir.join("src"), &graph[name])?
        };
        environments.insert(name, env);
    }
    let mut passed = BTreeSet::new();
    let mut results = BTreeMap::new();
    for name in order {
        let p = &graph[name];
        if !p.deps.is_subset(&passed) {
            let status = json!({"stage":"blocked","dependencies":p.deps.difference(&passed).collect::<Vec<_>>()});
            if helpers.contains(name) && name == crate::bridge::exports::NAME {
                crate::save_json(&output.join(helper_report(name)?), &json!({"label":labels[name],"status":status}))?;
            } else {
                results.insert(name, status);
            }
            continue;
        }
        let Some(label) = labels.get(name) else {
            ensure!(!p.blockers.is_empty(), "missing generated label for {name}");
            results.insert(name, json!({"stage":"generation","diagnostic":p.blockers}));
            continue;
        };
        let deps = graph::closure(graph, std::slice::from_ref(name))?;
        let mut inputs = base.clone();
        for d in order.iter().filter(|d| *d != name && deps.contains(*d)) {
            inputs.push(tmp.path().join(format!("{d}.rti")));
        }
        let dir = root.join(label.trim_start_matches("//"));
        // A nested module may carry contracts with a Rust root.
        let src = if !p.binaries.is_empty() {
            dir.join("src/main.rs")
        } else {
            dir.join(if dir.join("src/lib.rs").is_file() { "src/lib.rs" } else { "src/lib.rt" })
        };
        let mut status = json!({"stage":"passed MIR"});
        for (step, ext) in [("interface", "rti"), ("mir", "mir")] {
            let mut cmd = Command::new(toolchain.join("build/rattle"));
            cmd.arg(step)
                .arg("--crate-name")
                .arg(ident(name))
                .arg("--output")
                .arg(tmp.path().join(format!("{name}.{ext}")))
                .args(["--library-crates", lib, "--threads", "1"]);
            if step == "interface" {
                cmd.arg("--codegen-output").arg(tmp.path().join(format!("{name}.rtc")));
            }
            for dep in &deps {
                cmd.arg("--edition").arg(format!("{}/{}", ident(dep), graph[dep].edition));
                if graph[dep].profile["debug_assertions"] == false {
                    cmd.arg("--no-debug-assertions").arg(ident(dep));
                }
                for (k, v) in &environments[dep] {
                    cmd.arg("--env").arg(format!("{}/{k}={v}", ident(dep)));
                }
                for feature in &graph[dep].features {
                    cmd.arg("--feature").arg(format!("{}/{}", ident(dep), feature));
                }
            }
            for path in &inputs {
                cmd.arg("--interface").arg(path).arg("--codegen-interface").arg(path.with_extension("rtc"));
            }
            let proc = cmd.arg(&src).output()?;
            if !proc.status.success() {
                let msg = format!("{}{}", String::from_utf8_lossy(&proc.stderr), String::from_utf8_lossy(&proc.stdout));
                eprintln!("{name} {step}: {}", msg.lines().next().unwrap_or("compiler exited"));
                status = json!({"stage":step,"diagnostic":msg.lines().collect::<Vec<_>>(),"label":label});
                break;
            }
        }
        if status["stage"] == "passed MIR" {
            passed.insert(name.clone());
            if dir.join(crate::bindings::MANIFEST).try_exists()? {
                let manifest = serde_json::from_slice(&std::fs::read(dir.join(crate::bindings::MANIFEST))?)?;
                status = json!({"stage":crate::bindings::provider_stage(&manifest)?,"mir":true,"label":label});
            }
        }
        if helpers.contains(name) {
            let file = helper_report(name)?;
            crate::save_json(&output.join(file), &json!({"label":label,"status":status}))?;
            if name != crate::bridge::exports::NAME {
                ensure!(passed.contains(name), "generated library {name} failed: {status}");
            }
            continue;
        }
        results.insert(name, status);
    }
    let mut summary = BTreeMap::<_, BTreeMap<_, usize>>::new();
    for (name, item) in &results {
        let group = if graph[*name].external { "external" } else { "workspace" };
        *summary.entry(group).or_default().entry(item["stage"].as_str().unwrap()).or_default() += 1;
    }
    println!("MIR survey {}", json!(summary));
    crate::save_json(&output.join("summary.json"), &json!(summary))?;
    let path = output.join("probes.json");
    crate::save_json(&path, &json!(results))?;
    let extra = helpers.len();
    ensure!(results.len() + extra == order.len(), "incomplete probe accounting");
    let successful = results.values().filter(|item| item["stage"] == "passed MIR").count();
    let bindings = results.values().filter(|item| item["stage"] == crate::bindings::STAGE).count();
    let partial = results.values().filter(|item| item["stage"] == crate::bindings::PARTIAL).count();
    println!(
        "Among {} generated packages, {successful} passed MIR. Native interfaces {bindings}, partial bindings {partial}. Diagnostics in {}",
        results.len(),
        path.display()
    );
    ensure!(passed.len() == order.len(), "some probes failed or were blocked");
    Ok(())
}
