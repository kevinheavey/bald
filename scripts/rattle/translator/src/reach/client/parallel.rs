//! Opt-in experiment only. A completed release capture still has to
//! refuse the intrinsic. Do not teach compare to accept a failed root,
//! or turn the foreign call in this test into a translation rule.
use super::*;

const WORKER: &str = "bald-parallel-write";
const ROOTS: &[&str] = &[
    WORKER,
    "bald-hash-slots",
    "bald-output-symbols64",
    "bald-output-strtab",
    "bald-layout-merge-types",
    "bald-pdb-msf-write",
    "bald-output-reloc-order",
    "bald-pdb-index",
];

fn read_capture(run: &Path) -> Result<(Value, Value, Value)> {
    let manifest = json_file(run, "invocation.json")?;
    let read = |name: &str| -> Result<Value> {
        let bytes = fs::read(run.join(name))?;
        ensure!(manifest["sha256"][name] == reports::digest_bytes(&bytes), "changed evidence {name}");
        Ok(serde_json::from_slice(&bytes)?)
    };
    let report = read("report.json")?;
    check_cell_observer(&manifest, &report)?;
    let plan = read("plan.json")?;
    let mut requested = ROOTS.to_vec();
    if plan["roots"] != json!(requested) {
        requested.extend(["bald-output-gdb-symbols", "bald-veneer-bins"]);
    }
    let expected =
        ["reach", "bald"].into_iter().chain(requested.iter().copied()).chain(["--release"]).collect::<Vec<_>>();
    ensure!(
        manifest["args"] == json!(expected)
            && manifest["status"] == "failed"
            && manifest["id"].as_str() == run.file_name().and_then(|s| s.to_str())
            && report["validated"] == true
            && report["application"] == "bald"
            && report["flags"] == json!(["--release", "--bin", "bald"])
            && report["scope"] == "selected application only"
            && report["target"] == graph::TARGET
            && plan["target"] == graph::TARGET
            && plan["action"] == "reach"
            && plan["roots"] == json!(requested)
            && plan["cargo_flags"] == report["flags"]
            && plan["scope"] == json!({"application":"bald","report":"report.json","reusable_libraries":false})
            && plan["packages"][WORKER]["blockers"].to_string().contains("unsupported x86_64 operation _mm_prefetch")
            && plan["packages"][WORKER]["eligible"] == false,
        "expected the focused release capture with the explicit inline prefetch refusal"
    );
    Ok((manifest, report, plan))
}

// Keep the helper and all pointer arithmetic. Replace just its body in
// a private snapshot. The audit compiles the original body separately.
fn outline(source: &Path) -> Result<()> {
    let mut text = fs::read_to_string(source)?;
    let prefix = "#[cfg(target_arch = \"x86_64\")]\n#[inline(always)]\nfn prefetch_t0(";
    let start = text.find(prefix).context("missing prefetch")?;
    let rest = &text[start..];
    let (body, helper) = (rest.find('{').unwrap(), rest.find("\n}").unwrap());
    let index = rest.find("pub fn prefetch_read_at<").context("missing indexed helper")?;
    let end = index + rest[index..].find("\n}\n").unwrap() + 3;
    ensure!(
        text.matches(prefix).count() == 1
            && reports::digest_bytes(&rest.as_bytes()[..end])
                == "a47c68d940a6b8c69996a472d20113ee08b80b3cee0475c5cb954d7444115c17",
        "review the changed prefetch helpers"
    );
    text.replace_range(
        start + body + 1..start + helper,
        r#"
    // Research only. The audit verifies the linked body.
    unsafe { bald_audit_prefetch(address) };"#,
    );
    text.push_str("\nunsafe extern \"C\" { fn bald_audit_prefetch(address: *const i8); }\n");
    fs::write(source, text)?;
    Ok(())
}

fn experiment(execute: bool) -> Result<()> {
    let run = PathBuf::from(std::env::var("BALD_WRITE_CAPTURE")?).canonicalize()?;
    let capture = read_capture(&run)?;
    let (_, report, plan) = &capture;
    let flags = serde_json::from_value::<Vec<String>>(report["flags"].clone())?;
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let roots = ["bald".to_owned()];
    let mut graph = graph::reach(repo, &roots, &flags)?.0;
    let requested = serde_json::from_value::<Vec<String>>(plan["roots"].clone())?;
    let selected = graph::closure(&graph, &requested)?;
    ensure!(selected.iter().eq(plan["packages"].as_object().unwrap().keys()), "changed selected closure");
    graph.retain(|name, _| selected.contains(name));
    let scripts = script::collect(repo, &mut graph, &roots, false, &flags)?;
    ensure!(scripts["checked"] == false || scripts["successful"] == true, "missing Cargo inputs");
    let (root, tools) = staging::workspace()?;
    let mut labels = BTreeMap::new();
    for (name, p) in &mut graph {
        let id = ident(name);
        let unit = &report["expected_units"][&id];
        let entry = &plan["packages"][name];
        let library = &report["libraries"][name];
        verify_source(unit, &p.src)?;
        ensure!(
            unit["features"] == json!(p.features)
                && unit["profile"] == p.profile
                && unit["package_id"] == p.package_id
                && unit["build_inputs"] == script::build_inputs(p)?
                && p.aliases_match(unit)
                && entry["dependencies"] == json!(p.deps)
                && entry["features"] == unit["features"]
                && entry["package_id"] == unit["package_id"]
                && entry["cargo_profile"] == unit["profile"]
                && entry["label"] == report["labels"][name]
                && (library["layout"].is_null() || library["layout_validated"] == true)
                && (report["widths"][name].is_null() || report["widths"][name]["validated"] == true),
            "release graph drift in {name}"
        );
        if let Some(label) = entry["label"].as_str() {
            let dir = crate::support::checked_package(&root, label, &id)?;
            ensure!(entry["eligible"] == true, "ineligible release package {name}");
            p.cell_layouts = crate::cell_union::replay(&dir, &report["cell_layouts"][name])?;
            labels.insert(name.clone(), label.to_owned());
        } else if !report["cell_layouts"][name].is_null() {
            p.cell_layouts = serde_json::from_value(report["cell_layouts"][name].clone())?;
        }
    }
    let tmp = tempfile::tempdir()?;
    let out = tmp.path();
    let mut projected = graph.clone();
    let worker = crate::resources::snapshot(&graph[WORKER], &out.join("research"))?;
    ensure!(!worker.cell_layouts.is_empty(), "missing publication geometry");
    outline(&worker.src.join("lib.rs"))?;
    projected.insert(WORKER.to_owned(), worker);
    let order = graph::order(&graph);
    let r = resolve::Resolver::new(&projected)?;
    let providers = order.iter().filter(|n| labels.contains_key(*n)).cloned().collect::<Vec<_>>();
    replay_libraries(&root, &projected, &providers, report, &labels, &r)?;
    let mut reached = BTreeSet::new();
    for name in &order {
        let p = &projected[name];
        if name != WORKER && p.deps.is_disjoint(&reached) {
            continue;
        }
        reached.insert(name.clone());
        if p.deps.iter().any(|k| !labels.contains_key(k)) {
            eprintln!("{name} blocked by {:?}", p.deps.iter().filter(|k| !labels.contains_key(*k)).collect::<Vec<_>>());
            continue;
        }
        let entry = &report["libraries"][name];
        ensure!(
            !p.external
                && entry["layout"].is_null()
                && report["widths"][name].is_null()
                && entry["decision"] != "application subset"
                && !labels.contains_key(name),
            "unexpected projection while inspecting {name}"
        );
        eprintln!("Research generation of {name}");
        match emit::generate(&root, name, p, &labels, &r) {
            Ok((label, _)) => {
                let dir = crate::support::checked_package(&root, &label, &ident(name))?;
                ensure!(crate::cell_union::replay(&dir, &report["cell_layouts"][name])? == p.cell_layouts);
                eprintln!("{name} {label}");
                labels.insert(name.clone(), label);
            }
            Err(e) if name != WORKER => eprintln!("{name} refused: {e:#}"),
            Err(e) => return Err(e.context("private write experiment")),
        }
    }
    ensure!(labels.contains_key(WORKER) && labels.contains_key("bald-hash-slots"), "worker or hash client blocked");
    if execute {
        let order = order.into_iter().filter(|name| labels.contains_key(name)).collect::<Vec<_>>();
        projected.retain(|n, _| labels.contains_key(n));
        crate::probe::run(&root, &tools, &projected, &order, &labels, out)?;
        let probes = json_file(out, "probes.json")?;
        for name in &reached {
            if !probes[name].is_null() && probes[name]["stage"] != "passed MIR" {
                eprintln!("Rattle diagnostic for {name}: {}", probes[name]);
            }
        }
        for name in [WORKER, "bald-hash-slots"] {
            ensure!(probes[name]["stage"] == "passed MIR", "missing MIR for {name}");
        }
        crate::save_json(&out.join("labels.json"), &json!(labels))?;
        crate::reach::build_wrapper(&out.join("observe"))?;
        let status = Command::new("python3").args(["-B", "audit/parallel_rattle.py"]).arg(&run).arg(out).status()?;
        ensure!(status.success(), "stock Rattle trials failed");
    }
    for (name, p) in &graph {
        let unit = &report["expected_units"][ident(name)];
        verify_source(unit, &p.src)?;
        ensure!(unit["build_inputs"] == script::build_inputs(p)?, "changed inputs");
        if let Some(label) = labels.get(name) {
            crate::support::checked_package(&root, label, &ident(name))?;
        }
    }
    ensure!(read_capture(&run)? == capture, "evidence changed");
    Ok(())
}

#[test]
#[ignore = "focused release evidence, no execution or MIR claim"]
fn generate_clients() -> Result<()> {
    experiment(false)
}

#[test]
#[ignore = "focused release evidence, stock Rattle and Bazel"]
fn run_clients() -> Result<()> {
    experiment(true)
}
