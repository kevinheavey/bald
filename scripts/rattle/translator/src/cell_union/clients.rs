//! Exercise the actual production passes on a private copy of a locked
//! package. Keep the original intrinsic and Rayon graph for both builds.
use super::*;
use crate::{emit, graph, initialized::methods, script};
use std::process::Command;

#[test]
#[ignore = "locked release dependencies, rustc driver, and concurrent Rust clients"]
fn release_worker() -> Result<()> {
    const NAME: &str = "bald-parallel-write";
    const ID: &str = "bald_parallel_write";
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let flags = ["--release".to_owned(), "--bin".to_owned(), "bald".to_owned()];
    let mut graph = graph::reach(repo, &["bald".to_owned()], &flags)?.0;
    let selected = graph::closure(&graph, &[NAME.into()])?;
    graph.retain(|n, _| selected.contains(n));
    let mut units = BTreeMap::new();
    for (name, p) in &graph {
        units.insert(
            graph::ident(name),
            json!({
                "package_id":p.package_id,"features":p.features,"original_sha256":emit::hash(&p.src)?
            }),
        );
    }
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    crate::save_json(&root.join("units.json"), &json!(units))?;
    crate::reach::build_wrapper(&root.join("observe"))?;
    fs::write(root.join("observe-cells"), "")?;
    let invoke = |step| -> Result<()> {
        let status = Command::new("python3").args(["-B", "audit/parallel_write.py", step]).arg(root).status()?;
        ensure!(status.success(), "release client failed {step}");
        Ok(())
    };
    invoke("--capture")?;
    let observed = observations(root)?;
    let mut p = graph[NAME].clone();
    p.cell_layouts = observed.get(ID).context("missing worker union geometry")?.clone();
    assert_eq!(
        p.cell_layouts,
        BTreeSet::from(["SeededOnceSlot\tSeededOnce\t32\t8\tseed\t0\t8\t8\tvalue\t0\t32\t8".to_owned()])
    );
    // A target with additional scripts must first replay those outputs.
    let scripts = script::collect(repo, &mut graph, &[NAME.to_owned()], false, &["--release".into()])?;
    ensure!(scripts["checked"] == false || scripts["successful"] == true, "incomplete release graph");
    let r = Resolver::new(&graph)?;
    r.supply_tests(ID, &p)?;
    let src = root.join("client/src");
    fs::create_dir(root.join("client"))?;
    emit::copy(&p.src, &src)?;
    let union = apply(&src, ID, &p, &r)?;
    let (_, parts) = methods::parts::apply(root, &src, ID, &p, &r)?;
    let (_, prefix) = methods::apply(root, &src, ID, &p, &r)?;
    assert_eq!(union["edits"].as_array().unwrap().len(), 6);
    assert_eq!(parts["sites"].as_array().unwrap().len(), 1);
    assert_eq!(prefix["sites"].as_array().unwrap().len(), 1);
    fs::write(root.join("rt_vec_parts.rs"), methods::parts::SOURCE)?;
    fs::write(root.join("rt_initialized.rs"), methods::SOURCE)?;
    invoke("--project")?;
    for (name, p) in &graph {
        assert_eq!(units[&graph::ident(name)]["original_sha256"], emit::hash(&p.src)?);
    }
    Ok(())
}

// A second, scheduler-independent boundary. The storage methods are
// excerpts, the standalone Lazy is the test type in tests.rs. In
// particular, this does not test Bald's OnceFlag blocking section.
fn component_source() -> Result<String> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let source = fs::read_to_string(repo.join("crates/bald-parallel-write/src/lib.rs"))?;
    ensure!(
        crate::reports::digest_bytes(source.as_bytes())
            == "26e6fe7eae04a9adf7496a74f5b197774ad232c3117e81efe2e2e84514321d7c",
        "review the extracted memory components"
    );
    let fragment = |start: &str, stop: &str| {
        let a = source.find(start).unwrap();
        &source[a..a + source[a..].find(stop).unwrap()]
    };
    Ok([
        fragment("use std::marker::PhantomData;", "union SeededOnceSlot"),
        fragment("pub struct SharedMut", "    /// Prefault in"),
        fragment("    /// Convert the allocation", "/// Fault in the pages"),
        fragment("pub struct SharedInit", "/// Concatenate"),
        super::tests::SOURCE,
    ]
    .join("\n"))
}

fn components(execute: bool) -> Result<()> {
    const NAME: &str = "write_components";
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let src = root.join("components/src");
    fs::create_dir_all(&src)?;
    fs::write(src.join("lib.rs"), component_source()?)?;
    let client = include_str!("../../fixtures/reach/write_memory.rs")
        .replace("bald_parallel_write::{SeededOnce", "write_components::{Lazy as SeededOnce")
        .replace(".get_or_init(", ".fill(");
    fs::write(root.join("workload.rs"), &client)?;
    let mut deps = vec![];
    for (id, file) in [(methods::NAME, "slice.rs"), (methods::parts::NAME, "parts.rs"), (NAME, "lib.rs")] {
        let path = if id == NAME {
            src.join(file)
        } else {
            Path::new(env!("CARGO_MANIFEST_DIR")).join("src/initialized").join(file)
        };
        let lib = root.join(format!("lib{id}.rlib"));
        ensure!(
            Command::new("rustc")
                .args(["--edition=2024", "-Dwarnings", "-O", "--crate-type=rlib", "--crate-name", id])
                .arg(path)
                .arg("-o")
                .arg(&lib)
                .status()?
                .success(),
            "failed Rust component {id}"
        );
        deps.push(format!("--extern={id}={}", lib.display()));
    }
    let observer = root.join("observe");
    crate::reach::build_wrapper(&observer)?;
    fs::write(root.join("observe-cells"), "")?;
    let sysroot = Command::new("rustc").args(["--print", "sysroot"]).output()?;
    ensure!(sysroot.status.success(), "no sysroot");
    let executable = root.join("rust");
    ensure!(
        Command::new(observer)
            .env("REACH_DIR", root)
            .args([
                "rustc",
                "--sysroot",
                String::from_utf8(sysroot.stdout)?.trim(),
                "--edition=2024",
                "-O",
                "--target",
                graph::TARGET,
                "--crate-name",
                "component_driver",
                "-Dwarnings"
            ])
            .args(deps)
            .arg(root.join("workload.rs"))
            .arg("-o")
            .arg(&executable)
            .status()?
            .success(),
        "missing Rust client"
    );
    let result = Command::new(executable).output()?;
    ensure!(result.status.success() && result.stdout == b"memory checks passed\n" && result.stderr.is_empty());
    let cell_layouts = observations(root)?.remove(NAME).context("no component measurement")?;
    assert_eq!(cell_layouts, BTreeSet::from(["Payload\tLazy\t32\t8\tcold\t0\t8\t8\thot\t0\t32\t8".to_owned()]));
    let p = Package { src, edition: "2024".into(), cell_layouts, ..Default::default() };
    let owned;
    let stage = if execute {
        owned = crate::staging::workspace()?.0;
        &owned
    } else {
        root
    };
    let graph = graph::Graph::new();
    let resolver = Resolver::new(&graph)?;
    let (label, _) = emit::generate(stage, NAME, &p, &BTreeMap::new(), &resolver)?;
    let dir = crate::support::checked_package(stage, &label, NAME)?;
    ensure!(replay(&dir, &json!(p.cell_layouts))? == p.cell_layouts);
    let libraries = crate::support::libraries(stage, &dir)?;
    let mut labels = BTreeMap::from([(NAME, label)]);
    for lib in libraries {
        ensure!(lib.boundary == crate::support::Boundary::Rattle, "unexpected foreign code");
        labels.insert(lib.name, lib.label);
    }
    for name in [methods::NAME, methods::parts::NAME] {
        ensure!(labels.contains_key(name), "missing {name}");
    }
    if execute {
        crate::save_json(&root.join("libraries.json"), &json!(labels))?;
        ensure!(
            Command::new("python3").args(["-B", "audit/write_components.py"]).arg(root).status()?.success(),
            "Rattle component run failed"
        );
    }
    ensure!(fs::read_to_string(root.join("workload.rs"))? == client);
    for (id, label) in labels {
        crate::support::checked_package(stage, &label, id)?;
    }
    Ok(())
}

#[test]
fn memory_components() -> Result<()> {
    components(false)
}

#[test]
#[ignore = "needs staged Rattle and Bazel"]
fn memory_components_in_rattle() -> Result<()> {
    components(true)
}
