//! Use the exact release graph. A fresh stand-alone application would
//! resolve different transitive features and generic specializations.
use super::*;
use crate::compare::fixture::rust_graph_client;
use crate::resolve::Resolver;
use crate::staging;

pub(super) const PROVIDER: &str = "bald-bumpalloc";

pub(super) fn check(graph: &Graph, labels: &BTreeMap<String, String>) -> Result<()> {
    let closure = graph::closure(graph, &[PROVIDER.into()])?;
    let mut inputs: Graph = closure.iter().map(|k| (k.clone(), graph[k].clone())).collect();
    let mut links: BTreeMap<_, _> = closure.iter().map(|k| (k.clone(), labels[k].clone())).collect();
    let mut order = graph::order(&inputs);
    assert_eq!(order.len(), inputs.len());
    let tmp = tempfile::tempdir()?;
    let name = "storage_client";
    let source = include_str!("../../fixtures/reach/storage_client.rs");
    let expected = b"allocator ok\n";
    let original = Resolver::new(&inputs)?;
    rust_graph_client(&inputs, &original, PROVIDER, source, expected)?;
    drop(original);

    let src = tmp.path().join("src");
    fs::create_dir(&src)?;
    let main = src.join("main.rs");
    fs::write(&main, source)?;
    let manifest = graph::Package {
        src,
        edition: "2024".into(),
        profile: inputs[PROVIDER].profile.clone(),
        deps: [PROVIDER.to_owned()].into(),
        cargo_env: [("CARGO_BIN_NAME".into(), name.into()), ("CARGO_CRATE_NAME".into(), name.into())].into(),
        binaries: [main].into(),
        blockers: [graph::BINARY_HOST.to_owned()].into(),
        ..Default::default()
    };
    inputs.insert(name.into(), manifest);
    let (workspace, tools) = staging::workspace()?;
    let (label, edits) =
        crate::entry::generate(&workspace, name, &inputs, &links, &Resolver::new(&inputs)?, &BTreeMap::new())?
            .context("missing captured allocator dependency")?;
    assert_eq!(edits.len(), 1);
    assert_eq!(edits[0]["rule"], "program allocator");
    assert_eq!(edits[0]["allocator_provider"], links[PROVIDER]);
    links.insert(name.into(), label.clone());
    order.push(name.into());
    crate::probe::run(&workspace, &tools, &inputs, &order, &links, tmp.path())?;
    let build = Command::new("bazel").current_dir(&workspace).args(["build", "--jobs=1", &label]).status()?;
    let image = workspace.join("bazel-bin").join(label.trim_start_matches("//")).join(name);
    ensure!(
        build.success() && image.with_extension("unproved").is_file() && !image.with_extension("verdict").exists(),
        "expected an unproved allocator executable"
    );
    for _ in 0..2 {
        let out = Command::new(&image).output()?;
        ensure!(
            out.status.success() && out.stdout == expected && out.stderr.is_empty(),
            "wrong heap behavior: {out:?}"
        );
    }
    Ok(())
}
