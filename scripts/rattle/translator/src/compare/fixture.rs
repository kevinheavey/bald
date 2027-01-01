//! Run the same client against an original or generated Rust library and
//! against an explicitly unproved native Rattle package in the test workspace.
use anyhow::{Result, ensure};
use std::{fs, path::Path};
fn execute(image: &Path, expected: &[u8]) -> Result<()> {
    let result = std::process::Command::new(image).output()?;
    ensure!(
        result.status.success() && result.stdout == expected && result.stderr.is_empty(),
        "fixture client failed {image:?} {result:?}"
    );
    Ok(())
}

pub(crate) fn rust_client(out: &Path, src: &Path, name: &str, main: &str, expected: &[u8]) -> Result<()> {
    use std::process::Command;
    let rlib = out.join(format!("lib{name}.rlib"));
    let client = out.join("main.rs");
    fs::write(&client, main)?;
    let binary = out.join("caller");
    let library = Command::new("rustc")
        .args(["--edition=2021", "--crate-name", name, "--crate-type=rlib", "-O"])
        .arg(src)
        .arg("-o")
        .arg(&rlib)
        .status()?;
    ensure!(library.success(), "building test library");
    let caller = Command::new("rustc")
        .args(["--edition=2021", "-O", "--extern"])
        .arg(format!("{name}={}", rlib.display()))
        .arg(client)
        .arg("-o")
        .arg(&binary)
        .status()?;
    ensure!(caller.success(), "building test client");
    execute(&binary, expected)
}

// Compare the unmodified Rust dependency closure against a separately
// built native client. The source of the Rust libraries is never staged.
pub(crate) fn rust_graph_client(
    graph: &crate::graph::Graph,
    r: &crate::resolve::Resolver<'_>,
    package: &str,
    main: &str,
    expected: &[u8],
) -> Result<()> {
    let temp = tempfile::tempdir()?;
    let path = temp.path();
    let search = format!("dependency={}", path.display());
    let deps = crate::graph::closure(graph, &[package.to_owned()])?;
    for unit in crate::graph::order(graph).iter().filter(|key| deps.contains(*key)) {
        let key = crate::graph::ident(unit);
        let mut build =
            super::reference_library(std::process::Command::new("rustc"), path, &search, &key, &graph[unit], r)?;
        crate::script::archive::reference_link(&graph[unit], path, &mut build)?;
        let status = build.status()?;
        ensure!(status.success(), "building original {unit} failed");
    }
    let src = path.join("main.rs");
    fs::write(&src, main)?;
    let exe = path.join("caller");
    let name = crate::graph::ident(package);
    let lib = path.join(format!("lib{name}.rlib"));
    let status = std::process::Command::new("rustc")
        .args(["--edition=2021", "--target", crate::graph::TARGET, "-O", "-L", &search, "--extern"])
        .arg(format!("{name}={}", lib.display()))
        .arg(src)
        .arg("-o")
        .arg(&exe)
        .status()?;
    ensure!(status.success(), "building original {package} client failed");
    execute(&exe, expected)
}

pub(crate) fn native_c_client(root: &Path, label: &str, main: &str, expected: &[u8]) -> Result<()> {
    linked_client(root, label, main, expected, "cc_deps=[],", |_| Ok(()))
}

pub(crate) fn native_client(root: &Path, label: &str, main: &str, expected: &[u8]) -> Result<()> {
    // A client of a generated library that calls C callbacks must link
    // the foreign adapter, even for functions provided by this client.
    let build = fs::read_to_string(root.join(label.trim_start_matches("//")).join("BUILD.bazel"))?;
    let link = if build.lines().any(|line| line.trim_start().starts_with("cc_deps = [")) { "cc_deps=[]," } else { "" };
    linked_client(root, label, main, expected, link, |_| Ok(()))
}

pub(crate) fn linked_client(
    root: &Path,
    label: &str,
    main: &str,
    expected: &[u8],
    link: &str,
    inspect: impl FnOnce(&Path) -> Result<()>,
) -> Result<()> {
    let stage = tempfile::Builder::new().prefix("record_").tempdir_in(root)?;
    let package = stage.path().file_name().unwrap().to_str().unwrap();
    fs::create_dir(stage.path().join("src"))?;
    fs::write(stage.path().join("src/main.rs"), main)?;
    fs::write(
        stage.path().join("BUILD.bazel"),
        format!(
            r#"load("//bazel:rules.bzl","rattle_binary")
rattle_binary(name="client", crate_edition="2021", const_eval=True, proved=False, debug_assertions=False, fallback=False, o3=True, {link} deps=["//library/std","{label}"])
"#
        ),
    )?;
    let status = std::process::Command::new("bazel")
        .current_dir(root)
        .args(["build", "--jobs=1", &format!("//{package}:client")])
        .status()?;
    let image = root.join("bazel-bin").join(package).join("client");
    ensure!(
        status.success() && image.with_extension("unproved").is_file() && !image.with_extension("verdict").exists(),
        "expected an unproved native client"
    );
    inspect(&image)?;
    execute(&image, expected)
}
