use super::*;
mod allocator;
mod c_types;
mod lifecycle;

const NAME: &str = "archive_sample";
const BODY: &str = r#"
#[cfg(loaded)]
unsafe extern "C" {
    pub safe fn advance(value: u32) -> u32;
}
#[cfg(not(loaded))]
unsafe extern "C" {
    pub fn absent(value: *const u8);
}
"#;

fn fixture(repo: &Path) -> Result<Graph> {
    fs::create_dir(repo.join("src"))?;
    fs::write(
        repo.join("Cargo.toml"),
        format!("[workspace]\n[package]\nname={NAME:?}\nversion=\"0.1.0\"\nedition=\"2024\"\n"),
    )?;
    fs::write(repo.join("src/lib.rs"), BODY)?;
    fs::write(repo.join("add.c"), "unsigned int advance(unsigned int x) { return x + 3u; }\n")?;
    fs::write(
        repo.join("build.rs"),
        r#"
use std::process::Command;
fn main(){
    let dir=std::env::var("OUT_DIR").unwrap();
    assert!(Command::new("cc").args(["-fPIC","-O3","-c","add.c","-o",&format!("{dir}/sample.o")]).status().unwrap().success());
    assert!(Command::new("ar").args(["crs","libsample.a","sample.o"]).current_dir(&dir).status().unwrap().success());
    println!("cargo::rustc-check-cfg=cfg(loaded)");
    println!("cargo::rustc-cfg=loaded");
    println!("cargo::rustc-link-lib=static=sample");
    println!("cargo::rustc-link-search=native={dir}");
}
"#,
    )?;
    graph(repo)
}

fn graph(repo: &Path) -> Result<Graph> {
    ensure!(Command::new("cargo").current_dir(repo).arg("generate-lockfile").status()?.success(), "Cargo failed");
    let roots = [NAME.into()];
    let flags = ["--target-dir=target".into(), "--release".into()];
    let mut graph = graph::load(repo, &roots, false, &flags)?;
    collect(repo, &mut graph, &roots, false, &flags)?;
    let p = &graph[NAME];
    ensure!(p.blockers.is_empty(), "archive blocked: {:?}", p.blockers);
    Ok(graph)
}

fn generate(root: &Path, graph: &Graph) -> Result<String> {
    let resolver = Resolver::new(graph)?;
    let (label, changes) = crate::emit::generate(root, NAME, &graph[NAME], &BTreeMap::new(), &resolver)?;
    let package = root.join(label.trim_start_matches("//"));
    let archive = package.join("native.a");
    let spec: Value = serde_json::from_slice(&fs::read(package.join("native.json"))?)?;
    assert!(changes.iter().any(|row| row["native"] == spec));
    assert_eq!(spec["bindings"]["advance"]["rust_declaration"], "(u32)->u32");
    assert_eq!(spec["bindings"]["advance"]["safety"], "safe");
    assert_eq!(spec["definitions"], json!({"advance":"sample.o"}));
    assert_eq!(spec["requires_review"], true);
    assert_eq!(spec["sha256"], crate::reports::digest(&archive)?);
    let build = fs::read_to_string(package.join("BUILD.bazel"))?;
    assert!(build.contains(&dependencies(&graph[NAME])) && !build.contains("axioms"));
    Ok(label)
}

#[test]
fn capture_only_matching_archive() -> Result<()> {
    let scratch = tempfile::tempdir()?;
    let repo = scratch.path();
    let graph = fixture(repo)?;
    let package = &graph[NAME];
    let script = package.script.as_ref().unwrap();
    let archive = script.archive.as_ref().unwrap();
    generate(repo, &graph)?;
    let resolver = Resolver::new(&graph)?;
    for invalid in [
        "pub fn advance(); pub fn extra();",
        "pub fn unknown();",
        "pub fn advance(x:*const u8);",
        "pub fn advance(x:u128);",
        "pub fn advance(x: u32, ...);",
        "#[link_name=\"advance\"] pub fn alternate(x:u32);",
        "pub static advance:u32;",
    ] {
        fs::write(package.src.join("lib.rs"), format!("unsafe extern \"C\" {{ {invalid} }}"))?;
        let facts = resolver.imports(NAME, package, &package.src, false)?;
        ensure!(declarations(archive, &facts).is_err(), "accepted {invalid}");
    }
    fs::write(package.src.join("lib.rs"), BODY)?;
    let lib = script.dir.join("libsample.a");
    let original = fs::read(&lib)?;
    fs::write(&lib, b"changed")?;
    assert!(generate(repo, &graph).unwrap_err().to_string().contains("archive changed"));
    assert!(Library::inspect("sample", b"!<thin>\n").is_err());
    assert!(Library::inspect("sample", &original[..original.len() / 2]).is_err());
    fs::remove_file(&lib)?;
    fs::write(repo.join("replacement"), original)?;
    std::os::unix::fs::symlink(repo.join("replacement"), &lib)?;
    assert!(bytes(&script.dir, "sample").is_err());
    Ok(())
}

#[test]
fn reject_extra_directives() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let msg = json!({"linked_libs":["static=sample"],"linked_paths":[format!("native={}",dir.path().display())]});
    let log = format!("cargo::rustc-link-lib=static=sample\ncargo:rustc-link-search=native={}\n", dir.path().display());
    for extra in ["cargo:rustc-link-arg=-s", "cargo::rustc-link-lib=static=sample", "cargo:rustc-link-search=other"] {
        assert!(read(dir.path(), &msg, &format!("{log}{extra}")).unwrap_err().to_string().contains("unexpected Cargo"));
    }
    for bad in ["static=/sample", "dylib=sample", "static=../sample", "static=+bundle=sample", "sample"] {
        let mut altered = msg.clone();
        altered["linked_libs"] = json!([bad]);
        assert!(read(dir.path(), &altered, &log).is_err());
    }
    Ok(())
}

#[test]
#[ignore = "requires Rattle, Bazel and the cached standard library"]
fn reviewed_archive_client() -> Result<()> {
    let scratch = tempfile::tempdir()?;
    let repo = scratch.path();
    let graph = fixture(repo)?;
    let (root, toolchain) = crate::staging::workspace()?;
    let label = generate(&root, &graph)?;
    crate::probe::run(
        &root,
        &toolchain,
        &graph,
        &[NAME.into()],
        &BTreeMap::from([(NAME.into(), label.clone())]),
        repo,
    )?;
    let client = tempfile::Builder::new().prefix("archive_").tempdir_in(&root)?;
    let target = client.path().file_name().unwrap().to_str().unwrap();
    fs::create_dir(client.path().join("src"))?;
    fs::write(
        client.path().join("src/main.rs"),
        "fn main() { assert_eq!(archive_sample::advance(42),45); assert_eq!(archive_sample::advance(u32::MAX),2); }\n",
    )?;
    fs::write(
        client.path().join("BUILD.bazel"),
        format!(
            r#"load("//bazel:rules.bzl","rattle_binary")
rattle_binary(name="sample_client", cc_deps=[], axioms=["archive_sample::advance"], crate_edition="2024", deps=["//library/std", "{label}"])
"#
        ),
    )?;
    ensure!(
        Command::new("bazel")
            .current_dir(&root)
            .args(["build", "--jobs=2", &format!("//{target}:sample_client")])
            .status()?
            .success(),
        "archive client build failed"
    );
    let exe = root.join("bazel-bin").join(target).join("sample_client");
    let text = fs::read_to_string(exe.with_extension("verdict.axioms"))?;
    let assumptions = text.lines().filter(|line| line.starts_with("axiom ")).collect::<Vec<_>>();
    ensure!(
        assumptions.len() == 1 && assumptions[0].starts_with("axiom archive_sample::advance, of the symbol "),
        "changed assumptions: {text}"
    );
    ensure!(
        exe.with_extension("verdict").is_file() && Command::new(exe).status()?.success(),
        "conditional verdict or client failed"
    );
    // Run the emitted build guard in an isolated copy. Never modify a
    // package that another generation may be using by its immutable label.
    let copy = tempfile::Builder::new().prefix("archive_control_").tempdir_in(&root)?;
    let source = root.join(label.trim_start_matches("//"));
    for file in ["native.a", "native.json", "BUILD.bazel"] {
        fs::copy(source.join(file), copy.path().join(file))?;
    }
    fs::create_dir(copy.path().join("src"))?;
    fs::copy(source.join("src/lib.rs"), copy.path().join("src/lib.rs"))?;
    let digest = crate::reports::digest(&source.join("native.a"))?;
    let checked = format!("//{}:checked_native_{digest}", copy.path().file_name().unwrap().to_str().unwrap());
    let build = || Command::new("bazel").current_dir(&root).args(["build", "--jobs=2", &checked]).output();
    ensure!(build()?.status.success(), "incorrect archive guard baseline");
    for file in ["native.a", "native.json"] {
        let path = copy.path().join(file);
        let old = fs::read(&path)?;
        fs::write(&path, b"changed bytes")?;
        let result = build()?;
        let errors = String::from_utf8_lossy(&result.stderr);
        ensure!(
            !result.status.success() && errors.contains("sha256sum: WARNING: 1 computed checksum did NOT match"),
            "expected a digest failure for {file}: {errors}"
        );
        fs::write(&path, old)?;
    }
    ensure!(build()?.status.success(), "corrected archive guard did not recover");
    Ok(())
}
