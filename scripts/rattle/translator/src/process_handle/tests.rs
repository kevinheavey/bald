use super::*;
use crate::{emit, graph::Graph};

fn fixture(root: &Path) -> Result<Graph> {
    let src = root.join("subject/src");
    fs::create_dir_all(&src)?;
    Ok(Graph::from([("reader".into(), Package { src, edition: "2024".into(), ..Default::default() })]))
}

const ID: &str = "pub fn get(p: &std::process::Child) -> u32 {p.id()}\n";

#[test]
fn borrow_uses_only_the_foreign_inherent_method() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let g = fixture(root)?;
    let r = Resolver::new(&g)?;
    let p = &g["reader"];
    let source = format!("{ID}pub fn pair(p: &::std::process::Child) -> (u32,u32) {{(p.id(),p.id())}}\n");
    fs::write(p.src.join("lib.rs"), source)?;
    let (label, edits) = emit::generate(root, "reader", p, &BTreeMap::new(), &r)?;
    let dir = root.join(label.trim_start_matches("//"));
    let generated = fs::read_to_string(dir.join("src/lib.rs"))?;
    assert!(generated.starts_with(&ID.replace("std::process", "::rt_process")));
    assert!(generated.contains("&::rt_process  ::Child"));
    let libs = crate::support::libraries(root, &dir)?;
    assert_eq!(libs.len(), 1);
    assert_eq!(libs[0].name, NAME);
    assert_eq!(fs::read_to_string(root.join(libs[0].label.trim_start_matches("//")).join("src/lib.rt"))?, SOURCE);
    let record = edits.iter().find(|e| e["rule"] == "borrowed child process ID").context("missing handle")?;
    assert_eq!(record["classification"], "foreign");
    assert_eq!(record["sites"][1]["calls"], 2);
    Ok(())
}

#[test]
fn reject_escapes_lookalikes_and_inconsistent_borrows() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let g = fixture(root)?;
    let r = Resolver::new(&g)?;
    let p = &g["reader"];
    let file = p.src.join("lib.rs");
    for source in [
        format!("mod std {{pub mod process {{pub struct Child;impl Child {{pub fn id(&self)->u32 {{0}}}}}}}}\n{ID}"),
        ID.replace("&std", "&mut std"),
        ID.replace("&std", "std"),
        ID.replace("p.id()", "let _copy=p;p.id()"),
        ID.replace("p.id()", "(||p.id())()"),
        ID.replace("p.id()", "std::process::Child::id(p)"),
        ID.replace("p.id()", "let _ = &p.stdout;p.id()"),
    ] {
        fs::write(&file, &source)?;
        assert!(!candidate(&r.discover("reader", p, &p.src)?), "{source}");
    }
    fs::write(&file, format!("{ID}#[cfg(test)]\n{}", ID.replace("get", "second")))?;
    let error = apply(root, &p.src, "reader", p, &r).unwrap_err();
    assert!(format!("{error:#}").contains("differ under cfg(test)"), "{error:#}");
    Ok(())
}

#[test]
#[ignore = "requires staged Rattle, Bazel and the standard library"]
fn real_child_crosses_the_translated_borrow_and_is_reaped() -> Result<()> {
    use std::process::Command;
    let (root, _) = crate::staging::workspace()?;
    let case = tempfile::tempdir()?;
    let graph = fixture(case.path())?;
    let p = &graph["reader"];
    fs::write(p.src.join("lib.rs"), ID)?;
    let r = Resolver::new(&graph)?;
    let (label, _) = emit::generate(case.path(), "reader", p, &BTreeMap::new(), &r)?;
    let dir = case.path().join(label.trim_start_matches("//"));
    let libraries = crate::support::libraries(case.path(), &dir)?;
    let [helper] = libraries.as_slice() else { bail!("unexpected dependencies") };
    let generated = case.path().join(helper.label.trim_start_matches("//"));
    let client = tempfile::Builder::new().prefix("child_").tempdir_in(&root)?;
    let stage = client.path();
    let target = stage.file_name().unwrap().to_str().unwrap();
    let process = stage.join(NAME);
    let reader = stage.join("reader");
    fs::create_dir(stage.join("src"))?;
    fs::create_dir_all(process.join("src"))?;
    fs::create_dir_all(reader.join("src"))?;
    // Only the crate declaring an opaque Rust type can import Rust
    // functions that create and consume it. Add test fixtures there.
    let mut source = fs::read_to_string(generated.join("src/lib.rt"))?;
    source.push_str(
        r#"
#[rust_path = "helpers"]
extern "Rust" {
    pub fn spawn() -> Child;
    pub fn wait(child: Child) -> u32;
}
"#,
    );
    fs::write(process.join("src/lib.rt"), source)?;
    fs::write(
        process.join("BUILD.bazel"),
        fs::read_to_string(generated.join("BUILD.bazel"))?
            .replace("rust_deps = []", &format!("rust_deps = [\"//{target}:helpers\"]")),
    )?;
    fs::copy(dir.join("src/lib.rs"), reader.join("src/lib.rs"))?;
    fs::write(
        reader.join("BUILD.bazel"),
        fs::read_to_string(dir.join("BUILD.bazel"))?.replace(&helper.label, &format!("//{target}/{NAME}")),
    )?;
    fs::write(
        stage.join("helpers.rs"),
        r#"
use std::process::{Child, Command};
pub fn spawn() -> Child { Command::new("/bin/true").spawn().unwrap() }
pub fn wait(mut child: Child) -> u32 {
    let id = child.id();
    assert!(child.wait().unwrap().success());
    id
}
"#,
    )?;
    fs::write(
        stage.join("src/main.rt"),
        r#"
fn main() {
    let a = rt_process::spawn();
    let b = rt_process::spawn();
    let x = reader::get(&a);
    let y = reader::get(&b);
    let second = rt_process::wait(b);
    let first = rt_process::wait(a);
    assert!(x > 0 && y > 0 && x != y);
    assert_eq!(x, first);
    assert_eq!(y, second);
}
"#,
    )?;
    fs::write(
        stage.join("BUILD.bazel"),
        format!(
            r#"
load("//bazel:rules.bzl", "rattle_binary")
load("@rules_rust//rust:defs.bzl", "rust_library")
rust_library(name="helpers", visibility=["//visibility:public"], srcs=["helpers.rs"], edition="2024")
rattle_binary(name="check", crate_edition="2024", debug_assertions=False, const_eval=True, o3=True,
    fallback=False, cc_deps=[], proved=False, deps=["//library/std","//{target}/reader","//{target}/{NAME}"])
"#
        ),
    )?;
    let status =
        Command::new("bazel").current_dir(&root).args(["build", "--jobs=1", &format!("//{target}:check")]).status()?;
    let program = root.join("bazel-bin").join(target).join("check");
    ensure!(
        status.success() && program.with_extension("unproved").is_file() && !program.with_extension("verdict").exists(),
        "missing unproved process client"
    );
    ensure!(Command::new(program).status()?.success(), "child IDs differ");
    Ok(())
}
