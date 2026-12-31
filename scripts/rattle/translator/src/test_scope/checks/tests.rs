use super::*;
use crate::{emit, graph};
use std::process::Command;

const MACROS: &str = r#"
pub type Signed=i64;
pub type Other=u64;
#[macro_export]
macro_rules! width {
    ($a:ty, $b:ty) => {
        const _: fn() = || {
            let _ = ::core::mem::transmute::<$a, $b>;
        };
    }
}
#[macro_export]
macro_rules! identical {
    ($a:ty, $b:ty) => {
        const _: fn() = || {{
            trait Exact { type Actual: ?Sized; }
            impl<Value: ?Sized> Exact for Value { type Actual = Self; }
            fn check<L, R>() where L: ?Sized + Exact<Actual = R>, R: ?Sized {}
            check::<$a, $b>();
        }};
    }
}
"#;

const USER: &str = r#"
pub type Width=i64;
pub type Signed=i64;
#[cfg(test)]
mod checks {
    use super::{Width,Signed};
    helper::width!(Width, helper::Other);
    helper::identical!(Signed, helper::Signed);
}
"#;

fn generate(root: &Path, macros: &str) -> Result<(String, Vec<Value>)> {
    generate_for(root, macros, USER)
}

fn generate_for(root: &Path, macros: &str, user: &str) -> Result<(String, Vec<Value>)> {
    let tmp = tempfile::tempdir()?;
    let workspace = tmp.path();
    fs::write(workspace.join("Cargo.toml"), "[workspace]\nresolver='3'\nmembers=['app','helper']")?;
    for (name, deps, source) in [("app", "[dev-dependencies]\nhelper={path='../helper'}", user), ("helper", "", macros)]
    {
        let dir = workspace.join(name);
        fs::create_dir_all(dir.join("src"))?;
        fs::write(
            dir.join("Cargo.toml"),
            format!("[package]\nname='{name}'\nedition='2024'\nversion='1.0.0'\n{deps}"),
        )?;
        fs::write(dir.join("src/lib.rs"), source)?;
    }
    ensure!(Command::new("cargo").current_dir(workspace).args(["generate-lockfile", "--offline"]).status()?.success());
    let graph = graph::load(workspace, &["app".into()], false, &["--release".into()])?;
    let pkg = &graph["app"];
    let r = Resolver::new(&graph)?;
    let result = emit::generate(root, "app", pkg, &BTreeMap::new(), &r)?;
    assert_eq!(fs::read_to_string(pkg.src.join("lib.rs"))?, user);
    Ok(result)
}

#[test]
fn compiler_resolves_test_operands_and_retains_local_constraints() -> Result<()> {
    let root = tempfile::tempdir()?;
    let (label, edits) = generate(root.path(), MACROS)?;
    let code = fs::read_to_string(root.path().join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    let edit = edits.iter().find(|e| e["rule"] == "compile-time primitive checks").context("missing test checks")?;
    assert_eq!(edit["sites"][0]["resolved"], json!(["i64", "u64"]));
    assert_eq!(edit["sites"][1]["resolved"], json!(["i64", "i64"]));
    assert_eq!(edit["sites"].as_array().unwrap().len(), 2);
    assert!(code.contains("size_of::<Width>()") && code.contains("size_of::<::core::primitive::u64>()"));
    assert!(code.contains("Exact<Actual = R>") && code.contains("check::<Signed, ::core::primitive::i64>"));
    assert!(!code.contains("helper::"));
    Ok(())
}

#[test]
fn a_module_shadowing_the_test_dependency_is_not_projected() -> Result<()> {
    let root = tempfile::tempdir()?;
    // Even the right primitive types and the actual external macros do
    // not justify replacing a type declared by the application itself.
    let user = USER.replace(
        "mod checks {",
        r#"mod checks {
        mod helper {
            pub use ::helper::{width,identical};
            pub type Signed=i64;
            pub type Other=u64;
        }
    "#,
    );
    let (label, edits) = generate_for(root.path(), MACROS, &user)?;
    let code = fs::read_to_string(root.path().join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert!(!edits.iter().any(|e| e["rule"] == "compile-time primitive checks"));
    assert!(code.contains("helper::width!") && code.contains("helper::identical!"));
    Ok(())
}

#[test]
fn same_names_and_additional_assertions_do_not_match() -> Result<()> {
    let root = tempfile::tempdir()?;
    let changed = MACROS
        .replace("pub type Signed", "pub fn transmute<A,B>(){} pub type Signed")
        .replace("::core::mem::transmute", "$crate::transmute")
        .replace("check::<$a, $b>();", "check::<$a, $b>(); const _: () = assert!(true);");
    let (label, edits) = generate(root.path(), &changed)?;
    let code = fs::read_to_string(root.path().join(label.trim_start_matches("//")).join("src/lib.rs"))?;
    assert!(!edits.iter().any(|e| e["rule"] == "compile-time primitive checks"));
    assert!(code.contains("helper::width!") && code.contains("helper::identical!"));
    Ok(())
}

#[test]
#[ignore = "requires Rattle and Bazel"]
fn test_target_rejects_wrong_width_and_wrong_sign() -> Result<()> {
    let (root, _) = crate::staging::workspace()?;
    let (label, _) = generate(&root, MACROS)?;
    let stage = root.join(label.trim_start_matches("//"));
    let build = |label: &str| Command::new("bazel").current_dir(&root).args(["build", "--jobs=1", label]).output();
    let original = build(&label)?;
    ensure!(original.status.success(), "{}", String::from_utf8_lossy(&original.stderr));
    ensure!(root.join("bazel-bin").join(label.trim_start_matches("//")).join("app.tests.theorem").is_file());
    let source = fs::read_to_string(stage.join("src/lib.rs"))?;
    for (name, ty, expected) in
        [("Width", "i32", "computing this constant panics"), ("Signed", "u64", "doesn't implement")]
    {
        let dir = tempfile::Builder::new().prefix("bad_type_").tempdir_in(&root)?;
        fs::create_dir(dir.path().join("src"))?;
        fs::copy(stage.join("BUILD.bazel"), dir.path().join("BUILD.bazel"))?;
        let bad = source.replace(&format!("type {name}=i64"), &format!("type {name}={ty}"));
        ensure!(bad != source);
        fs::write(dir.path().join("src/lib.rs"), bad)?;
        let target = format!("//{}:app", dir.path().file_name().unwrap().to_string_lossy());
        let result = build(&target)?;
        let errors = String::from_utf8_lossy(&result.stderr);
        ensure!(
            !result.status.success() && errors.contains(&format!("{target}.tests")) && errors.contains(expected),
            "{errors}"
        );
    }
    Ok(())
}
