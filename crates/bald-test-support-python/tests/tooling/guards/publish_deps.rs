use std::process::Output;

use super::{scan_tree, write_tree};

const WORKSPACE: &str = r#"[workspace]
members = ["crates/*"]
resolver = "3"

[workspace.dependencies]
helper = { path = "crates/helper", version = "1.0.0" }
helper-unversioned = { path = "crates/helper-unversioned" }
"#;

fn manifest(name: &str, publish: bool, sections: &str) -> String {
    let publish = if publish { "" } else { "publish = false\n" };
    format!("[package]\nname = \"{name}\"\nversion = \"1.0.0\"\nedition = \"2024\"\n{publish}\n{sections}")
}

fn check(crates: &[(&str, String)]) -> Output {
    let temporary = tempfile::tempdir().unwrap();
    let mut files = vec![("Cargo.toml".to_string(), WORKSPACE.to_string())];
    for (name, contents) in crates {
        files.push((format!("crates/{name}/Cargo.toml"), contents.clone()));
        files.push((format!("crates/{name}/src/lib.rs"), String::new()));
    }
    let files: Vec<(&str, &str)> = files.iter().map(|(p, c)| (p.as_str(), c.as_str())).collect();
    write_tree(temporary.path(), &files);
    scan_tree("check-publish-deps.py", temporary.path())
}

fn helpers() -> Vec<(&'static str, String)> {
    vec![("helper", manifest("helper", false, "")), ("helper-unversioned", manifest("helper-unversioned", false, ""))]
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn rejects_kept_dependencies_on_unpublished_crates() {
    for sections in [
        "[dev-dependencies]\nhelper.workspace = true\n",
        "[dev-dependencies]\nhelper = { path = \"../helper\", version = \"1.0.0\" }\n",
        "[dependencies]\nhelper.workspace = true\n",
    ] {
        let mut crates = helpers();
        crates.push(("app", manifest("app", true, sections)));
        let output = check(&crates);
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert!(stdout.contains("app: keeps") && stdout.contains("helper"), "{stdout}");
    }
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn rejects_dev_dependency_cycles_and_names_their_edges() {
    let mut crates = helpers();
    crates.push((
        "low",
        manifest("low", true, "[dev-dependencies]\nhigh = { path = \"../high\", version = \"1.0.0\" }\n"),
    ));
    crates.push(("high", manifest("high", true, "[dependencies]\nlow = { path = \"../low\", version = \"1.0.0\" }\n")));
    let output = check(&crates);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("high -> low (normal)") && stdout.contains("low -> high (dev)"), "{stdout}");
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn accepts_path_only_dev_dependencies() {
    let mut crates = helpers();
    crates.push(("low", manifest("low", true, "[dev-dependencies]\nhigh = { path = \"../high\" }\n")));
    crates.push(("high", manifest("high", true, "[dependencies]\nlow = { path = \"../low\", version = \"1.0.0\" }\n")));
    crates.push((
        "app",
        manifest(
            "app",
            true,
            "[dev-dependencies]\nhelper = { path = \"../helper\" }\nhelper-unversioned.workspace = true\n",
        ),
    ));
    let output = check(&crates);
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    assert!(String::from_utf8_lossy(&output.stdout).contains("publish-deps: OK"));
}
