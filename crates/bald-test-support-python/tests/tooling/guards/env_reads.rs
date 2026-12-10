use std::process::Output;

use super::{scan_tree, write_tree};

fn check(files: &[(&str, &str)]) -> Output {
    let temporary = tempfile::tempdir().unwrap();
    write_tree(temporary.path(), files);
    scan_tree("check-env-reads.py", temporary.path())
}

fn rejected(files: &[(&str, &str)], diagnostic: &str) {
    let output = check(files);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains(diagnostic), "expected {diagnostic:?} in {stdout}");
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn rejects_production_reads() {
    for source in [
        r#"fn f() { std::env::var_os("PATH"); }"#,
        "use std::env;\nfn f() { env::var(\"X\").ok(); }",
        "fn f() { unsafe { std::env::remove_var(NAME) } }",
        "fn f() { unsafe { libc::getenv(name) }; }",
        "fn f() { unsafe { GetEnvironmentVariableW(name, buf, size) }; }",
        "fn f() { bald_env::get(bald_env::Var::InternalReplaceSpacing); }",
        "fn f() { bald_env::get_string(Var::Personality); }",
        "fn f() { bald_env::get(bald_env::Var::LlvmPlugin); }",
    ] {
        rejected(&[("crates/a/Cargo.toml", ""), ("crates/a/src/lib.rs", source)], "crates/a/src/lib.rs:");
    }
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn accepts_tests_comments_literals_and_exempt_crates() {
    let read = r#"fn f() { std::env::var_os("X"); }"#;
    let source = r#"// std::env::var_os("PATH")
const NOTE: &str = "std::env::var_os";
fn current() -> std::path::PathBuf { std::env::current_dir().unwrap() }
#[cfg(test)]
mod tests {
    fn f() { std::env::var_os("X"); }
}
#[cfg(all(test, unix))]
fn g() { std::env::var_os("X"); }
#[cfg(test)]
mod outside;
"#;
    let output = check(&[
        ("crates/a/Cargo.toml", ""),
        ("crates/a/src/lib.rs", source),
        ("crates/a/src/standalone.rs", "#[cfg(test)]\nmod reads;\n"),
        ("crates/a/src/standalone/reads.rs", read),
        ("crates/a/src/outside.rs", read),
        ("crates/a/src/outside/deeper.rs", read),
        ("crates/a/tests/t.rs", read),
        ("crates/a/build.rs", r#"fn main() { std::env::var("OUT_DIR"); }"#),
        ("crates/b/Cargo.toml", ""),
        (
            "crates/b/src/lib.rs",
            "fn f() { bald_env::get(bald_env::Var::Path); }\nfn g() { bald_env::get(bald_env::Var::InternalEarlyExitWorker); }",
        ),
        ("crates/bald-env/Cargo.toml", ""),
        ("crates/bald-env/src/lib.rs", read),
        ("crates/bald-test-support-x/Cargo.toml", ""),
        ("crates/bald-test-support-x/src/lib.rs", read),
    ]);
    assert!(output.status.success(), "{output:?}");
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn checks_code_after_the_test_module() {
    let source = "#[cfg(test)]\nmod tests {\n    fn f() {}\n}\n\nfn g() { std::env::var_os(\"X\"); }\n";
    rejected(&[("crates/a/Cargo.toml", ""), ("crates/a/src/lib.rs", source)], "crates/a/src/lib.rs:6:");
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn requires_public_bald_variables_to_match_the_readme() {
    let listing = "Cache = \"BALD_CACHE\",\nTrace = \"BALD_INTERNAL_TRACE\",\nPath = \"PATH\",\n";
    let readme = "| Variable | Effect |\n|---|---|\n| `BALD_CACHE` | x |\n";
    let undocumented = format!("{listing}Spacing = \"BALD_SPACING\",\n");
    let stale = format!("{readme}| `BALD_GONE` | x |\n");
    let files = |listing, readme| {
        [("crates/bald-env/Cargo.toml", ""), ("crates/bald-env/src/lib.rs", listing), ("README.md", readme)]
    };
    let output = check(&files(listing, readme));
    assert!(output.status.success(), "{output:?}");
    rejected(&files(&undocumented, readme), "BALD_SPACING");
    rejected(&files(listing, &stale), "BALD_GONE");
}
