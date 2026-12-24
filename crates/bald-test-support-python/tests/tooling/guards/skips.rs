//! Checks that keep tests which skip, or which nothing runs, in sight.

use std::fs;
use std::process::Output;

use super::super::{python, run, workspace};
use super::{scan_tree, write_tree};

fn report(output: &Output) -> String {
    String::from_utf8_lossy(&[&output.stdout[..], &output.stderr[..]].concat()).into_owned()
}

fn messages(source: &str) -> Output {
    let temporary = tempfile::tempdir().unwrap();
    write_tree(temporary.path(), &[("crates/a/tests/t.rs", source)]);
    scan_tree("check-skip-messages.py", temporary.path())
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn refuses_skips_the_census_cannot_see() {
    for source in [
        // not a skip: input for the guard.
        r#"fn t() { eprintln!("skip: no qemu"); }"#,
        // not a skip: input for the guard.
        r#"fn t() { eprintln!("clang is not installed; not run"); }"#,
        // not a skip: input for the guard.
        r#"const REASON: &str = "skipped: no clang";"#,
        "fn t() {\n    if !available(\"clang\") {\n        return;\n    }\n}",
        "fn t() {\n    if Command::new(\"clang\").arg(\"--version\").output().is_err() {\n        return;\n    }\n}",
        "fn t() {\n    let Some(cc) = which(\"cc\") else { return };\n}",
        "fn t() {\n    let Some(ld) = std::env::var_os(\"BALD_TEST_LD\") else { return };\n}",
    ] {
        let output = messages(source);
        assert_eq!(output.status.code(), Some(1), "{source}: {}", report(&output));
    }
    for source in [
        r#"fn t() { eprintln!("skipping: no qemu"); }"#,
        "fn t() {\n    if !available(\"clang\") {\n        eprintln!(\"skipping: needs clang\");\n        return;\n    }\n}",
        r#"fn t() { println!("{passed} passed, {skipped} skipped"); }"#,
        "fn t() {\n    // not a skip: names what the linker does\n    println!(\"Bald skips empty archives\");\n}",
    ] {
        let output = messages(source);
        assert!(output.status.success(), "{source}: {}", report(&output));
    }
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn census_fails_on_skips_outside_the_allowlist() {
    let temporary = tempfile::tempdir().unwrap();
    let write = |name: &str, contents: &str| {
        let path = temporary.path().join(name);
        fs::write(&path, contents).unwrap();
        path
    };
    let junit = |message: &str| {
        format!(
            "<testsuites><testsuite name=\"a\"><testcase name=\"one\" classname=\"a::t\"><system-err>{message}\
             </system-err></testcase></testsuite></testsuites>"
        )
    };
    let allowlist = write("allowed.txt", "# macOS only\nskipping: needs Xcode\n");
    let census = |arguments: &[&str], report: &str| {
        let report = write("report", report);
        run(python().arg(workspace().join("scripts/test-skip-census.py")).arg(report).args(arguments))
    };
    let allowed = ["--allowlist", allowlist.to_str().unwrap()];
    for (message, passes) in [
        ("running 1 test", true),
        ("skipping: needs Xcode", true),
        ("bald: skipping incompatible libc.so when searching for libc.so", true),
        ("skipping: needs Xcode 15", false),
        // not a skip: input for the census.
        ("skipped, no Xcode", false),
        ("skipping: needs qemu-aarch64", false),
    ] {
        let output = census(&allowed, &junit(message));
        assert_eq!(output.status.success(), passes, "{message}: {}", report(&output));
        let output = census(&["--log", allowed[0], allowed[1]], &format!("== stage ==\n{message}\ndone\n"));
        assert_eq!(output.status.success(), passes, "{message}: {}", report(&output));
    }
    let empty = census(&allowed, "<testsuites></testsuites>");
    assert!(!empty.status.success(), "{}", report(&empty));
}

#[test]
#[ignore = "requires the validation Python toolchain"]
fn refuses_tests_and_fuzzers_that_nothing_runs() {
    let ignored = "#[test]\n#[ignore = \"slow\"]\nfn t() {}\n";
    let table = "scripts/expectations/test-runners.tsv";
    let tree = [
        ("crates/a/tests/slow.rs", ignored),
        ("scripts/fuzz-input.py", ""),
        ("ci.yml", "run: cargo test -p a --test slow -- --ignored\n# fuzz-input\n"),
        ("fuzz.sh", "scripts/fuzz-input.py 60\n"),
    ];
    for (rows, problem) in [
        ("ignored\ta/slow\tci.yml\nfuzzer\tfuzz-input\tfuzz.sh\n", None),
        ("ignored\ta/slow\tmanual: slow\nfuzzer\tfuzz-input\tfuzz.sh\n", None),
        ("fuzzer\tfuzz-input\tfuzz.sh\n", Some("ignored a/slow: nothing runs it")),
        ("ignored\ta/slow\tmanual:\nfuzzer\tfuzz-input\tfuzz.sh\n", Some("gives no reason")),
        ("ignored\ta/slow\tci.yml\nfuzzer\tfuzz-input\tci.yml\n", Some("does not mention fuzz-input")),
        ("ignored\ta/slow\tfuzz.sh\nfuzzer\tfuzz-input\tfuzz.sh\n", Some("does not mention slow")),
        (
            "ignored\ta/slow\tci.yml\nfuzzer\tfuzz-input\tfuzz.sh\nfuzzer\tfuzz-old\tfuzz.sh\n",
            Some("no fuzzer fuzz-old"),
        ),
    ] {
        let temporary = tempfile::tempdir().unwrap();
        write_tree(temporary.path(), &tree);
        write_tree(temporary.path(), &[(table, rows)]);
        let output = scan_tree("check-test-runners.py", temporary.path());
        assert_eq!(output.status.success(), problem.is_none(), "{rows}: {}", report(&output));
        if let Some(problem) = problem {
            assert!(report(&output).contains(problem), "{rows}: {}", report(&output));
        }
    }
}
