use super::*;
use crate::{emit, graph::Graph};
use std::process::Command;

mod merge;

const FIXTURE: &str = include_str!("../../fixtures/reach/joins.rs");
const PAYLOAD: &str = r#"
#[test]
fn original_allocation_survives() {
    for scoped in [false, true] {
        let allocation = Box::new(0x1234_5678_9abc_def0u64);
        let ptr = std::ptr::from_ref(&*allocation);
        let error = std::panic::catch_unwind(move || {
            let task = move || -> () { std::panic::resume_unwind(allocation) };
            if scoped {
                with_stack::<(), 2097152>(task).unwrap();
            } else {
                collect(thread::spawn(task));
            }
        }).unwrap_err();
        let original = error.downcast::<u64>().unwrap();
        assert_eq!(std::ptr::from_ref(&*original), ptr);
        assert_eq!(*original, 0x1234_5678_9abc_def0u64);
    }
}
"#;

fn fixture(root: &Path, text: &str) -> Result<Package> {
    let src = root.join("src");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), text)?;
    Ok(Package { src, edition: "2024".into(), test: true, ..Default::default() })
}

fn native(dir: &Path, file: &Path) -> Result<()> {
    let executable = dir.join("native");
    ensure!(
        Command::new("rustc")
            .args(["--edition=2024", "--test", "-O", "-Cpanic=unwind"])
            .arg(file)
            .arg("-o")
            .arg(&executable)
            .status()?
            .success(),
        "join Rust test compilation"
    );
    ensure!(Command::new(executable).status()?.success(), "join Rust payload check");
    Ok(())
}

#[test]
fn only_forward_std_payloads() -> Result<()> {
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let temp = tempfile::tempdir()?;
    let p = fixture(temp.path(), &format!("{FIXTURE}\n{PAYLOAD}"))?;
    let lib = p.src.join("lib.rs");
    native(temp.path(), &lib)?;
    let edit = apply(&p.src, "probe", &p, &r)?;
    assert_eq!(edit["sites"].as_array().unwrap().len(), 2);
    for handle in ["scoped", "unscoped"] {
        assert!(edit["sites"].as_array().unwrap().iter().any(|site| site["handle"] == handle));
    }
    let staged = fs::read_to_string(&lib)?;
    assert_eq!(staged.matches("::IntoPayload::payload(").count(), 2);
    assert!(staged.contains("Builder::new().stack_size(SIZE).spawn_scoped(scope, work)?"));
    assert!(staged.contains("propagate(crate::__rattle_threads::IntoPayload::payload(error))"));
    native(temp.path(), &lib)?;

    let reject = |text: &str, why: &str| -> Result<()> {
        let root = tempfile::tempdir()?;
        let p = fixture(root.path(), text)?;
        let err = apply(&p.src, "probe", &p, &r).unwrap_err();
        ensure!(format!("{err:#}").contains(why), "expected {why}, got {err:#}");
        Ok(())
    };
    const FAKE: &str = r#"
        struct Fake;
        impl Fake { fn join(self) -> std::thread::Result<u8> { Ok(1) } }
        fn check(x: Fake) -> u8 { x.join().unwrap_or_else(|e|std::panic::resume_unwind(e)) }
    "#;
    const JOIN: &str =
        "fn check(x: std::thread::JoinHandle<u8>) -> u8 { x.join().unwrap_or_else(|e|std::panic::resume_unwind(e)) }";
    reject(FAKE, "no direct std thread")?;
    reject(
        &JOIN.replace("std::panic::resume_unwind(e)", "std::panic::resume_unwind(Box::new(7u8))"),
        "no direct std thread",
    )?;
    reject(
        &format!(
            "fn resume_unwind(_: Box<dyn std::any::Any+Send>) -> ! {{ panic!() }} {}",
            JOIN.replace("std::panic::", "")
        ),
        "no direct std thread",
    )?;
    reject(&format!("#[cfg(test)] {JOIN}"), "differ in test mode")?;
    reject(&format!("{JOIN} mod __rattle_threads {{}}"), "thread helper collision")?;
    Ok(())
}

#[test]
#[ignore = "requires staged Rattle and Bazel"]
fn verified_scoped_and_unscoped() -> Result<()> {
    let graph = Graph::new();
    let r = Resolver::new(&graph)?;
    let temp = tempfile::tempdir()?;
    let p = fixture(temp.path(), FIXTURE)?;
    let (root, _) = crate::staging::workspace()?;
    let (label, changes) = emit::generate(&root, "join_fixture", &p, &BTreeMap::new(), &r)?;
    ensure!(changes.iter().any(|e| e["rule"] == "abort on thread panic"), "missing join conversion");
    assert_eq!(fs::read_to_string(p.src.join("lib.rs"))?, FIXTURE);
    ensure!(
        Command::new("bazel")
            .current_dir(&root)
            .args(["test", "--jobs=2", "--test_output=all", &format!("{label}:check")])
            .status()?
            .success(),
        "Rattle thread tests"
    );
    let log =
        fs::read_to_string(root.join("bazel-testlogs").join(label.trim_start_matches("//")).join("check/test.log"))?;
    for needle in ["join_fixture::borrow_and_collect", "join_fixture::panicking_child", "2 passed, 0 failed"] {
        ensure!(log.contains(needle), "missing {needle}: {log}");
    }
    println!("join fixture {label}");
    Ok(())
}
