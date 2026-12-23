#![cfg(all(target_os = "linux", target_arch = "x86_64", not(kani)))]
#![forbid(unsafe_code)]

// Run the linker independently from the validator using the same argv.
use std::fs;
use std::os::unix::process::CommandExt;
use std::process::Command;

#[test]
fn archive_extraction_follows_the_driver_even_when_the_argv_otherwise_matches() {
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let Some(validator) = std::env::var_os("BALD_INTERNAL_TEST_VALIDATOR") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_VALIDATOR is not set");
        return;
    };
    let linker = fs::canonicalize(linker).unwrap();
    let validator = fs::canonicalize(validator).unwrap();
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let run = |cmd: &mut Command| {
        let out = cmd.current_dir(dir).output().unwrap();
        assert!(out.status.success(), "{cmd:?} {out:?}");
    };
    for (name, source) in [
        ("start.o", ".globl _start\n_start: call choose\nret\n"),
        ("batch.o", ".globl _start\n_start: call standalone\ncall choose\nret\n"),
        ("standalone.o", ".globl standalone\nstandalone: nop\nret\n"),
        ("first.o", ".globl choose\nchoose: mov $1,%eax\nret\n"),
        ("later.o", ".globl choose\nchoose: mov $2,%eax\nret\n"),
        ("chain.o", ".globl choose\nchoose: call finish\nret\n"),
        ("finish.o", ".globl finish\nfinish: mov $3,%eax\nret\n"),
    ] {
        fs::write(dir.join("input.s"), source).unwrap();
        run(Command::new("as").args(["--64", "-o", name, "input.s"]));
    }
    for (name, member) in
        [("early.a", "first.o"), ("late.a", "later.o"), ("chain.a", "chain.o"), ("tail.a", "finish.o")]
    {
        run(Command::new("ar").args(["rcs", name, member]));
    }
    run(Command::new("ar").args(["rcs", "batch.a", "finish.o", "standalone.o", "chain.o"]));
    run(Command::new("ar").args(["rcsT", "thin.a", "first.o"]));
    let flags = ["--no-fork", "--no-incremental", "--build-id=none", "-static", "-s", "-e", "_start", "-o", "out"];
    let check = |driver: &str, inputs: &[&str], expected: i32| {
        let result = Command::new(&validator)
            .env_clear()
            .current_dir(dir)
            .args(["--invocation", driver])
            .args(flags)
            .args(inputs)
            .output()
            .unwrap();
        assert_eq!(result.status.code(), Some(expected), "{driver} {inputs:?}: {result:?}");
        if expected == 1 {
            assert!(String::from_utf8_lossy(&result.stderr).contains("unrelocated byte"), "{result:?}");
        }
    };
    let link = |driver: &str, inputs: &[&str]| {
        run(Command::new(&linker).env_clear().arg0(driver).args(flags).args(inputs));
        check(driver, inputs, 0);
    };
    let competing = ["early.a", "start.o", "late.a"];
    for driver in ["ld.bfd", "ld.lld"] {
        link(driver, &competing);
        // Exchange the two potential winners under the *same* driver. This
        // preserves stack policy and leaves only the member bytes wrong.
        check(driver, &["late.a", "start.o", "early.a"], 1);
        for operands in [
            &["early.a", "start.o"][..],
            &["batch.o", "batch.a"],
            &["start.o", "--start-group", "tail.a", "chain.a", "--end-group"],
            &["start.o", "tail.a", "chain.a", "tail.a"],
            &["start.o", "--whole-archive", "tail.a", "--no-whole-archive", "late.a"],
        ] {
            link(driver, operands);
        }

        // Keep the thin archive and its index intact. The external member
        // changes to a same-size provider with the same symbol table.
        let thin = ["start.o", "thin.a"];
        link(driver, &thin);
        let first = dir.join("first.o");
        let original = fs::read(&first).unwrap();
        fs::copy(dir.join("later.o"), &first).unwrap();
        check(driver, &thin, 1);
        let bad = Command::new(&validator)
            .env_clear()
            .current_dir(dir)
            .args(["--json", "--invocation", driver])
            .args(flags)
            .args(thin)
            .output()
            .unwrap();
        assert_eq!(bad.status.code(), Some(1));
        let record: serde_json::Value = serde_json::from_slice(&bad.stdout).unwrap();
        let origin = &record["profile"]["origins"][1];
        assert_eq!(origin["operand"], 1);
        assert!(origin["path"].as_str().unwrap().ends_with("thin.a"));
        assert_eq!(origin["archive_member"]["name"], "first.o");
        assert_eq!(origin["archive_member"]["thin"], true);
        assert!(record["first_failure"].as_str().unwrap().contains("input 1, section"));
        fs::write(first, original).unwrap();
    }
}
