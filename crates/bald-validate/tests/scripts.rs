#![cfg(all(target_os = "linux", target_arch = "x86_64", not(kani)))]
#![forbid(unsafe_code)]

use std::fs;
use std::os::unix::process::CommandExt;
use std::process::Command;

#[test]
fn nested_script_search_rejects_a_stale_winner_even_with_an_unchanged_script() {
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
    fs::create_dir(dir.join("scripts")).unwrap();
    fs::create_dir(dir.join("base")).unwrap();
    for (name, source) in [
        ("start.o", ".globl _start\n_start: call choose\nret\n"),
        ("chain.o", ".globl choose\nchoose: call finish\nret\n"),
        ("earlier.o", ".globl finish\nfinish: mov $1,%eax\nret\n"),
        ("later.o", ".globl finish\nfinish: mov $2,%eax\nret\n"),
    ] {
        fs::write(dir.join("input.s"), source).unwrap();
        run(Command::new("as").args(["--64", "-o", name, "input.s"]));
    }
    for (name, member) in [("scripts/chain.a", "chain.o"), ("base/tail.a", "later.o"), ("early.a", "earlier.o")] {
        run(Command::new("ar").args(["rcs", name, member]));
    }
    fs::write(dir.join("scripts/libwrap.a"), "OUTPUT_FORMAT(elf64-x86-64)\nGROUP(inner.ld chain.a)\n").unwrap();
    let args = [
        "--no-fork",
        "--no-incremental",
        "--build-id=none",
        "-static",
        "-s",
        "-e",
        "_start",
        "-o",
        "out",
        "start.o",
        "-Lbase",
        "-Lscripts",
        "-lwrap",
        "early.a",
    ];
    for driver in ["ld.bfd", "ld.lld"] {
        let check = |status, reason: &str| {
            let out = Command::new(&validator)
                .env_clear()
                .current_dir(dir)
                .args(["--invocation", driver])
                .args(args)
                .output()
                .unwrap();
            assert_eq!(out.status.code(), Some(status), "{driver} {out:?}");
            assert!(String::from_utf8_lossy(&out.stderr).contains(reason), "{out:?}");
        };
        let link = || {
            run(Command::new(&linker).env_clear().arg0(driver).args(args));
            check(0, "");
        };
        let script = dir.join("scripts/inner.ld");
        let text = "INPUT(AS_NEEDED(tail.a))\n";
        fs::write(&script, text).unwrap();
        link();
        // A new candidate beside inner.ld beats the existing -L result.
        let adjacent = dir.join("scripts/tail.a");
        fs::copy(dir.join("early.a"), &adjacent).unwrap();
        check(1, "unrelocated byte");
        link();
        fs::write(&script, format!("{text}unexplained = 42;\n")).unwrap();
        check(2, "unsupported");
        fs::remove_file(adjacent).unwrap();
    }
}
