//! Check guard initialization, fork inheritance, and diversity across exec.
#![cfg(target_os = "linux")]

use bald_test_support_base::cross::{Cross, sysroot_path};
use bald_test_support_cross_tools::aarch64_glibc;
use std::collections::BTreeSet;
use std::io::{Read, Write};
use std::process::{Command, Stdio};

const TAG_BYTES: usize = 32;
const SAMPLES: usize = 17;
const MIN_DISTINCT: usize = 9;

fn guard_tag(test: &Cross, key: &[u8; TAG_BYTES]) -> Option<(bool, [u8; TAG_BYTES])> {
    let interpreter = sysroot_path(test.sysroot);
    let mut child = Command::new(test.qemu)
        .env_remove("LD_AUDIT")
        .env_remove("LD_LIBRARY_PATH")
        .env_remove("LD_PRELOAD")
        .env_remove("QEMU_SET_ENV")
        .env_remove("QEMU_UNSET_ENV")
        .arg("-L")
        .arg(interpreter)
        .arg(test.path("guard"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("start guard fixture");
    let written = child.stdin.take().unwrap().write_all(key);
    let result = child.wait_with_output().expect("wait for guard fixture");
    if result.status.code() == Some(77) {
        return None;
    }
    assert!(result.status.success(), "guard fixture exited with {}", result.status);
    written.expect("send equality key to guard fixture");
    let [fallback, tag @ ..] = result.stdout.as_slice() else {
        panic!("guard fixture returned an empty result");
    };
    assert!(matches!(fallback, 0 | 1), "invalid fallback flag");
    Some((*fallback == 1, tag.try_into().expect("guard tag length")))
}

fn guard_freshness(pointer: bool, static_link: bool) {
    let Some(test) = aarch64_glibc() else { return };
    test.write("guard.c", include_str!("fixtures/glibc/guard_freshness.c"));
    let mut args = vec!["guard.c", "-O2", "-fPIC", "-fstack-protector-all"];
    if static_link {
        args.push("-static");
    }
    if pointer {
        args.push(if static_link { "-DSTATIC_POINTER_GUARD" } else { "-DPOINTER_GUARD" });
    }
    args.extend(["-o", "guard"]);
    test.cc(&args);

    let mut key = [0u8; TAG_BYTES];
    std::fs::File::open("/dev/urandom").unwrap().read_exact(&mut key).unwrap();
    let mut tags = BTreeSet::new();
    let mut fallbacks = 0;
    for index in 0..SAMPLES {
        let Some((fallback, tag)) = guard_tag(&test, &key) else {
            assert_eq!(index, 0, "kernel hashing stopped working during test");
            eprintln!("skipping: guard check: AF_ALG HMAC unavailable");
            return;
        };
        tags.insert(tag);
        fallbacks += usize::from(fallback);
    }
    assert!(
        tags.len() >= MIN_DISTINCT || fallbacks >= MIN_DISTINCT,
        "expected fresh guards or the glibc fallback across execs, got {} distinct tags and {fallbacks} fallbacks",
        tags.len()
    );
}

#[test]
fn tst_stackguard1() {
    guard_freshness(false, false);
}

#[test]
fn tst_stackguard1_static() {
    guard_freshness(false, true);
}

#[test]
fn tst_ptrguard1() {
    guard_freshness(true, false);
}

#[test]
fn tst_ptrguard1_static() {
    guard_freshness(true, true);
}
