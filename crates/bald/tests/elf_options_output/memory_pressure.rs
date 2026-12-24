#![cfg(target_os = "linux")]
use bald_test_support_drivers::{CheckedCommand, uncached, write_fixture};
use std::process::Command;

/// GNU ld (and ld.lld) link a trivial static program under any address-space
/// limit (`ulimit -v`) that leaves room for their small working set; GNU ld
/// 2.44 links this one under a 100 MiB limit. The worker threads' glibc arenas
/// and stacks then cannot be mapped: with four threads the link aborts ("Fatal
/// glibc error: failed to register TLS destructor: out of memory", killed by
/// SIGABRT) under 768-832 MiB limits and fails with "Resource temporarily
/// unavailable (os error 11)" from thread creation under 1216-1280 MiB limits,
/// while it succeeds under smaller limits such as 704 MiB. Observable: builds
/// in address-space-limited CI containers or sandboxes fail (non-monotonically
/// in the limit) with a crash for links the reference linker handles; on hosts
/// with more cores the default thread count widens the failing windows.
#[test]
fn address_space_limit_does_not_crash_a_trivial_link() {
    let dir = tempfile::tempdir().unwrap();
    let source = write_fixture(
        dir.path().join("start.s"),
        ".globl _start\n_start:\n mov $60, %eax\n xor %edi, %edi\n syscall\n",
    );
    let object = dir.path().join("start.o");
    match Command::new("as").arg(&source).arg("-o").arg(&object).status() {
        Ok(status) if status.success() => {}
        _ => {
            eprintln!("skipping: as is unavailable");
            return;
        }
    }
    let bald = bald_test_support_base::bald_bfd_executable();
    let mut failures = Vec::new();
    // Limits far above what the link needs. The program itself takes about 360 MiB in a debug build. Failures
    // can come in windows of a few MiB, so the steps are small where little is left beside it.
    for mib in (560..800).step_by(8).chain((832..=1536).step_by(64)) {
        let output = dir.path().join(format!("out{mib}"));
        let out = uncached("bash")
            .arg("-c")
            .arg(format!("ulimit -v {} && exec \"$0\" \"$@\"", mib * 1024))
            .arg(&bald)
            .arg("--threads=4")
            .output_file(&output)
            .arg(&object)
            .output()
            .unwrap();
        if !out.status.success() || !output.exists() {
            failures.push(format!(
                "{mib} MiB: status {:?}: {}",
                out.status,
                String::from_utf8_lossy(&out.stderr).lines().next().unwrap_or("")
            ));
        }
    }
    assert!(failures.is_empty(), "trivial link failed under address-space limits:\n{}", failures.join("\n"));
}
