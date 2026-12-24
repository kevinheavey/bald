use bald_test_support_base::{elf_core::TestDir, elf_libc::glibc_static_available};

/// Check native ELF execution before probing runtime prerequisites.
pub fn runtime_host(available: impl FnOnce() -> bool, missing: &str) -> bool {
    if !bald_test_support_base::elf_core::elf_x86_64_host() {
        eprintln!("skipping: host cannot assemble/run x86-64 Linux ELF");
        return false;
    }
    if !available() {
        bald_test_support_base::print_skip(missing);
        return false;
    }
    true
}

/// Run native glibc tests only where a static link is possible.
pub fn glibc_host() -> bool {
    runtime_host(glibc_static_available, "skipping: glibc not installed")
}

/// Create a directory only on hosts that support native glibc tests.
pub fn glibc_fixture() -> Option<TestDir> {
    glibc_host().then(TestDir::new)
}

/// As [`glibc_fixture`], with a test-specific message for a missing toolchain.
pub fn glibc_fixture_or_skip(missing: &str) -> Option<TestDir> {
    runtime_host(glibc_static_available, missing).then(TestDir::new)
}
