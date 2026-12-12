/// Check native ELF execution before probing runtime prerequisites.
pub fn runtime_host(available: impl FnOnce() -> bool, missing: &str) -> bool {
    if !bald_test_support_base::elf_core::elf_x86_64_host() {
        eprintln!("skipping: host cannot assemble/run x86-64 Linux ELF");
        return false;
    }
    if !available() {
        eprintln!("{missing}");
        return false;
    }
    true
}

/// Run native glibc tests only where a static link is possible.
pub fn glibc_host() -> bool {
    runtime_host(bald_test_support_base::elf_libc::glibc_static_available, "skipping: glibc not installed")
}
