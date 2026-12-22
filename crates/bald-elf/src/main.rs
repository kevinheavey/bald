#[global_allocator]
static GLOBAL: bald_bumpalloc::Bump = bald_bumpalloc::Bump;

#[expect(clippy::disallowed_methods, reason = "a root: the bald-elf process starts its link here")]
fn main() {
    // As `bald` does for ELF: zeroing whole 2 MiB pages for partly used
    // chunks and buffers costs an x86-64 link more than the TLB saves. The
    // link lifts this while it reads and resolves inputs and while it writes
    // an output that can use large folios.
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    bald_memory_advice::turn_thp_off();
    bald_par::Par::enter(|par| {
        bald_native_process::main_with_version::<false>(par, env!("CARGO_PKG_VERSION"), bald_elf_frontend::link, None);
    });
}
