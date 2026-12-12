#[global_allocator]
static GLOBAL: bald_bumpalloc::Bump = bald_bumpalloc::Bump;

#[expect(clippy::disallowed_methods, reason = "a root: the bald-macho process starts its link here")]
fn main() {
    bald_par::Par::enter(|par| {
        bald_native_process::main_with_version::<false>(
            par,
            env!("CARGO_PKG_VERSION"),
            bald_macho_frontend::link,
            None,
        );
    });
}
