#[global_allocator]
static GLOBAL: bald_bumpalloc::Bump = bald_bumpalloc::Bump;

fn main() {
    bald_native_process::main_with_version::<true>(env!("CARGO_PKG_VERSION"), bald_pe_frontend::link, None);
}
