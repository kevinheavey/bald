mod allocator;

#[global_allocator]
static GLOBAL: bald_bumpalloc::Bump = bald_bumpalloc::Bump;

fn main() {
    let before = nix::sys::prctl::get_thp_disable().unwrap();
    // SAFETY: option 23 is arena_reserve in the pinned mimalloc.
    let reserve = unsafe { mold_mimalloc_sys::mi_option_get(23) };
    allocator::configure();
    let after = nix::sys::prctl::get_thp_disable().unwrap();
    let args = std::env::args_os().len();
    let set = bald_env::mimalloc_set("ALLOW_THP");
    let mut data = vec![7u8; 65536];
    data.resize(90001, 11);
    assert_eq!(data[65535], 7);
    assert_eq!(data[65536], 11);
    bald_memory_advice::process_heap::defer();
    bald_memory_advice::process_heap::advise();
    println!("startup {before} {after} {reserve} {set} {args}");
}
