fn main() {
    bald_lto_build_lib::allocator::allocator_exports("bald-wasm-lto");
    bald_build_runtime::standalone(&["bald-wasm", "bald-wasm-lto"]);
}
