fn main() {
    bald_lto_build_lib::allocator::allocator_exports("bald");
    bald_build_runtime::universal();
    // scripts/link-ordered.sh reads this list when it links the binary.
    println!("cargo:rerun-if-changed=symbol-order/x86_64-unknown-linux-gnu.txt");
}
