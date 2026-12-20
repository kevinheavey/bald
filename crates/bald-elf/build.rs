fn main() {
    bald_build_runtime::standalone(&["bald-elf"]);
    // The workspace linker uses the same hot-function list for bald and
    // bald-elf. A separately packaged bald-elf has no sibling list.
    let order = "../bald/symbol-order/x86_64-unknown-linux-gnu.txt";
    if std::env::var("TARGET").as_deref() == Ok("x86_64-unknown-linux-gnu") && std::path::Path::new(order).is_file() {
        println!("cargo:rerun-if-changed={order}");
    }
}
