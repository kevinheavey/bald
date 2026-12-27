#![cfg(target_os = "linux")]

use bald_test_support_host_tools::asm_links::AsmLinks;

#[test]
fn i386_copy_uses_the_sized_alias_of_the_selected_provider() {
    let Some(t) = AsmLinks::with_tools(&["clang", "readelf"]) else { return };
    let ld = t.bald("ld.lld");
    let object = |name: &str, source: &str| t.obj_for(name, "i386-linux-gnu", &[], source);
    let library = object(
        "lib",
        ".data\n.weak head\n.type head,@object\nhead:\n.globl whole\n.type whole,@object\n.size whole,8\nwhole: .long 42,77\n",
    );
    t.link_to_ok(&ld, "lib.so", &["-shared", &library], false);
    for body in ["mov head,%eax", "mov head,%eax; add whole+4,%eax", "mov whole+4,%eax; add head,%eax"] {
        let main = object("main", &format!(".globl _start\n_start: {body}\n"));
        t.link_ok(&ld, &[&main, "lib.so"]);
        let relocs = t.readelf("-rW");
        let copies: Vec<_> = relocs.lines().filter(|line| line.contains("R_386_COPY")).collect();
        assert_eq!(copies.len(), 1, "{relocs}");
        assert!(copies[0].ends_with(" whole"), "{relocs}");
        let head = t.symbol("head");
        let whole = t.symbol("whole");
        assert_eq!(head[1], whole[1]);
        assert_eq!(head[2], "0");
        assert_eq!(whole[2], "8");
    }

    // An earlier provider wins whole, so its size cannot rescue head.
    let other = object("other", ".data\n.globl whole\n.type whole,@object\n.size whole,8\nwhole: .long 1,2\n");
    t.link_to_ok(&ld, "other.so", &["-shared", &other], false);
    let main = object("only", ".globl _start\n_start: mov head,%eax\n");
    let output = t.link(&ld, &[&main, "other.so", "lib.so"]);
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success());
    assert!(error.contains("zero-sized object head") && error.contains("referenced by only.o"), "{error}");
}
