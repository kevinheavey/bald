use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{bald_ok, clang_object, readelf, readelf_stdout};
use bald_test_support_host_tools::clang_targets;

#[test]
fn sparc_nocopyreloc_leaves_split_borrows_to_the_loader() {
    let target = "sparc64-linux-gnu";
    let Some(t) = TestDir::with_tools(&[readelf()]) else { return };
    if !clang_targets(&[target]) {
        return;
    }
    let flags = ["-target", target, "-fno-pic"];
    let def = clang_object(&t.path("def.s"), ".globl x\n.type x,#object\n.size x,8\n.set x,0x400000\n", &flags);
    let dso = t.path("libx.so");
    bald_ok(&dso, &["-shared"], &[&def]);
    // Both sequences load 0x3fffff. Only the loader knows the value of x.
    let input = clang_object(
        &t.path("use.s"),
        ".text
.globl _start
_start:
sethi %h44(x-1), %l0
or %l0, %m44(x-1), %l0
sllx %l0, 12, %l0
or %l0, %l44(x-1), %l0
sethi %hi(x-1), %l1
or %l1, %lo(x-1), %l1
",
        &flags,
    );
    let partial = t.path("partial.o");
    bald_ok(&partial, &["-r"], &[&input]);
    let exe = t.path("exe");
    for obj in [&input, &partial] {
        bald_ok(&exe, &["-no-pie", "-z", "nocopyreloc", "-z", "notext"], &[obj, &dso]);
        let relocs = readelf_stdout(&["-Wr"], &exe);
        for kind in ["H44", "M44", "L44", "HI22", "LO10"] {
            let name = format!("R_SPARC_{kind}");
            assert!(relocs.lines().any(|line| line.contains(&name) && line.ends_with("x - 1")), "{relocs}");
        }
    }
}
