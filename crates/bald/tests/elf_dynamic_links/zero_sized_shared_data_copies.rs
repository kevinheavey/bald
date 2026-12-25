#![cfg(target_os = "linux")]
//! A zero-sized shared data definition (`int zero[0]`) referenced from
//! non-PIC code: GNU-personality bald gives it a zero-sized `.bss`
//! definition without a `COPY` relocation and the program sees the
//! library's address, while bald's ld.lld refuses the link.

use bald_test_support_base::elf_core::elf_x86_64_host;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::uncached_in;
use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::gcc_links::GccLinks;
use bald_test_support_host_tools::have;

const LIBRARY: &str = "int zero[0]; int *lib_zero(void){return zero;}";

#[test]
fn non_pic_references_to_zero_sized_shared_data_need_no_copy() {
    bald_test_support_host_tools::skip_unless!(
        elf_x86_64_host() && have(&["gcc", "readelf", "nm"]),
        "skipping: needs gcc, readelf and nm on an x86-64 Linux ELF host"
    );
    let t = GccLinks::new();
    t.write("lib.c", LIBRARY);
    t.run("gcc", &["-shared", "-fPIC", "lib.c", "-o", "libl.so"]);
    t.write("main.c", "extern int zero[]; int *lib_zero(void); int main(){return zero!=lib_zero();}");
    let gnu = t.linker_dir("gnu", "ld.bfd", None);
    t.link(&gnu, "bfd", &["-fno-pic", "-no-pie", "main.c", "-L.", "-ll", "-Wl,-rpath,$ORIGIN"], "out");
    t.run(t.path("out"), &[]);
    assert!(!String::from_utf8(t.run("readelf", &["-rW", "out"])).unwrap().contains("COPY"));
    assert!(String::from_utf8(t.run("nm", &["-D", "out"])).unwrap().contains(" zero"));
    let lld = t.linker_dir("lld", "ld.lld", None);
    let refused = uncached_in("gcc", t.path(""))
        .arg(format!("-B{}/", lld.display()))
        .args(["-fuse-ld=lld", "-fno-pic", "-no-pie", "main.c", "-L.", "-ll", "-o", "bad"])
        .output()
        .unwrap();
    assert!(!refused.status.success());
}

#[test]
fn zero_sized_shared_data_gets_an_empty_bss_definition() {
    let Some(t) = AsmLinks::with_tools(&["clang", "readelf"]) else { return };
    let ld = t.bald("ld.bfd");
    for (target, machine, instructions) in [
        ("aarch64-linux-gnu", "aarch64linux", "adrp x0, zero\nadd x0, x0, :lo12:zero\nret"),
        ("x86_64-linux-gnu", "elf_x86_64", "mov $zero, %rax\nret"),
    ] {
        let library = t.compile("clang", "lib.c", &[&format!("--target={target}"), "-fPIC"], LIBRARY);
        t.link_to_ok(&ld, "libl.so", &["-m", machine, "-shared", &library], false);
        let main = t.obj_for("m", target, &[], &format!(".text\n.globl _start\n_start: {instructions}\n"));
        t.link_ok(&ld, &["-m", machine, &main, "libl.so"]);
        let symbols = readelf_stdout(&["--dyn-syms", "-W"], &t.path("out"));
        let zero: Vec<&str> = symbols
            .lines()
            .find(|line| line.ends_with(" zero"))
            .unwrap_or_else(|| panic!("{target}: {symbols}"))
            .split_whitespace()
            .collect();
        assert_eq!(zero[2], "0", "{target}");
        assert_ne!(zero[6], "UND", "{target}");
        let sections = t.readelf("-SW");
        let index = format!("[{:>2}] .bss ", zero[6]);
        assert!(sections.contains(&index), "{target}: {sections}");
        assert!(!t.readelf("-rW").contains("COPY"), "{target}");
    }
}

/// The program and the library then share an empty place in the program, so neither sees the library's
/// value. GNU ld 2.42 is silent. A pointer in writable data needs no copy and no warning.
#[test]
fn gnu_mode_warns_once_that_a_variable_without_a_size_is_not_copied() {
    let Some(t) = AsmLinks::with_tools(&["clang"]) else { return };
    let ld = t.bald("ld.bfd");
    let target = "x86_64-linux-gnu";
    let library = t.obj_for(
        "lib",
        target,
        &[],
        ".data\n.globl bare, sized\n.type bare,@object\nbare: .quad 8\n\
         .type sized,@object\n.size sized,8\nsized: .quad 9\n",
    );
    t.link_to_ok(&ld, "libl.so", &["-m", "elf_x86_64", "-shared", &library], false);
    for (name, body, warnings) in [
        ("twice", "mov bare(%rip), %rax\nlea bare(%rip), %rax", 1),
        ("sized", "mov sized(%rip), %rax", 0),
        ("pointer", ".data\n.quad bare", 0),
        ("got", "mov bare@GOTPCREL(%rip), %rax", 0),
    ] {
        let main = t.obj_for(name, target, &[], &format!(".text\n.globl _start\n_start: {body}\n"));
        let out =
            uncached_in(&ld, t.path("")).args(["-m", "elf_x86_64", &main, "libl.so", "-o", name]).output().unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{name}: {stderr}");
        assert_eq!(
            stderr.matches("`bare' has no size in libl.so, so its value is not copied").count(),
            warnings,
            "{name}: {stderr}"
        );
    }
}
