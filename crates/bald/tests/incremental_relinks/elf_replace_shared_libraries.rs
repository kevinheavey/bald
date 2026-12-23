#![cfg(target_os = "linux")]
use crate::support::checked;
use bald_test_support_base::bald_executable;
use bald_test_support_base::elf_tools::available;
use std::path::Path;
use std::process::Command;

fn dynamic_symbols(image: &Path) -> String {
    let output = Command::new("readelf").args(["-W", "--dyn-syms"]).arg(image).output().unwrap();
    String::from_utf8_lossy(&output.stdout).into_owned()
}

#[test]
fn gnu_patch_exports_a_function_that_was_hidden() {
    bald_test_support_host_tools::skip_unless!(
        available("gcc") && available("readelf"),
        "skipping: gcc or readelf not available"
    );
    let dir = &bald_test_support_drivers::scratch_dir();
    std::os::unix::fs::symlink(bald_executable(), dir.join("ld")).unwrap();
    let bin = format!("-B{}", dir.display());
    let cache = dir.join("cache");
    let cache = cache.to_str().unwrap();
    let write = |name: &str, text: &str| std::fs::write(dir.join(name), text).unwrap();
    write(
        "a.c",
        "int api(int x) { return x + 1; }\n__attribute__((visibility(\"hidden\"))) int extra(int x) { return x + 1; }\n",
    );
    write("b.c", "int api(int); int twice(int x) { return api(x) * 2; }\n");
    checked(dir, "gcc", "0", &["-O1", "-fPIC", "-c", "a.c", "b.c"]);
    let link = |out: &str, cache: &str, extra: &str| {
        checked(dir, "gcc", cache, &[&bin, "-shared", "-Wl,-soname,libx.so", "a.o", "b.o", "-o", out, extra])
    };
    link("libx.so", cache, "-Wl,--incremental,--no-fork");
    // The edit: `extra` is part of the API again, its body the same size.
    write("a.c", "int api(int x) { return x + 1; }\nint extra(int x) { return x + 2; }\n");
    checked(dir, "gcc", "0", &["-O1", "-fPIC", "-c", "a.c"]);
    let stats = link("libx.so", cache, "-Wl,--incremental,--no-fork,--stats");
    std::fs::create_dir(dir.join("fresh")).unwrap();
    link("fresh/libx.so", "0", "-Wl,--no-fork");
    assert!(dynamic_symbols(&dir.join("fresh/libx.so")).contains(" extra"), "the fresh link exports extra");
    write("main.c", "#include <stdio.h>\nint extra(int);\nint main(void) { printf(\"%d\\n\", extra(1)); return 0; }\n");
    checked(dir, "gcc", "0", &["-O1", "main.c", "-o", "main", "-Lfresh", "-lx"]);
    let run = |libraries: &str| {
        let output = Command::new(dir.join("main")).env("LD_LIBRARY_PATH", dir.join(libraries)).output().unwrap();
        (
            output.status.success(),
            String::from_utf8_lossy(&output.stdout).into_owned(),
            String::from_utf8_lossy(&output.stderr).into_owned(),
        )
    };
    assert_eq!(run("fresh").1, "3\n");
    let (ok, out, err) = run(".");
    assert!(
        ok && out == "3\n",
        "the patched library does not export extra: {out:?} {err}\n{}\n{stats}",
        dynamic_symbols(&dir.join("libx.so"))
    );
}

/// Code that calls a function the loader may bind elsewhere must go through
/// its procedure linkage entry, which `R_X86_64_PC32` does not ask for: a
/// full link of a library refuses it. A patch put a stub in between.
#[test]
fn patch_refuses_a_direct_call_a_library_cannot_bind() {
    bald_test_support_host_tools::skip_unless!(
        cfg!(target_arch = "x86_64") && available("gcc"),
        "skipping: gcc for x86-64 not available"
    );
    let dir = &bald_test_support_drivers::scratch_dir();
    std::os::unix::fs::symlink(bald_executable(), dir.join("ld")).unwrap();
    let bin = format!("-B{}", dir.display());
    let write = |call: &str| {
        let text = format!(
            ".globl api, twice\napi: .cfi_startproc\nret\n.cfi_endproc\n.type twice, @function\n\
             twice: .cfi_startproc\n.byte 0xe8\n{call}\nret\n.cfi_endproc\n\
             .section .note.GNU-stack,\"\",@progbits\n"
        );
        std::fs::write(dir.join("a.s"), text).unwrap();
        checked(dir, "gcc", "0", &["-c", "a.s"]);
    };
    std::fs::write(dir.join("b.s"), ".text\n.globl other\n.type other, @function\nother: ret\n").unwrap();
    checked(dir, "gcc", "0", &["-c", "b.s"]);
    let link = |cache: &Path| {
        let args = [&bin, "-shared", "-nostdlib", "-Wl,--incremental,--no-fork,--stats", "a.o", "b.o", "-o", "libx.so"];
        Command::new("gcc").current_dir(dir).env("BALD_CACHE", cache).args(args).output().unwrap()
    };
    let cache = dir.join("cache");
    write(".reloc ., R_X86_64_PLT32, other-4\n.long 0");
    assert!(link(&cache).status.success());
    write(".reloc ., R_X86_64_PC32, other-4\n.long 0");
    let relink = link(&cache);
    let text = String::from_utf8_lossy(&relink.stderr);
    assert!(!relink.status.success() && text.contains("cannot bind to a preemptible symbol"), "{text}");
}

/// A moved function leaves a jump at the address it is exported by. Data
/// among the code, marked as a function by mistake, was exported there too
/// once marked as data, so other modules read the jump's bytes.
#[test]
fn data_that_was_marked_as_a_function_is_not_exported_as_its_jump() {
    bald_test_support_host_tools::skip_unless!(
        cfg!(target_arch = "x86_64") && available("gcc"),
        "skipping: gcc for x86-64 not available"
    );
    let dir = &bald_test_support_drivers::scratch_dir();
    std::os::unix::fs::symlink(bald_executable(), dir.join("ld")).unwrap();
    let bin = format!("-B{}", dir.display());
    let cache = dir.join("cache");
    let library = |kind: &str, value: u32, padding: &str| {
        let text = format!(
            ".globl table, code\n.type table, {kind}\n.balign 4\ntable: .long {value}\n.size table, .-table\n\
             .type code, @function\ncode: .cfi_startproc\n{padding}ret\n.cfi_endproc\n.size code, .-code\n\
             .section .note.GNU-stack,\"\",@progbits\n"
        );
        std::fs::write(dir.join("a.s"), text).unwrap();
        checked(dir, "gcc", "0", &["-c", "a.s"]);
        let args = [&bin, "-shared", "-nostdlib", "-Wl,--incremental,--no-fork,--stats", "a.o", "-o", "libx.so"];
        checked(dir, "gcc", cache.to_str().unwrap(), &args)
    };
    library("@function", 7, "");
    let main = "extern const int table; int main(void) { return table != 9; }\n";
    std::fs::write(dir.join("main.c"), main).unwrap();
    checked(dir, "gcc", "0", &["-fPIC", "-no-pie", "main.c", "-o", "main", "-L.", "-lx", "-Wl,-rpath,$ORIGIN"]);
    let log = library("@object", 9, &"nop\n".repeat(40));
    assert!(Command::new(dir.join("main")).status().unwrap().success(), "{log}");
}
