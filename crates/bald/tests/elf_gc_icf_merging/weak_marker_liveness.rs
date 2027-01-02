#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use bald_test_support_base::elf_core::{TestDir, elf_x86_64_host, run};
use bald_test_support_base::{bald_as, bald_bfd_executable};
use bald_test_support_drivers::{CheckedCommand, uncached};
use bald_test_support_host_tools::skip_unless;
use std::process::Command;

#[test]
fn collected_and_retained_markers_cover_the_64_name_boundary() {
    skip_unless!(elf_x86_64_host());
    for count in [1, 63, 64, 65] {
        let mut t = TestDir::new();
        let mut source = String::from(".text\n.globl _start\n_start:\n");
        for index in 0..count {
            let retained = count == 64 || (count != 1 && index % 3 == 0);
            if retained {
                source.push_str(&format!("mov value_{index}(%rip),%eax\n"));
            }
            source.push_str(&format!(
                ".weak __start_marker_{index}\nlea __start_marker_{index}(%rip),%rax\n\
                 test %rax,%rax\n{} fail\n",
                if retained { "jz" } else { "jnz" }
            ));
        }
        source.push_str("mov $42,%edi\nmov $60,%eax\nsyscall\nfail:mov $1,%edi\nmov $60,%eax\nsyscall\n");
        for index in 0..count {
            source.push_str(&format!(".section marker_{index},\"aw\",@progbits\nvalue_{index}:.long 37\n"));
        }
        source.push_str(".section .note.GNU-stack,\"\",@progbits\n");
        // Earlier matching sections are all dead. A later file's live match
        // must still define the marker, including when all 64 bits are set.
        let mut dead = String::new();
        for index in 0..count {
            dead.push_str(&format!(".section marker_{index},\"aw\",@progbits\n.long 91\n"));
        }
        dead.push_str(".section .note.GNU-stack,\"\",@progbits\n");
        t.add_source("dead.s", &dead);
        t.add_source("markers.s", &source);
        let lld = bald_as(t.dir.path(), "ld.lld");
        for linker in [bald_bfd_executable(), lld, "ld".into()] {
            let image = t.path("image");
            let mut command = Command::new(&linker);
            command
                .env("BALD_CACHE", "0")
                .args(["--gc-sections", "-z", "start-stop-gc"])
                .args(&t.objects)
                .output_file(&image);
            command.checked_as("link marker liveness boundary");
            assert_eq!(run(&image).status.code(), Some(42), "count={count}, linker={linker:?}");
        }
    }
}

#[test]
fn markers_demanded_only_by_a_shared_library_cover_both_search_paths() {
    skip_unless!(elf_x86_64_host() && std::path::Path::new("/lib64/ld-linux-x86-64.so.2").exists());
    for count in [1, 64, 65] {
        let mut t = TestDir::new();
        let mut source = String::from("int probe(void) { long n = 0;\n");
        let mut sections = String::new();
        for i in 0..count {
            source.push_str(&format!(
                "extern int __start_bound_{i}[], __stop_bound_{i}[];\n\
                 n += __stop_bound_{i} - __start_bound_{i};\n"
            ));
            sections.push_str(&format!(".section bound_{i},\"aw\",@progbits\n.long 19\n"));
        }
        source.push_str(&format!("return n == {count} ? 42 : 1; }}\n"));
        let object = t.obj("probe.c", &source, &["-fPIC"]);
        let library = t.path("libmarkers.so");
        Command::new("ld")
            .arg("-shared")
            .input_output(&object, &library)
            .checked_as("link marker-demanding shared library");
        t.add_source("bounds.s", &sections);
        t.add_source(
            "entry.s",
            ".text\n.globl _start\n_start: call probe@PLT\nmov %eax,%edi\nmov $60,%eax\nsyscall\n.section .note.GNU-stack,\"\",@progbits\n");
        let lld = bald_as(t.dir.path(), "ld.lld");
        for linker in [bald_bfd_executable(), lld, "ld".into()] {
            let image = t.path("image");
            uncached(&linker)
                .args(["-dynamic-linker", "/lib64/ld-linux-x86-64.so.2"])
                .args(&t.objects)
                .arg(&library)
                .arg("-rpath")
                .arg(t.dir.path())
                .output_file(&image)
                .checked_as("link DSO-demanded marker definitions");
            assert_eq!(run(&image).status.code(), Some(42), "count={count}, linker={linker:?}");
        }
    }
}

#[test]
fn collected_weak_markers_keep_shared_definitions() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let libobj = t.obj("lib.c", "int arr[3]={5,6,7}; extern int __start_myset[] __attribute__((alias(\"arr\"))); asm(\".globl __stop_myset\\n.set __stop_myset,arr+12\"); int lfun(void){return 0;}\n", &["-fPIC"]);
    let library = t.path("libmarkers.so");
    Command::new("ld").arg("-shared").input_output(&libobj, &library).checked_as("link marker provider");
    let object = t.obj("main.c", "extern int __start_myset[] __attribute__((weak)); extern int __stop_myset[] __attribute__((weak)); static __attribute__((section(\"myset\"),used)) int me=1; int lfun(void); int main(void){int n=0; for(int *q=__start_myset;q<__stop_myset;q++)n+=*q; return n==18 ? lfun() : 1;}\n", &["-fPIC"]);
    let lld = bald_as(t.dir.path(), "ld.lld");
    for mode in ["-pie", "-no-pie"] {
        let image = t.path("markers");
        Command::new("clang")
            .arg(format!("-fuse-ld={}", lld.display()))
            .arg(mode)
            .arg(&object)
            .arg(&library)
            // Explicit: Bald's default `-z nostart-stop-gc` (gold PR
            // 31415) keeps `myset`, which then defines the markers.
            .arg("-Wl,--gc-sections,-z,start-stop-gc")
            .arg(format!("-Wl,-rpath,{}", t.dir.path().display()))
            .output_file(&image)
            .checked_as("link collected markers");
        assert_eq!(run(&image).status.code(), Some(0));
    }
}

/// As in GNU ld, a script symbol that is a marker's value keeps the sections
/// that the marker names, also when several symbols are and one is repeated.
#[test]
fn script_aliases_of_markers_keep_the_marked_sections() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object = t.obj(
        "a.s",
        ".globl _start\n_start: lea m0(%rip),%rax\nlea m1(%rip),%rax\nret\n\
         .section s0,\"aw\"\n.quad 7\n.section s1,\"aw\"\n.quad 7\n.section s2,\"aw\"\n.quad 7\n",
        &[],
    );
    for provided in [false, true] {
        let assign = |name: &str, marker: &str| match provided {
            true => format!("PROVIDE({name} = {marker});\n"),
            false => format!("{name} = {marker};\n"),
        };
        let aliases = [assign("m0", "__stop_s0"), assign("m1", "__start_s1"), assign("m1", "__start_s1")].concat();
        let script = t.path("aliases.ld");
        std::fs::write(&script, format!("SECTIONS {{ .text : {{ *(.text) }}\n{aliases}}}\n")).unwrap();
        for linker in [bald_bfd_executable(), "ld.bfd".into()] {
            let image = t.path("image");
            uncached(&linker)
                .arg("--gc-sections")
                .arg(&object)
                .arg(&script)
                .output_file(&image)
                .checked_as("link script aliases of markers");
            let image = std::fs::read(&image).unwrap();
            let named = |name: &[u8]| image.windows(name.len()).any(|bytes| bytes == name);
            assert_eq!(
                [b"\0s0\0", b"\0s1\0", b"\0s2\0"].map(|name: &[u8; 4]| named(name)),
                [true, true, false],
                "provided={provided}, linker={linker:?}"
            );
        }
    }
}
