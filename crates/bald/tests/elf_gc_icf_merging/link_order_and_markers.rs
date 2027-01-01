//! Folded sections' SHF_LINK_ORDER metadata, `__start_`/`__stop_` markers
//! that only a shared library names, `.jcr` under GC, and ld.lld's --wrap
//! of a file's references to its own definition.
// These fixtures execute Linux x86-64 syscalls.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use bald_test_support_base::elf_core::{TestDir, run};
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_base::{bald_as, bald_bfd_executable};
use bald_test_support_drivers::{CheckedCommand, uncached};
use bald_test_support_host_tools::skip_unless;
use std::path::Path;
use std::process::Command;

fn section_size(image: &Path, name: &str) -> Option<u64> {
    let sections = readelf_stdout(&["-SW"], image);
    sections.lines().find_map(|line| {
        let (_, rest) = line.split_once(']')?;
        let mut fields = rest.split_whitespace();
        (fields.next()? == name).then_some(())?;
        // Type, address, offset, then size.
        u64::from_str_radix(fields.nth(3)?, 16).ok()
    })
}

#[test]
fn icf_drops_the_link_order_metadata_of_folded_functions() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let mut source = String::from(
        ".text\n.globl _start\n_start: call f1\n call f2\n call f3\n\
         mov %eax,%edi\n mov $60,%eax\n syscall\n",
    );
    for f in ["f1", "f2", "f3"] {
        source.push_str(&format!(
            ".section .text.{f},\"ax\",@progbits\n.globl {f}\n{f}: nop\n nop\n mov $7,%eax\n ret\n\
             .section __patchable_function_entries,\"awo\",@progbits,.text.{f}\n.quad {f}\n\
             .section .stack_sizes,\"o\",@progbits,.text.{f}\n.quad {f}\n.byte 8\n"
        ));
    }
    source.push_str(".section .note.GNU-stack,\"\",@progbits\n");
    t.add_source("pfe.s", &source);
    for flavor in ["ld", "ld.lld"] {
        for cache in ["0", "on"] {
            for _ in 0..2 {
                let output = t.path(&format!("out-{flavor}"));
                // "on": a relink cache inside the test directory.
                let cache = match cache {
                    "on" => t.path(&format!("cache-{flavor}")).into_os_string(),
                    off => off.into(),
                };
                Command::new(bald_as(t.dir.path(), flavor))
                    .env("BALD_CACHE", cache)
                    .args(["--icf=all", "-z", "nostart-stop-gc", "-o"])
                    .arg(&output)
                    .args(&t.objects)
                    .checked_as("link folded functions with metadata");
                assert_eq!(run(&output).status.code(), Some(7));
                assert_eq!(section_size(&output, "__patchable_function_entries"), Some(8), "{flavor}");
                assert_eq!(section_size(&output, ".stack_sizes"), Some(9), "{flavor}");
            }
        }
    }
}

/// Equal records describe different sections, so SHF_MERGE must not pool them.
#[test]
fn mergeable_link_order_records_stay_one_per_section() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let mut source = String::from(".text\n.globl _start\n_start: mov $7,%edi\n mov $60,%eax\n syscall\n");
    for (f, record) in [("f1", "same"), ("f2", "other"), ("f3", "same")] {
        source.push_str(&format!(
            ".section .text.{f},\"ax\",@progbits\n{f}: ret\n\
             .section records,\"aMSo\",@progbits,1,.text.{f}\n.asciz \"{record}\"\n"
        ));
    }
    source.push_str(".section .note.GNU-stack,\"\",@progbits\n");
    t.add_source("records.s", &source);
    for flavor in ["ld", "ld.lld"] {
        let output = t.path(&format!("out-{flavor}"));
        Command::new(bald_as(t.dir.path(), flavor))
            .args(["--no-gc-sections", "-o"])
            .arg(&output)
            .args(&t.objects)
            .checked_as("link mergeable metadata");
        assert_eq!(run(&output).status.code(), Some(7));
        assert_eq!(section_size(&output, "records"), Some(16), "{flavor}");
        let image = std::fs::read(&output).unwrap();
        assert!(image.windows(16).any(|bytes| bytes == b"same\0other\0same\0"), "{flavor}");
    }
}

#[test]
fn markers_only_a_shared_library_names_are_defined_and_exported() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let library = t.object(
        "lib.s",
        ".text\n.globl span\n.type span,@function\n\
         span: mov __stop_mysec@GOTPCREL(%rip),%rax\n\
         sub __start_mysec@GOTPCREL(%rip),%rax\n ret\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    let shared = t.path("libspan.so");
    uncached(bald_bfd_executable())
        .args(["-shared", "-soname", "libspan.so", "-o"])
        .arg(&shared)
        .arg(&library)
        .checked_as("link the library");
    t.add_source(
        "main.s",
        ".text\n.globl _start\n_start: call span@PLT\n mov %eax,%edi\n\
         mov $60,%eax\n syscall\n\
         .section mysec,\"aw\",@progbits\n.fill 12,1,0\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    for flavor in ["ld", "ld.lld"] {
        for gc in [false, true] {
            let output = t.path("out");
            let mut command = Command::new(bald_as(t.dir.path(), flavor));
            command
                .env("BALD_CACHE", "0")
                .args(["-z", "now", "-rpath"])
                .arg(t.dir.path())
                .args(["-dynamic-linker", "/lib64/ld-linux-x86-64.so.2", "-o"])
                .arg(&output)
                .args(&t.objects)
                .arg(&shared);
            if gc {
                command.args(["--gc-sections", "-z", "nostart-stop-gc"]);
            }
            if flavor == "ld.lld" && gc {
                // LLD does not let DSO-only marker references retain sections.
                let result = command.output().unwrap();
                assert!(!result.status.success());
                let diagnostic = String::from_utf8_lossy(&result.stderr);
                assert!(diagnostic.contains("__start_mysec") && diagnostic.contains("__stop_mysec"), "{diagnostic}");
                continue;
            }
            command.checked_as("link against the marker-naming library");
            let symbols = readelf_stdout(&["--dyn-syms", "-W"], &output);
            for marker in ["__start_mysec", "__stop_mysec"] {
                let line = symbols
                    .lines()
                    .find(|line| line.ends_with(&format!(" {marker}")))
                    .unwrap_or_else(|| panic!("{flavor} gc={gc}: no {marker}:\n{symbols}"));
                assert!(!line.contains(" UND "), "{line}");
            }
            assert_eq!(section_size(&output, "mysec"), Some(12), "{flavor} {gc}");
            if Path::new("/lib64/ld-linux-x86-64.so.2").exists() {
                assert_eq!(run(&output).status.code(), Some(12), "{flavor} gc={gc}");
            }
        }
    }
}

#[test]
fn gc_keeps_jcr() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "jcr.s",
        ".text\n.globl _start\n_start: xor %edi,%edi\n mov $60,%eax\n syscall\n\
         .section .jcr,\"aw\",@progbits\n.quad 0\n\
         .section .unused,\"aw\",@progbits\n.quad 0\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    for flavor in ["ld", "ld.lld"] {
        let output = t.path("out");
        uncached(bald_as(t.dir.path(), flavor))
            .args(["--gc-sections", "-o"])
            .arg(&output)
            .args(&t.objects)
            .checked_as("link with .jcr");
        assert_eq!(section_size(&output, ".jcr"), Some(8), "{flavor}");
        assert_eq!(section_size(&output, ".unused"), None, "{flavor}");
    }
}

#[test]
fn lld_wrap_redirects_references_to_a_files_own_definition() {
    let Some(mut t) = TestDir::x86_64() else { return };
    // `foo` and a caller share a file; the wrapper adds 10 to the real one.
    t.add_source(
        "foo.s",
        ".text\n.globl _start, foo\n_start: call foo\n mov %eax,%edi\n\
         mov $60,%eax\n syscall\n\
         foo: mov $3,%eax\n ret\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    t.add_source(
        "wrap.s",
        ".text\n.globl __wrap_foo\n__wrap_foo: call __real_foo\n add $10,%eax\n ret\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    // ld.lld redirects every reference to `foo`; GNU ld only undefined ones.
    for (flavor, status) in [("ld.lld", 13), ("ld", 3)] {
        for (gc, cache) in [false, true].into_iter().flat_map(|gc| {
            [(gc, "0"), (gc, "on"), (gc, "on")] // cold, then a warm relink
        }) {
            let output = t.path(&format!("out-{flavor}-{gc}"));
            let cache = match cache {
                "on" => t.path(&format!("cache-{flavor}-{gc}")).into_os_string(),
                off => off.into(),
            };
            let mut command = Command::new(bald_as(t.dir.path(), flavor));
            command.env("BALD_CACHE", cache).args(["--wrap=foo", "-o"]).arg(&output).args(&t.objects);
            if gc {
                command.arg("--gc-sections");
            }
            command.checked_as("link --wrap of a local definition");
            assert_eq!(run(&output).status.code(), Some(status), "{flavor} gc={gc}");
        }
    }
}

#[test]
fn icf_on_arm_drops_the_unwind_entries_of_folded_functions() {
    let clang = |args: &[&str]| Command::new("clang").args(args).output();
    skip_unless!(clang(&["--version"]).is_ok_and(|output| output.status.success()), "skipping: clang required");
    let t = TestDir::new();
    let source = t.write(
        "m.c",
        "int ga = 1;\nint fa(int x){ return ga + x; }\nint fc(int x){ return ga + x; }\n\
         int sa(int x){ return ga * x + 7; }\nint sc(int x){ return ga * x + 7; }\n\
         void _start(void){}\nint __aeabi_unwind_cpp_pr0(void){ return 3; }\n",
    );
    let object = t.path("m.o");
    let target = "--target=armv7a-linux-gnueabi";
    let flags = ["-ffreestanding", "-nostdlib", "-O2", "-ffunction-sections", "-funwind-tables", "-c"];
    let built = clang(&[&[target][..], &flags, &[source.to_str().unwrap(), "-o", object.to_str().unwrap()]].concat());
    skip_unless!(built.is_ok_and(|output| output.status.success()), "skipping: clang cannot target armv7a");
    let size = |icf: &str| {
        let output = t.path(&format!("out{icf}"));
        uncached(bald_bfd_executable())
            .args(["-static", "--no-merge-exidx-entries", icf, "-o"])
            .arg(&output)
            .arg(&object)
            .checked_as("link folded ARM functions");
        section_size(&output, ".ARM.exidx").unwrap()
    };
    // Each of the two folds takes its function's entry with it. Every
    // function has the same inline description, which merging would keep
    // only once with or without folding.
    let unfolded = size("--icf=none");
    for icf in ["--icf=all", "--icf=safe"] {
        assert_eq!(size(icf), unfolded - 16, "{icf}");
    }
}

/// Link `objects` with the bald flavor, plus `args`; the exit code of the
/// image, which counts `meta`'s non-null records, or the failure.
fn meta_records(t: &TestDir, flavor: &str, args: &[&str], objects: &[&Path]) -> Option<i32> {
    let output = t.path(&format!("meta-{flavor}"));
    uncached(bald_as(t.dir.path(), flavor)).args(args).arg("-o").arg(&output).args(objects).checked_output();
    run(&output).status.code()
}

/// `_start` exits with the number of non-null `meta` records.
const COUNT_META: &str = ".text\n.globl _start\n_start: lea __start_meta(%rip),%rsi\n\
    lea __stop_meta(%rip),%rdx\n xor %edi,%edi\n\
    1: cmp %rdx,%rsi\n jae 2f\n cmpq $0,(%rsi)\n je 3f\n inc %edi\n\
    3: add $8,%rsi\n jmp 1b\n2: mov $60,%eax\n syscall\n";

#[test]
fn icf_keeps_only_metadata_for_the_surviving_sections_in_each_file() {
    let Some(mut t) = TestDir::x86_64() else { return };
    // Two sets of duplicates surround distinct functions at
    // the same section index across files. The middle section must survive.
    let mut entry = String::from(COUNT_META);
    let mut members = Vec::new();
    for file in 1..=3 {
        let mut source = String::new();
        for (index, value) in [10, file, 20].into_iter().enumerate() {
            let f = format!("f{file}_{index}");
            entry.push_str(&format!(" call {f}\n"));
            source.push_str(&format!(
                ".section .text.{f},\"ax\",@progbits\n.globl {f}\n{f}: mov ${value},%eax\n ret\n\
                 .section meta,\"awo\",@progbits,.text.{f},unique,{index}\n.quad {f}\n"
            ));
        }
        members.push(t.object(&format!("file{file}.s"), &source));
    }
    let main = t.object("entry.s", &entry);
    for flavor in ["ld", "ld.lld"] {
        for order in [[0, 1, 2], [2, 0, 1]] {
            let [a, b, c] = order.map(|i| members[i].as_path());
            let objects = [main.as_path(), a, b, c];
            assert_eq!(meta_records(&t, flavor, &["--icf=none"], &objects), Some(9));
            assert_eq!(meta_records(&t, flavor, &["--icf=all"], &objects), Some(5));
        }
    }
}

#[test]
fn discarding_a_section_drops_its_link_order_metadata() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let mut source = format!("{COUNT_META} call keep1\n");
    for (n, f) in ["keep1", "drop1"].into_iter().enumerate() {
        source.push_str(&format!(
            ".section .text.{f},\"ax\",@progbits\n.globl {f}\n{f}: ret\n\
             .section meta,\"awo\",@progbits,.text.{f},unique,{n}\n.quad {f}\n"
        ));
    }
    let object = t.object("lo.s", &source);
    t.write("dd.ld", "SECTIONS { /DISCARD/ : { *(.text.drop1) } } INSERT AFTER .text;");
    let script = t.path("dd.ld");
    for flavor in ["ld", "ld.lld"] {
        for gc in [&[][..], &["--gc-sections", "-z", "nostart-stop-gc"]] {
            let mut args = vec!["-T", script.to_str().unwrap()];
            args.extend_from_slice(gc);
            // GNU ld and ld.lld drop drop1's record with drop1.
            assert_eq!(meta_records(&t, flavor, &args, &[&object]), Some(1), "{flavor} {gc:?}");
        }
    }
}

#[test]
fn link_order_metadata_of_a_losing_comdat_copy_goes_with_it() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.object("main.s", &format!("{COUNT_META} call f1\n call f2\n"));
    // GCC <= 10's patchable entries: `"ao"` without G, linked to a COMDAT
    // function, once by symbol and once by a local label.
    let mut copies = Vec::new();
    for (n, label) in [(1, "inl"), (2, ".Lp")] {
        let mut pair = Vec::new();
        for f in ["f1", "f2"] {
            pair.push(t.object(
                &format!("{f}-{n}.s"),
                &format!(
                    ".section .text.inl,\"axG\",@progbits,inl,comdat\n.weak inl\n\
                     inl:\n.Lp: mov $1,%eax\n ret\n\
                     .section meta,\"ao\",@progbits,.text.inl\n.quad {label}\n\
                     .section .text.{f},\"ax\",@progbits\n.globl {f}\n{f}: ret\n\
                     .section meta,\"ao\",@progbits,.text.{f},unique,1\n.quad {f}\n"
                ),
            ));
        }
        copies.push(pair);
    }
    for pair in &copies {
        let objects = [main.as_path(), pair[0].as_path(), pair[1].as_path()];
        // inl's record once, f1's and f2's: as GNU ld keeps them.
        assert_eq!(meta_records(&t, "ld", &["-z", "notext"], &objects), Some(3));
        let partial = t.path("partial.o");
        uncached(bald_as(t.dir.path(), "ld.bfd")).args(["-r", "-o"]).arg(&partial).args(&objects[1..]).checked_output();
        assert_eq!(meta_records(&t, "ld", &["-z", "notext"], &[main.as_path(), partial.as_path()]), Some(3));
    }
}
