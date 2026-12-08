//! Batch b34: GNU ld PRs 28138-28844.

use super::*;

/// The `(type, vaddr, memsz, align)` of each program header `readelf -lW`
/// lists for `image`.
fn b34_segments(image: &Path) -> Vec<(String, u64, u64, u64)> {
    let hex = |field: &str| u64::from_str_radix(field.trim_start_matches("0x"), 16).unwrap();
    readelf_stdout(&["-lW"], image)
        .lines()
        .filter_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            if fields.len() < 7 || !fields[1].starts_with("0x") || !fields[2].starts_with("0x") {
                return None;
            }
            Some((fields[0].to_string(), hex(fields[2]), hex(fields[5]), hex(fields[fields.len() - 1])))
        })
        .collect()
}

/// The `sh_type` column `readelf -SW` prints for section `name` of `image`.
fn b34_section_type(image: &Path, name: &str) -> String {
    let table = readelf_stdout(&["-SW"], image);
    for line in table.lines() {
        let Some(rest) = line.split(']').nth(1) else {
            continue;
        };
        let fields: Vec<&str> = rest.split_whitespace().collect();
        if fields.first() == Some(&name) {
            return fields[1].to_string();
        }
    }
    panic!("no section {name}:\n{table}");
}

/// PR ld/28138: with the LTO plugin, a thin archive of IR members (linked
/// under a low file-descriptor limit) was reported as a "malformed archive".
/// Checks a GCC `-flto` program whose members chain through a thin archive
/// links under `ulimit -n 25` and runs.
#[test]
fn pr_28138_lto_members_of_a_thin_archive() {
    if !elf_x86_64_host() || !have(&["gcc", "gcc-ar"]) {
        return;
    }
    let t = TestDir::new();
    let mut members = Vec::new();
    for i in 1..=7 {
        let source = format!("extern int a{}(void);\nint a{i}(void) {{ return 1 + a{}(); }}\n", i - 1, i - 1);
        members.push(cc(&t, "gcc", &["-O2", "-flto"], &format!("a{i}.c"), &source));
    }
    let main = cc(
        &t,
        "gcc",
        &["-O2", "-flto"],
        "main.c",
        "#include <stdio.h>\nextern int a7(void);\nint a0(void) { return 0; }\n\
         int main(void) { if (a7() == 7) { puts(\"PASS\"); return 0; } return 1; }\n",
    );
    let archive = t.path("libchain.a");
    checked(Command::new("gcc-ar").arg("rcT").arg(&archive).args(&members));
    let exe = t.path("chain");
    let gcc = driver(&t, "gcc");
    let out = Command::new("sh")
        .current_dir(t.dir.path())
        .args(["-c", "ulimit -n 25 && exec \"$@\"", "sh", "gcc"])
        .args(gcc.get_args())
        .args(["-O2", "-flto"])
        .arg(&main)
        .arg(&archive)
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert_success(&out);
    let result = run(&exe);
    assert_eq!(String::from_utf8_lossy(&result.stdout), "PASS\n", "{result:?}");
}

/// PR ld/28198: `#` comments were only accepted inside `VERSION` in a linker
/// script, elsewhere they were a syntax error.
/// Checks `#` comments at top level, inside `SECTIONS`, after a statement and
/// inside `VERSION` are all ignored.
#[test]
fn pr_28198_hash_comments_in_linker_scripts() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "a.s", ".globl _start, foo\n_start: ret\nfoo: ret\n");
    write(
        &t,
        "a.lds",
        "# leading comment\nSECTIONS {\n  # inside\n  .text : { *(.text) } # trailing\n}\n# meow\n\
         VERSION {\n# meow\nV1 { global: foo; local: *; };\n}\n",
    );
    let script = t.path("a.lds");
    let lib = t.path("a.so");
    assert_success(&ld(&["-shared", "-T", script.to_str().unwrap()], &[&object], &lib));
    let dynsyms = readelf_stdout(&["--dyn-syms", "-W"], &lib);
    assert!(dynsyms.contains("foo@@V1"), "{dynsyms}");
    assert_success(&ld(&["-T", script.to_str().unwrap()], &[&object], &t.path("a.out")));
}

/// PR ld/28264: linking a GCC LTO shared object whose functions carry
/// `symver` attributes, with a version script, crashed ld.
/// Checks the link succeeds and exports `foo@VERSION.1` and `bar@@VERSION.1`
/// (and no unversioned `foo`/`bar`).
#[test]
fn pr_28264_lto_symver_attributes_with_version_script() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    let object = cc(
        &t,
        "gcc",
        &["-O2", "-flto", "-fno-fat-lto-objects", "-fPIC"],
        "pr28264.c",
        "void __attribute__ ((symver (\"foo@VERSION.1\"))) foo (void) {}\n\
         void __attribute__ ((symver (\"bar@@VERSION.1\"))) bar1 (void) {}\n",
    );
    write(&t, "pr28264.ver", "VERSION.1\n{\n  global:\n    foo;\n    bar;\n  local:\n    *;\n};\n");
    let lib = t.path("pr28264.so");
    let out = driver(&t, "gcc")
        .args(["-O2", "-flto", "-shared", "-Wl,--version-script=pr28264.ver"])
        .arg(&object)
        .arg("-o")
        .arg(&lib)
        .output()
        .unwrap();
    assert_success(&out);
    let dynsyms = readelf_stdout(&["--dyn-syms", "-W"], &lib);
    let names: Vec<&str> = dynsyms.lines().filter_map(|line| line.split_whitespace().nth(7)).collect();
    assert!(names.contains(&"foo@VERSION.1"), "{dynsyms}");
    assert!(names.contains(&"bar@@VERSION.1"), "{dynsyms}");
    assert!(!names.contains(&"foo") && !names.contains(&"bar"), "{dynsyms}");
}

/// PR ld/28370: on AArch64, `adrp`/`add` (R_AARCH64_ADR_PREL_PG_HI21 and
/// R_AARCH64_ADD_ABS_LO12_NC) taking the address of a hidden IFUNC in a
/// shared object were rejected as unsupported.
/// Checks the shared object links and that calling the IFUNC through that
/// address, and directly, reaches the resolved implementation.
#[test]
fn pr_28370_aarch64_adrp_address_of_hidden_ifunc_in_shared_object() {
    if !have(&["aarch64-linux-gnu-gcc", "qemu-aarch64-static"]) {
        return;
    }
    let t = TestDir::new();
    let flags = ["-fpic", "-O2"];
    let a = cc(
        &t,
        "aarch64-linux-gnu-gcc",
        &flags,
        "a.c",
        "__attribute__((visibility(\"hidden\"))) void ifunc(void);\nvoid (*addr(void))(void) { return ifunc; }\n",
    );
    let relocs = readelf_stdout(&["-rW"], &a);
    assert!(relocs.contains("R_AARCH64_ADR_PREL_PG_HI21") && relocs.contains("ifunc"), "{relocs}");
    let b = cc(
        &t,
        "aarch64-linux-gnu-gcc",
        &flags,
        "b.c",
        "static int hits;\nstatic void impl(void) { hits++; }\nstatic void *resolver(void) { return impl; }\n\
         __attribute__((ifunc(\"resolver\"), visibility(\"hidden\"))) void ifunc(void);\n\
         void (*addr(void))(void);\nint check(void) { addr()(); ifunc(); return hits == 2 ? 42 : 1; }\n",
    );
    let lib = t.path("libt.so");
    assert_success(&ld(&["-m", "aarch64linux", "-shared"], &[&a, &b], &lib));
    write(&t, "m.c", "int check(void);\nint main(void) { return check(); }\n");
    let exe = t.path("m");
    let out = driver(&t, "aarch64-linux-gnu-gcc")
        .arg("m.c")
        .arg(&lib)
        .arg(format!("-Wl,-rpath,{}", t.dir.path().display()))
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert_success(&out);
    let result = qemu_run("qemu-aarch64-static", "/usr/aarch64-linux-gnu", &exe);
    assert_eq!(result.status.code(), Some(42), "{}", String::from_utf8_lossy(&result.stderr));
}

/// PR ld/28393: an AArch64 TLS descriptor sequence against a weak undefined
/// symbol hit an assertion and crashed ld.
/// Checks the reporter's static link and a `-fpic` weak TLS reference linked
/// into an executable and a shared object succeed, and the executable runs.
#[test]
fn pr_28393_aarch64_tlsdesc_against_weak_undefined() {
    if !have(&["aarch64-linux-gnu-gcc", "aarch64-linux-gnu-as", "qemu-aarch64-static"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "aarch64-linux-gnu-as", &[], "t.s", ".global _start\n.weak x\n_start:\nadrp x0, :tlsdesc:x\n");
    assert_success(&ld(&["-m", "aarch64linux"], &[&object], &t.path("t")));
    let c = cc(
        &t,
        "aarch64-linux-gnu-gcc",
        &["-fpic", "-O2"],
        "w.c",
        "extern __attribute__((weak)) __thread int x;\n\
         __attribute__((noinline)) int get(void) { return x; }\n\
         int main(int argc, char **argv) { (void)argv; return argc > 5 ? get() : 42; }\n",
    );
    let relocs = readelf_stdout(&["-rW"], &c);
    assert!(relocs.contains("R_AARCH64_TLSDESC"), "{relocs}");
    let exe = t.path("w");
    assert_success(&driver(&t, "aarch64-linux-gnu-gcc").arg(&c).arg("-o").arg(&exe).output().unwrap());
    let result = qemu_run("qemu-aarch64-static", "/usr/aarch64-linux-gnu", &exe);
    assert_eq!(result.status.code(), Some(42), "{}", String::from_utf8_lossy(&result.stderr));
    let lib = t.path("w.so");
    assert_success(&driver(&t, "aarch64-linux-gnu-gcc").arg("-shared").arg(&c).arg("-o").arg(&lib).output().unwrap());
}

/// PR ld/28410: on RISC-V, the region check ran before alignment padding was
/// relaxed away, so a section that fits its `MEMORY` region only after
/// relaxation was refused ("will not fit in region").
/// Checks the reporter's 32-byte region link succeeds with `.entry` inside it.
#[test]
fn pr_28410_riscv_region_check_after_align_relaxation() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let object = gas(
        &t,
        "riscv64-linux-gnu-as",
        &[],
        "align.s",
        " .section .entry, \"xa\"\n .align 5\n .globl _start\n .type _start, @function\n_start:\n tail _start\n \
         .size _start, . - _start\n",
    );
    write(
        &t,
        "align.ld",
        "MEMORY\n{\n reset : ORIGIN = 0x0, LENGTH = 32\n}\n\
         SECTIONS\n{\n .entry :\n {\n KEEP (*(.entry))\n } > reset\n}\n",
    );
    let script = t.path("align.ld");
    let exe = t.path("a");
    assert_success(&ld(&["-m", "elf64lriscv", "-T", script.to_str().unwrap()], &[&object], &exe));
    let headers = readelf_stdout(&["-SW"], &exe);
    let row = headers.lines().find(|line| line.contains(" .entry ")).unwrap();
    let fields: Vec<&str> = row.split(']').nth(1).unwrap().split_whitespace().collect();
    let address = u64::from_str_radix(fields[2], 16).unwrap();
    let size = u64::from_str_radix(fields[4], 16).unwrap();
    assert!(address + size <= 32, "{headers}");
}

/// PR ld/28452: `PT_GNU_RELRO` was not a known type name in `PHDRS`, and the
/// numeric form hit an assertion when no section could go in the segment.
/// Checks both spellings link (the empty segment only warns), and that
/// `PT_GNU_PROPERTY` is accepted by name too.
#[test]
fn pr_28452_phdrs_accepts_pt_gnu_relro_by_name() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "a.s", ".globl _start\n.text\n_start: ret\n.data\n.quad 2\n");
    for relro in ["PT_GNU_RELRO", "1685382482"] {
        let script = t.path("a.lds");
        std::fs::write(
            &script,
            format!(
                "PHDRS {{\n  exec PT_LOAD;\n  rw   PT_LOAD;\n  dynamic PT_DYNAMIC;\n  relro {relro};\n}}\n\
                 SECTIONS {{\n  .text : {{ *(.text) }} : exec\n  .dynamic : {{ *(.data) }} : rw : dynamic : relro\n  \
                 .data : {{ *(.data) }} : rw\n}}\n"
            ),
        )
        .unwrap();
        let out = ld(&["-T", script.to_str().unwrap()], &[&object], &t.path("a"));
        let stderr = assert_success(&out);
        assert!(!stderr.contains("unknown phdr type"), "{relro}: {stderr}");
    }
    write(&t, "p.lds", "PHDRS { text PT_LOAD; prop PT_GNU_PROPERTY; }\nSECTIONS { .text : { *(.text) } :text }\n");
    let script = t.path("p.lds");
    let exe = t.path("p");
    assert_success(&ld(&["-T", script.to_str().unwrap()], &[&object], &exe));
    assert!(b34_segments(&exe).iter().any(|segment| segment.0 == "GNU_PROPERTY"), "{}", readelf_stdout(&["-lW"], &exe));
}

/// PR ld/28501: `R_ARM_GOTOFF32` against a preemptible symbol was silently
/// accepted in a shared object (it cannot be resolved at link time).
/// Checks the link is refused with a diagnostic naming the relocation, and
/// accepted once `-Bsymbolic` makes the symbol non-preemptible.
#[test]
fn pr_28501_arm_gotoff32_against_preemptible_symbol_in_shared_object() {
    if !have(&["arm-linux-gnueabihf-as"]) {
        return;
    }
    let t = TestDir::new();
    let object =
        gas(&t, "arm-linux-gnueabihf-as", &[], "a.s", ".globl _dl_argv\n_dl_argv:\n  nop\n\n.word _dl_argv(GOTOFF)\n");
    let stderr = rejected(&ld(&["-m", "armelf_linux_eabi", "-shared"], &[&object], &t.path("a.so")));
    assert!(stderr.contains("R_ARM_GOTOFF32"), "{stderr}");
    assert_success(&ld(&["-m", "armelf_linux_eabi", "-shared", "-Bsymbolic"], &[&object], &t.path("b.so")));
}

/// PR ld/28509: on RISC-V, `jal` (R_RISCV_JAL) to a preemptible default
/// visibility symbol was resolved directly in a shared object.
/// Checks the link is refused, while a hidden target or `-Bsymbolic` links.
#[test]
fn pr_28509_riscv_jal_against_preemptible_symbol_is_rejected() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let source = "j __sigsetjmp\n\n.globl __sigsetjmp\n__sigsetjmp:\n  ret\n";
    let object = gas(&t, "riscv64-linux-gnu-as", &[], "a.s", source);
    let stderr = rejected(&ld(&["-m", "elf64lriscv", "-shared"], &[&object], &t.path("a.so")));
    assert!(stderr.contains("R_RISCV_JAL"), "{stderr}");
    assert_success(&ld(&["-m", "elf64lriscv", "-shared", "-Bsymbolic"], &[&object], &t.path("b.so")));
    let hidden = gas(
        &t,
        "riscv64-linux-gnu-as",
        &[],
        "h.s",
        "j __sigsetjmp\n\n.globl __sigsetjmp\n.hidden __sigsetjmp\n__sigsetjmp:\n  ret\n",
    );
    assert_success(&ld(&["-m", "elf64lriscv", "-shared"], &[&hidden], &t.path("h.so")));
}

/// PR ld/28597: discarding `.plt` in a script while a PLT was needed crashed
/// ld (x86-64 EFI-style link).
/// Checks the upstream reproducer fails with a "discarded output section"
/// diagnostic naming `.plt`.
#[test]
fn pr_28597_discarded_plt_is_a_diagnostic() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "pr28597.s", "\t.text\n\t.globl\tfoo\nfoo:\n\tjmp\tbar@PLT\n");
    write(
        &t,
        "pr28597.t",
        "SECTIONS\n{\n  .text : { *(.text .text.*) }\n  /DISCARD/ : { *(.dynsym) }\n  /DISCARD/ : { *(.dynstr*) }\n  \
         /DISCARD/ : { *(.dynamic*) }\n  /DISCARD/ : { *(.plt*) }\n  /DISCARD/ : { *(.interp*) }\n  \
         /DISCARD/ : { *(.gnu*) }\n  /DISCARD/ : { *(.note.gnu.property) }\n}\n",
    );
    let script = t.path("pr28597.t");
    let args = ["-shared", "-T", script.to_str().unwrap(), "--no-warn-rwx-segments"];
    let stderr = rejected(&ld(&args, &[&object], &t.path("a.so")));
    assert!(stderr.contains("discarded output section") && stderr.contains(".plt"), "{stderr}");
}

/// PR ld/28619 (WONTFIX upstream): `-o -main` was also parsed as `-m ain`,
/// failing with "unrecognised emulation mode".
/// Checks output file names that start with `-m` are taken as file names.
#[test]
fn pr_28619_output_name_starting_with_dash_m() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "a.s", ".globl _start\n_start: ret\n");
    for name in ["-main", "-mi386"] {
        let out = gnu().current_dir(t.dir.path()).arg(&object).args(["-o", name]).output().unwrap();
        assert_success(&out);
        assert!(t.path(name).exists(), "{name} not written");
    }
}

/// PR ld/28673: `-o gcov -lgcov` was refused as "input file 'gcov' is the
/// same as output file" (the library's short name was compared).
/// Checks the link succeeds and writes `gcov`.
#[test]
fn pr_28673_output_named_like_a_dash_l_library() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "a.s", ".globl _start\n_start: ret\n");
    let member = gas(&t, "as", &[], "g.s", ".globl g\ng: ret\n");
    checked(Command::new("ar").current_dir(t.dir.path()).arg("rcs").arg("libgcov.a").arg(&member));
    let out =
        gnu().current_dir(t.dir.path()).args(["-o", "gcov"]).arg(&object).args(["-L.", "-lgcov"]).output().unwrap();
    assert_success(&out);
    assert!(t.path("gcov").exists());
}

/// PR ld/28695: p_align of a PT_LOAD was left at the page size although a
/// section in it required 2 MiB alignment, so the loader placed it wrongly.
/// Checks a PIE with a 2 MiB-aligned variable keeps that alignment at run
/// time and its PT_LOAD's p_align covers it.
#[test]
fn pr_28695_load_alignment_covers_large_section_alignment() {
    if !elf_x86_64_host() || !have(&["gcc"]) {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "load.c",
        "#include <stdio.h>\n#include <stdint.h>\n#include <stdlib.h>\n#define ALIGN 0x200000\n\
         int foo __attribute__ ((aligned (ALIGN))) = 1;\n\
         int main (void)\n{\n  if (((uintptr_t) &foo) & (ALIGN - 1))\n    abort ();\n  puts (\"aligned\");\n\
         return 0;\n}\n",
    );
    let exe = t.path("pie");
    let out = driver(&t, "gcc")
        .args(["-O2", "-fPIE", "-pie", "-Wl,-z,max-page-size=0x1000", "load.c", "-o"])
        .arg(&exe)
        .output()
        .unwrap();
    assert_success(&out);
    let loads: Vec<_> = b34_segments(&exe).into_iter().filter(|segment| segment.0 == "LOAD").collect();
    assert!(loads.iter().any(|load| load.3 >= 0x200000), "{loads:?}");
    for _ in 0..3 {
        let result = run(&exe);
        assert_eq!(String::from_utf8_lossy(&result.stdout), "aligned\n", "{result:?}");
    }
}

/// PR ld/28722: a thin archive whose member file is missing gave a vague
/// "libbar.a: error adding symbols".
/// Checks the link fails cleanly with a diagnostic naming the archive and
/// the missing member.
#[test]
fn pr_28722_missing_thin_archive_member_is_named() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let x = gas(&t, "as", &[], "x.s", "\t.text\n\t.global foo\nfoo:\n\t.byte 0\n\t.data\n\t.dc.a bar\n");
    gas(&t, "as", &[], "bar.s", "\t.data\n\t.global bar\nbar:\n\t.byte 0\n");
    checked(Command::new("ar").current_dir(t.dir.path()).args(["rcsT", "libbar.a", "bar.o"]));
    std::fs::rename(t.path("bar.o"), t.path("xxx")).unwrap();
    let stderr = rejected(&ld(&["-shared"], &[&x, &t.path("libbar.a")], &t.path("x.so")));
    assert!(stderr.contains("libbar.a") && stderr.contains("bar.o"), "{stderr}");
}

/// PR ld/28743: with `-z relro`, ld padded a whole page before the RELRO
/// segment, leaving an unmapped hole between PT_LOAD segments.
/// Checks executables and PIEs of several read-only sizes have no unmapped
/// page between consecutive PT_LOADs.
#[test]
fn pr_28743_no_page_hole_before_relro() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    for size in [100, 3000, 4090, 4100, 8190] {
        let object = gas(
            &t,
            "as",
            &[],
            &format!("r{size}.s"),
            &format!(
                ".globl _start\n.text\n_start: ret\n.section .rodata\n.space {size}\n\
                 .section .eh_frame,\"a\",@progbits\n.space 40\n.section .data.rel.ro,\"aw\"\n.space 24\n\
                 .data\n.long 1\n"
            ),
        );
        for code in ["separate-code", "noseparate-code"] {
            for pie in ["-pie", "-no-pie"] {
                let exe = t.path("r");
                assert_success(&ld(&[pie, "-z", "relro", "-z", code], &[&object], &exe));
                let mut loads: Vec<_> = b34_segments(&exe).into_iter().filter(|s| s.0 == "LOAD").collect();
                loads.sort_by_key(|load| load.1);
                for pair in loads.windows(2) {
                    let end = (pair[0].1 + pair[0].2).div_ceil(0x1000);
                    assert!(pair[1].1 / 0x1000 <= end, "{size} {code} {pie}: {}", readelf_stdout(&["-lW"], &exe));
                }
            }
        }
    }
}

/// PR ld/28751: `-z common-page-size=0x4000` alone lowered the maximum page
/// size on powerpc64 below its 64 KiB default, so binaries did not load on
/// 64 KiB-page kernels.
/// Checks every PT_LOAD keeps a 64 KiB p_align and the mbind2 program runs.
#[test]
fn pr_28751_common_page_size_alone_keeps_ppc64_max_page_size() {
    if !have(&["powerpc64le-linux-gnu-gcc", "qemu-ppc64le-static"]) {
        return;
    }
    let t = TestDir::new();
    write(
        &t,
        "mbind2a.s",
        "\t.globl bss_in_mbind0\n\t.section .mbind.bss,\"adw\",%nobits,0\n\t.type bss_in_mbind0, %object\n\
         \t.size bss_in_mbind0, 1\nbss_in_mbind0:\n\t.zero 1\n\t.globl data_in_mbind3\n\
         \t.section .mbind.data,\"adw\",%progbits,0x3\n\t.type data_in_mbind3, %object\n\t.size data_in_mbind3, 1\n\
         data_in_mbind3:\n\t.byte 0\n",
    );
    write(
        &t,
        "mbind2b.c",
        "#include <stdio.h>\n#include <stdlib.h>\n#include <stdint.h>\nextern char bss_in_mbind0;\n\
         extern char data_in_mbind3;\nint main (void)\n{\n  if (((intptr_t) &bss_in_mbind0 & (0x4000 - 1)) != 0)\n\
         abort ();\n  if (((intptr_t) &data_in_mbind3 & (0x4000 - 1)) != 0)\n    abort ();\n  printf (\"PASS\\n\");\n\
         return 0;\n}\n",
    );
    let exe = t.path("mbind2a");
    let out = driver(&t, "powerpc64le-linux-gnu-gcc")
        .args(["-O2", "-no-pie", "-Wl,-z,common-page-size=0x4000", "-Wl,-z,noexecstack", "mbind2a.s", "mbind2b.c"])
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert_success(&out);
    for load in b34_segments(&exe).into_iter().filter(|segment| segment.0 == "LOAD") {
        assert!(load.3 >= 0x10000, "{load:?}: {}", readelf_stdout(&["-lW"], &exe));
    }
    let result = qemu_run("qemu-ppc64le-static", "/usr/powerpc64le-linux-gnu", &exe);
    assert_eq!(String::from_utf8_lossy(&result.stdout), "PASS\n", "{result:?}");
}

/// PR ld/28789: on RISC-V, PC-relative relocations against an absolute
/// symbol were resolved in PIE/shared output, giving a wrong value once
/// loaded elsewhere.
/// Checks an object-defined absolute `sym` is refused for `--pie` and
/// `-shared`, while a script-defined one (treated as relative) links.
#[test]
fn pr_28789_riscv_pcrel_against_absolute_symbol_in_pic_output() {
    if !have(&["riscv64-linux-gnu-as"]) {
        return;
    }
    let t = TestDir::new();
    let flags = ["-march=rv64i", "-mabi=lp64"];
    let user = gas(
        &t,
        "riscv64-linux-gnu-as",
        &flags,
        "pcrel-reloc.s",
        ".text\n.global _start\n_start:\n    auipc t0, %pcrel_hi(sym)\n    lw t0, %pcrel_lo(_start)(t0)\n",
    );
    let absolute = gas(&t, "riscv64-linux-gnu-as", &flags, "pcrel-reloc-abs.s", ".global sym\n.set sym,0x8000\n");
    for kind in ["--pie", "-shared"] {
        let out = ld(&["-melf64lriscv", kind, "--no-relax"], &[&user, &absolute], &t.path("out"));
        let stderr = rejected(&out);
        assert!(stderr.contains("R_RISCV_PCREL_HI20") && stderr.contains("sym"), "{kind}: {stderr}");
    }
    write(&t, "sym.lds", "sym = 0x8000;\n");
    let script = t.path("sym.lds");
    assert_success(&ld(&["-melf64lriscv", "--pie", "--no-relax"], &[&user, &script], &t.path("pie")));
}

/// PR ld/28824: the end of PT_GNU_RELRO was only aligned to the common page
/// size, leaving part of the RELRO data writable on targets running with
/// pages up to the maximum page size.
/// Checks, for non-x86 targets, that a shared object's RELRO ends on a
/// boundary of its PT_LOAD alignment.
#[test]
fn pr_28824_relro_end_aligned_to_max_page_size() {
    let t = TestDir::new();
    let targets = [
        ("aarch64-linux-gnu-as", "aarch64linux"),
        ("powerpc64le-linux-gnu-as", "elf64lppc"),
        ("powerpc64-linux-gnu-as", "elf64ppc"),
        ("powerpc-linux-gnu-as", "elf32ppclinux"),
        ("arm-linux-gnueabihf-as", "armelf_linux_eabi"),
        ("loongarch64-linux-gnu-as", "elf64loongarch"),
        ("s390x-linux-gnu-as", "elf64_s390"),
        ("riscv64-linux-gnu-as", "elf64lriscv"),
        ("sparc64-linux-gnu-as", "elf64_sparc"),
        ("sh4-linux-gnu-as", "shlelf_linux"),
    ];
    for (assembler, emulation) in targets {
        if !have(&[assembler]) {
            continue;
        }
        let object = gas(
            &t,
            assembler,
            &[],
            &format!("{emulation}.s"),
            ".text\n.globl f\nf: .long 0\n.section .rodata\n.space 300\n.section .data.rel.ro,\"aw\"\n.space 100\n\
             .data\n.long 1\n",
        );
        let lib = t.path(&format!("{emulation}.so"));
        assert_success(&ld(&["-m", emulation, "-shared", "-z", "relro"], &[&object], &lib));
        let segments = b34_segments(&lib);
        let page = segments.iter().filter(|s| s.0 == "LOAD").map(|s| s.3).max().unwrap();
        let relro = segments.iter().find(|s| s.0 == "GNU_RELRO").expect("PT_GNU_RELRO");
        assert_eq!((relro.1 + relro.2) % page, 0, "{emulation}: {}", readelf_stdout(&["-lW"], &lib));
    }
}

/// PR ld/28827: on powerpc64, PLT call stubs whose `.got`-to-`.plt` distance
/// changed after `.eh_frame` editing were mis-sized, overlapping the next
/// stub (assertion in ld building LLVM).
/// Checks a shared object with 5000 PLT calls, `--gc-sections` trimming
/// `.eh_frame` and `-z relro`, then calls every function correctly at run
/// time.
#[test]
fn pr_28827_ppc64_many_plt_call_stubs_after_eh_frame_editing() {
    if !have(&["powerpc64le-linux-gnu-gcc", "powerpc64le-linux-gnu-as", "qemu-ppc64le-static"]) {
        return;
    }
    let t = TestDir::new();
    let caller = gas(
        &t,
        "powerpc64le-linux-gnu-as",
        &["-a64"],
        "callall.s",
        "\t.abiversion 2\n\t.globl\tcallall\n\t.type\tcallall,@function\n\t.text\ncallall:\n\t.cfi_startproc\n0:\n\
         addis 2,12,(.TOC.-0b)@ha\n addi 2,2,(.TOC.-0b)@l\n\t.localentry callall,.-0b\n mflr 0\n std 0,16(1)\n\
         stdu 1,-32(1)\n\t.cfi_def_cfa_offset 32\n\t.cfi_offset 65, 16\n\t.irpc t4,01234\n\t.irpc t3,0123456789\n\
         \t.irpc t2,0123456789\n\t.irpc t1,0123456789\n bl f\\t4\\t3\\t2\\t1\n nop\n\
         \t.endr\n\t.endr\n\t.endr\n\t.endr\n\
         addi 1,1,32\n\t.cfi_def_cfa_offset 0\n ld 0,16(1)\n mtlr 0\n\t.cfi_restore 65\n blr\n\t.cfi_endproc\n\
         \t.size callall,.-callall\n\t.space 50000\n\t.irpc t2,0123456789\n\t.irpc t1,0123456789\n\
         \t.section .text.dummy\\t2\\t1,\"ax\",@progbits\n\t.type\tdummy\\t2\\t1,@function\ndummy\\t2\\t1:\n\
         \t.cfi_startproc\n blr\n\t.cfi_endproc\n\t.size dummy\\t2\\t1,.-dummy\\t2\\t1\n\t.endr\n\t.endr\n",
    );
    let lib = t.path("libcallall.so");
    let args = ["-melf64lppc", "-gc-sections", "-shared", "-z", "relro", "--plt-align=0"];
    assert_success(&ld(&args, &[&caller], &lib));
    let mut callees = String::from("int count;\n");
    for i in 0..5000 {
        callees.push_str(&format!("void f{i:04}(void) {{ count++; }}\n"));
    }
    write(&t, "f.c", &callees);
    let libf = t.path("libf.so");
    let gcc = "powerpc64le-linux-gnu-gcc";
    assert_success(&driver(&t, gcc).args(["-O1", "-fPIC", "-shared", "f.c", "-o"]).arg(&libf).output().unwrap());
    let main = "extern int count;\nvoid callall(void);\nint main(void) { callall(); return count == 5000 ? 0 : 1; }\n";
    write(&t, "m.c", main);
    let exe = t.path("m");
    let out = driver(&t, gcc)
        .arg("m.c")
        .arg(&lib)
        .arg(&libf)
        .arg(format!("-Wl,-rpath,{}", t.dir.path().display()))
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert_success(&out);
    let result = qemu_run("qemu-ppc64le-static", "/usr/powerpc64le-linux-gnu", &exe);
    assert_eq!(result.status.code(), Some(0), "{}", String::from_utf8_lossy(&result.stderr));
}

/// PR ld/28841: output sections could not be given an ELF section type, so
/// data-only output sections were always PROGBITS.
/// Checks `(TYPE = ...)` by name and by number sets each data-only output
/// section's `sh_type`.
#[test]
fn pr_28841_output_section_type_keyword() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let object = gas(&t, "as", &[], "a.s", ".text\n.globl _start\n_start: ret\n");
    write(
        &t,
        "types.t",
        "SECTIONS {\n  .text : { *(.text) }\n  progbits (TYPE=SHT_PROGBITS) : { BYTE(1) }\n  \
         strtab (TYPE = SHT_STRTAB) : { BYTE(0) }\n  note (TYPE =SHT_NOTE) : { BYTE(8) }\n  \
         init_array (TYPE= 14) : { QUAD(14) }\n  fini_array ( TYPE=SHT_FINI_ARRAY) : { QUAD(15) }\n  \
         preinit_array (TYPE=SHT_PREINIT_ARRAY ) : { QUAD(16) }\n}\n",
    );
    let script = t.path("types.t");
    let exe = t.path("types");
    assert_success(&ld(&["-T", script.to_str().unwrap()], &[&object], &exe));
    for (name, sh_type) in [
        ("progbits", "PROGBITS"),
        ("strtab", "STRTAB"),
        ("note", "NOTE"),
        ("init_array", "INIT_ARRAY"),
        ("fini_array", "FINI_ARRAY"),
        ("preinit_array", "PREINIT_ARRAY"),
    ] {
        assert_eq!(b34_section_type(&exe, name), sh_type, "{name}");
    }
}
