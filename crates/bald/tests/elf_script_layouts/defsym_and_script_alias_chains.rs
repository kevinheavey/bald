// These fixtures execute Linux x86-64 syscalls and use its ELF loader.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use crate::support::{host, host_assembly, linkers};
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::{TestDir, run};
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::{CheckedCommand, uncached, write_fixture};
use std::path::{Path, PathBuf};
use std::process::Command;

fn link(linker: &Path, output: &Path, inputs: &[PathBuf], flags: &[&str]) {
    uncached(linker).arg("--no-fork").args(flags).arg("-o").arg(output).args(inputs).checked_as("cold alias link");
}

#[test]
fn forward_aliases_follow_replaced_input_definitions() {
    let Some(t) = host_assembly(
        "chain.s",
        ".text\n.globl _start,middle,target\n\
         _start: call alias\n mov %eax,%edi\n mov $60,%eax\n syscall\n\
         .type middle,@function\nmiddle: mov $11,%eax\n ret\n\
         .type target,@function\ntarget: mov $23,%eax\n ret\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    ) else {
        return;
    };
    for linker in linkers(&t) {
        for threads in ["--threads=1", "--threads=8"] {
            for partial in [false, true] {
                let flags = [
                    "--defsym=alias=middle",
                    "--defsym=middle=target",
                    threads,
                    if partial { "-r" } else { "--gc-sections" },
                ];
                let output = t.path("out");
                link(&linker, &output, &t.objects, &flags);
                if partial {
                    let object = t.path("partial.o");
                    std::fs::rename(&output, &object).unwrap();
                    link(&linker, &output, &[object], &["--gc-sections", threads]);
                }
                assert_eq!(run(&output).status.code(), Some(23));
            }
        }
    }
}

#[test]
fn size_relocations_use_the_alias_size_instead_of_its_body_size() {
    let Some(t) = host_assembly(
        "size.s",
        ".text\n.globl _start\n\
         _start: mov $alias@SIZE+1,%edi\n add size32(%rip),%edi\n\
         add size64(%rip),%edi\n mov $60,%eax\n syscall\n\
         .section .rodata,\"a\",@progbits\n\
         size32: .long alias@SIZE+2\nsize64: .quad alias@SIZE+3\n\
         .data\n.globl target\n.type target,@object\n.size target,37\n\
         target: .zero 37\n.section .note.GNU-stack,\"\",@progbits\n",
    ) else {
        return;
    };
    for threads in ["--threads=1", "--threads=8"] {
        for mode in ["-static", "-pie"] {
            let output = t.path("out");
            link(
                &bald_bfd_executable(),
                &output,
                &t.objects,
                &[mode, "--no-dynamic-linker", "--gc-sections", "--defsym=alias=target", threads],
            );
            assert_eq!(run(&output).status.code(), Some(6));
        }
    }
}

#[test]
fn aliases_of_unique_objects_are_global_and_stay_local_to_dlopen_groups() {
    let Some(mut t) = host().then(TestDir::new) else { return };
    let loader_source = write_fixture(
        t.path("loader.c"),
        "#include <dlfcn.h>\n\
         int main(int argc, char **argv) {\n\
           for (int i=1; i<3; ++i) {\n\
             void *h = dlopen(argv[i], RTLD_NOW | RTLD_LOCAL);\n\
             if (!h) return 100;\n\
             int (*get)(void) = dlsym(h, \"get\");\n\
             if (!get || get() != (i == 1 ? 7 : 19)) return 101;\n\
           }\n return 0;\n}\n",
    );
    let loader = t.path("loader");
    Command::new("cc").arg(&loader_source).arg("-ldl").arg("-o").arg(&loader).checked_as("compile local-scope loader");
    for threads in ["--threads=1", "--threads=8"] {
        for partial in [false, true] {
            let mut libraries = Vec::new();
            for (index, value) in [(1, 7), (2, 19)] {
                let target = format!("target_{index}");
                let object = t.obj(
                    &format!("unique{index}.s"),
                    &format!(
                        ".data\n.globl {target}\n.type {target},@gnu_unique_object\n\
                         .size {target},4\n{target}: .long {value}\n\
                         .text\n.globl get\n.type get,@function\n\
                         get: mov alias@GOTPCREL(%rip),%rax\n mov (%rax),%eax\n ret\n\
                         .section .note.GNU-stack,\"\",@progbits\n"
                    ),
                    &[],
                );
                let library = t.path(&format!("unique{index}.so"));
                link(
                    &bald_bfd_executable(),
                    &library,
                    &[object],
                    &[if partial { "-r" } else { "-shared" }, &format!("--defsym=alias={target}"), threads],
                );
                if partial {
                    let object = t.path(&format!("partial{index}.o"));
                    std::fs::rename(&library, &object).unwrap();
                    link(&bald_bfd_executable(), &library, &[object], &["-shared", threads]);
                }
                libraries.push((library, target));
            }
            Command::new(&loader)
                .args(libraries.iter().map(|(path, _)| path))
                .checked_as("load independent local groups");
            for (library, target) in libraries {
                for table in ["--dyn-syms", "--syms"] {
                    let symbols = readelf_stdout(&[table, "-W"], &library);
                    let alias = symbols.lines().find(|line| line.ends_with(" alias")).unwrap();
                    assert!(alias.contains(" GLOBAL "), "{symbols}");
                    let original = symbols.lines().find(|line| line.ends_with(&format!(" {target}"))).unwrap();
                    assert!(original.contains(" UNIQUE "), "{symbols}");
                }
            }
        }
    }
}

#[test]
fn seeded_alias_cycles_keep_gnu_assignment_order_and_unseeded_cycles_fail() {
    let Some(t) = host_assembly(
        "cycle.s",
        ".text\n.globl _start,middle,target\n\
         _start: call alias\n mov %eax,%edi\n mov $60,%eax\n syscall\n\
         middle: mov $11,%eax\n ret\ntarget: mov $23,%eax\n ret\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    ) else {
        return;
    };
    for threads in ["--threads=1", "--threads=8"] {
        let output = t.path("out");
        link(
            &bald_bfd_executable(),
            &output,
            &t.objects,
            &["--defsym=alias=middle", "--defsym=middle=target", "--defsym=target=middle", threads],
        );
        assert_eq!(run(&output).status.code(), Some(23));
        let result = uncached(bald_bfd_executable())
            .args([
                "--no-fork",
                "--defsym=alias=missing_a",
                "--defsym=missing_a=missing_b",
                "--defsym=missing_b=missing_a",
                threads,
                "-o",
            ])
            .arg(&output)
            .args(&t.objects)
            .output()
            .unwrap();
        assert!(!result.status.success());
        let stderr = String::from_utf8_lossy(&result.stderr);
        assert!(stderr.contains("undefined or cyclic"), "{stderr}");
    }
}

/// `--defsym heap=end --defsym top=heap+0x1000`, as embedded links set up a
/// heap. GNU ld evaluates the options in order; ld.lld declares them all first.
#[test]
fn a_defsym_expression_reads_an_alias_of_a_linker_made_or_common_symbol() {
    let t = bald_test_support_host_tools::asm_links::AsmLinks::new();
    let object = t.obj("o", ".globl _start\n_start: ret\n.comm shared,16,8\n.data\n.quad 1\n.bss\n.zero 8\n");
    let value = |name: &str| {
        let symbols = t.readelf("-sW");
        let line = symbols.lines().find(|line| line.split_whitespace().last() == Some(name)).unwrap();
        u64::from_str_radix(line.split_whitespace().nth(1).unwrap(), 16).unwrap()
    };
    for driver in ["ld.bfd", "ld.lld"] {
        for target in ["end", "shared", "__bss_start"] {
            let alias = format!("--defsym=heap={target}");
            for expression in ["heap+0x1000", "DEFINED(heap) ? heap+0x1000 : 5"] {
                let top = format!("--defsym=top={expression}");
                t.link_ok(&t.bald(driver), &[&alias, &top, &object]);
                assert_eq!(value("top"), value("heap") + 0x1000, "{driver} {target} {expression}");
                if target == "shared" {
                    assert_eq!(value("heap"), value("shared"), "{driver}");
                }
            }
            // Read before it is assigned.
            t.link_ok(&t.bald(driver), &["--defsym=top=DEFINED(heap) ? 7 : 5", &alias, &object]);
            assert_eq!(value("top"), if driver == "ld.bfd" { 5 } else { 7 }, "{driver} {target}");
        }
    }
}

/// GNU ld drops an empty `.data` with its `-Tdata` address: what follows
/// neither moves there (a huge file) nor makes the link fail as overlapping.
#[test]
fn an_empty_section_does_not_apply_its_address_in_an_unpaged_link() {
    let t = bald_test_support_host_tools::asm_links::AsmLinks::new();
    let object =
        t.obj("o", ".globl _start\n_start: ret\n.data\n.section .extra,\"aw\"\n.globl extra\nextra: .quad 1\n");
    for magic in ["-n", "-N"] {
        t.link_ok(&t.bald("ld.bfd"), &[magic, &object]);
        let unplaced = t.symbol_value("extra");
        for address in ["-Tdata=0x10000", "-Tdata=0x800000"] {
            t.link_ok(&t.bald("ld.bfd"), &[magic, address, &object]);
            assert_eq!(t.symbol_value("extra"), unplaced, "{magic} {address}");
        }
    }
}

/// GNU ld pads inside an output placed at an address its inputs are more
/// aligned than, also beside an assignment or an INSERT script.
#[test]
fn an_unaligned_section_address_keeps_input_alignment_beside_assignments() {
    let t = bald_test_support_host_tools::asm_links::AsmLinks::new();
    let source = "_start: ret\n.p2align 6\n.globl _start,code,data,zero\ncode: ret\n.data\n.byte 1\n.p2align 6\n\
                  data: .quad 1\n.bss\n.zero 1\n.p2align 6\nzero: .zero 8\n";
    let object = t.obj("o", source);
    t.write("insert.ld", "SECTIONS { .other : { *(.other) } } INSERT AFTER .data;");
    let script = t.path("insert.ld");
    let script = script.to_str().unwrap();
    for extra in [&["--defsym=top=_start+1"][..], &["--defsym=top=end+1"], &["-T", script], &[]] {
        for (option, symbol) in [("-Ttext=0x500010", "code"), ("-Tdata=0x500010", "data"), ("-Tbss=0x500010", "zero")] {
            for magic in ["-znorelro", "-N"] {
                let args: Vec<_> = extra.iter().copied().chain([option, magic, &object]).collect();
                t.link_ok(&t.bald("ld.bfd"), &args);
                assert_eq!(t.symbol_value(symbol), 0x500080, "{extra:?} {option} {magic}");
            }
        }
    }
}

/// With an address for every segment, the lowest one carries the headers.
#[test]
fn a_rodata_segment_address_below_placed_text_carries_the_headers() {
    let t = bald_test_support_host_tools::asm_links::AsmLinks::new();
    let object = t.obj("o", ".globl _start,data\n_start: ret\n.data\ndata: .quad 1\n");
    for (address, base) in [("0x400000", 0x3f_f000), ("0x410000", 0x40_f000), ("0x300000", 0x2f_f000)] {
        let segment = format!("-Trodata-segment={address}");
        t.link_ok(&t.bald("ld.bfd"), &["-Ttext=0x500000", &segment, &object]);
        assert_eq!(t.symbol_value("_start"), 0x500000);
        assert_eq!(t.symbol_value("data"), base + 0x1000);
        let headers = t.readelf("-lW");
        let first = headers.lines().find(|line| line.trim_start().starts_with("LOAD")).unwrap();
        assert!(first.contains(&format!("0x{base:016x}")), "{headers}");
    }
}

/// Merged constants move with the padding before an unaligned address's
/// inputs, once: a second shift put them off their alignment.
#[test]
fn merged_constants_stay_aligned_after_an_unaligned_rodata_address() {
    let t = bald_test_support_host_tools::asm_links::AsmLinks::new();
    let object = t.obj(
        "o",
        ".globl _start\n_start: movdqa .Lc(%rip),%xmm0\nmovq %xmm0,%rdi\nsub $7,%edi\n\
         movdqa plain(%rip),%xmm1\nmov $60,%eax\nsyscall\n\
         .section .rodata,\"a\"\n.balign 32\nplain: .quad 9,10\n\
         .section .rodata.cst16,\"aM\",@progbits,16\n.balign 16\n.Lc: .quad 7,8\n\
         .section .rodata.b,\"a\"\n.balign 32\n.quad 5\n.section after,\"a\"\n.quad 1\n",
    );
    for address in ["0x700000", "0x700008", "0x700010"] {
        let start = format!("--section-start=.rodata={address}");
        for extra in [&[][..], &["--defsym=q=_start+4"]] {
            let flags: Vec<&str> = extra.iter().copied().chain([start.as_str(), object.as_str()]).collect();
            t.link_ok(&t.bald("ld.bfd"), &flags);
            run(&t.path("out"));
        }
    }
}

/// Data placed below the image base keeps its RELRO range and the headers it
/// leads when a later address moves the segments before it down.
#[test]
fn lowering_leading_segments_leaves_relro_and_headers_of_low_data() {
    let t = bald_test_support_host_tools::asm_links::AsmLinks::new();
    let object = t.obj(
        "o",
        ".globl _start\n_start: .cfi_startproc\nret\n.cfi_endproc\n\
         .section .note.a,\"a\",@note\n.long 0,0,1\n.section .rodata,\"a\"\n.quad 2\n\
         .section .data.rel.ro,\"aw\"\n.globl ro\nro: .quad _start\n.data\n.quad __ehdr_start\n",
    );
    t.link_ok(
        &t.bald("ld.bfd"),
        &[
            "-pie",
            "-znow",
            "-zrelro",
            "-Ttext-segment=0xa00000",
            "--section-start=.eh_frame=0x800100",
            "--section-start=.rodata=0x900000",
            &object,
        ],
    );
    let headers = t.readelf("-lW");
    let field = |line: &str, index: usize| {
        u64::from_str_radix(line.split_whitespace().nth(index).unwrap().trim_start_matches("0x"), 16).unwrap()
    };
    let relro = headers.lines().find(|line| line.trim_start().starts_with("GNU_RELRO")).unwrap();
    let ro = t.symbol_value("ro");
    assert!((field(relro, 2)..field(relro, 2) + field(relro, 5)).contains(&ro), "{ro:#x}\n{headers}");
    let first = headers.lines().find(|line| line.trim_start().starts_with("LOAD")).unwrap();
    assert_eq!((field(first, 1), field(first, 2)), (0, t.symbol_value("__ehdr_start")), "{headers}");
}

/// LLD only leaves its default layout for a SECTIONS command: a computed
/// `--defsym` or an assignment script moves no section and no segment.
#[test]
fn assignments_do_not_change_lld_segments_of_placed_sections() {
    let t = bald_test_support_host_tools::asm_links::AsmLinks::new();
    let object = t.obj(
        "o",
        ".globl _start\n_start: ret\n.section .rodata,\"a\"\n.quad 2\n\
         .section .data.rel.ro,\"aw\"\n.quad _start\n\
         .section .init_array,\"aw\",@init_array\n.quad _start\n.data\n.quad 3\n",
    );
    t.write("assign.ld", "q = _start + 4;\n");
    let script = t.path("assign.ld").display().to_string();
    for starts in [
        &["--section-start=.data.rel.ro=0x480000"][..],
        &["-Ttext=0x600000"],
        &["-Tdata=0x300000", "-Ttext=0x700008"],
        &["--section-start=.rodata=0x100000"],
        &["-Tdata=0x1000"],
    ] {
        let headers = |assignment: &str| {
            let flags: Vec<&str> = starts.iter().copied().chain([assignment, object.as_str()]).collect();
            t.link_ok(&t.bald("ld.lld"), &flags);
            t.readelf("-lW")
        };
        let plain = headers("--defsym=q=_start");
        assert_eq!(headers("--defsym=q=_start+4"), plain, "{starts:?}");
        assert_eq!(headers(&script), plain, "{starts:?}");
    }
}
