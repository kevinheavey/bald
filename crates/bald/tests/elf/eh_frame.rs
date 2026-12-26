#![cfg(not(windows))]

use bald_test_support_base::elf_core::{TestDir, run};
use bald_test_support_base::elf_tools::{read_at_va, readelf_stdout, sym_addr};
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_elf::elf_harness::{assert_success, bald_ld, driver, x86_64_host};
use bald_test_support_elf::elf_script::system_ld;
use std::path::Path;
use std::process::Command;

/// (file offset, size) of section `name`, from `readelf -SW`.
fn section(image: &Path, name: &str) -> (usize, usize) {
    let table = readelf_stdout(&["-SW"], image);
    let line = table
        .lines()
        .find(|line| line.split_whitespace().any(|field| field == name))
        .unwrap_or_else(|| panic!("no {name} in\n{table}"));
    let fields: Vec<&str> = line.split(']').nth(1).unwrap().split_whitespace().collect();
    let hex = |s: &str| usize::from_str_radix(s, 16).unwrap();
    (hex(fields[3]), hex(fields[4]))
}

/// `.eh_frame_hdr`'s search-table entries, as (pc, FDE) offsets from it.
fn search_table(image: &Path) -> Vec<(i32, i32)> {
    let (offset, _) = section(image, ".eh_frame_hdr");
    let bytes = std::fs::read(image).unwrap();
    let word = |at: usize| i32::from_le_bytes(bytes[at..at + 4].try_into().unwrap());
    let count = word(offset + 8) as usize;
    (0..count).map(|i| (word(offset + 12 + 8 * i), word(offset + 16 + 8 * i))).collect()
}

/// Rewrite the 24-byte records of an ELF64 object's relocation section
/// `name`.
fn edit_relocations(object: &Path, name: &str, edit: impl FnOnce(&mut Vec<Vec<u8>>)) {
    let mut d = std::fs::read(object).unwrap();
    let u16_at = |d: &[u8], at: usize| u16::from_le_bytes(d[at..at + 2].try_into().unwrap()) as usize;
    let u64_at = |d: &[u8], at: usize| u64::from_le_bytes(d[at..at + 8].try_into().unwrap()) as usize;
    let (shoff, shentsize, shnum, shstrndx) = (u64_at(&d, 0x28), u16_at(&d, 0x3a), u16_at(&d, 0x3c), u16_at(&d, 0x3e));
    let header = |i: usize| shoff + i * shentsize;
    let strtab = u64_at(&d, header(shstrndx) + 0x18);
    for i in 0..shnum {
        let at = header(i);
        let start = strtab + u32::from_le_bytes(d[at..at + 4].try_into().unwrap()) as usize;
        let end = start + d[start..].iter().position(|&b| b == 0).unwrap();
        if &d[start..end] != name.as_bytes() {
            continue;
        }
        let (offset, size) = (u64_at(&d, at + 0x18), u64_at(&d, at + 0x20));
        let mut records: Vec<Vec<u8>> = d[offset..offset + size].chunks(24).map(<[u8]>::to_vec).collect();
        edit(&mut records);
        d[offset..offset + size].copy_from_slice(&records.concat());
        std::fs::write(object, d).unwrap();
        return;
    }
    panic!("no {name} in {}", object.display());
}

const THROWS: &str = r#"#include <cstdio>
#include <stdexcept>
__attribute__((noinline)) int f1(int x) { if (x > 100) throw std::runtime_error("a"); return x * 7 + 1; }
__attribute__((noinline)) int f2(int x) { if (x > 100) throw std::runtime_error("a"); return x * 7 + 1; }
template <class T> __attribute__((noinline)) T tmpl(T x) { if (x > 100) throw x; return x + 5; }
int use_other(int);
int main(int c, char **) {
    int r = f1(c) + f2(c) + tmpl(c);
    try { f1(1000); } catch (std::exception &e) { std::printf("c1 %s\n", e.what()); }
    try { f2(1000); } catch (std::exception &e) { std::printf("c2 %s\n", e.what()); }
    try { tmpl(1000); } catch (int v) { std::printf("c3 %d\n", v); }
    std::printf("%d %d\n", r, use_other(c));
}
"#;

const OTHER: &str = r#"template <class T> __attribute__((noinline)) T tmpl(T x) { if (x > 100) throw x; return x + 5; }
int use_other(int c) { return tmpl(c); }
"#;

fn compile_cxx(t: &TestDir, name: &str, source: &str) -> std::path::PathBuf {
    let src = t.write(name, source);
    let obj = src.with_extension("o");
    Command::new("g++").args(["-O1", "-c", "-o"]).arg(&obj).arg(&src).checked_output();
    obj
}

/// Relocations in a tool-rewritten object need not be in offset order; the
/// record walk assumed they were and failed with an internal error. They are
/// sorted, as lld sorts them.
#[test]
fn unsorted_eh_frame_relocations_are_sorted() {
    let Some(t) = TestDir::x86_64() else { return };
    let a = compile_cxx(&t, "a.cc", THROWS);
    let b = compile_cxx(&t, "b.cc", OTHER);
    edit_relocations(&a, ".rela.eh_frame", |records| records.reverse());
    let exe = t.path("out");
    driver(&t, "g++").arg("-o").arg(&exe).arg(&a).arg(&b).checked_output();
    assert_eq!(String::from_utf8_lossy(&run(&exe).stdout), "c1 a\nc2 a\nc3 1000\n22 6\n");
}

#[test]
fn icf_matches_unwind_rules_with_unsorted_relocations() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let mut source = String::from(
        ".text\n.globl _start\n_start: lea probes(%rip),%r12\ncall f\nmov %eax,%ebx\ncall k\n\
         add %ebx,%eax\nsub $42,%eax\nmov %eax,%edi\nmov $60,%eax\nsyscall\n",
    );
    for (name, cfa) in [("f", 8), ("g", 8), ("h", 16), ("k", 16)] {
        source.push_str(&format!(
            ".section .text.{name},\"ax\",@progbits\n.globl {name}\n{name}:\n\
             .cfi_startproc\n.cfi_def_cfa_offset {cfa}\nmov $42,%eax\nret\n.cfi_endproc\n"
        ));
    }
    source.push_str(".data\n.globl probes\nprobes: .quad f,g,h,k\n");
    let object = t.add_source("icf.s", &source);
    for reversed in [false, true] {
        if reversed {
            edit_relocations(&object, ".rela.eh_frame", |records| records.reverse());
        }
        for threads in [1, 4] {
            let cache = t.path(&format!("icf-{reversed}-{threads}.cache"));
            for cached in [false, true, true] {
                let image = t.path("icf.out");
                bald_ld()
                    .env("BALD_CACHE", if cached { cache.as_path() } else { Path::new("0") })
                    .args([
                        "--no-fork",
                        "--incremental",
                        "--stats",
                        "--icf=all",
                        "--eh-frame-hdr",
                        "--build-id=uuid",
                        &format!("--threads={threads}"),
                    ])
                    .input_output(&object, &image)
                    .checked_as("link ICF unwind ordering regression");
                assert_eq!(run(&image).status.code(), Some(42));
                let pointers = read_at_va(&image, sym_addr(&image, "probes"), 32);
                let addresses: Vec<_> =
                    pointers.as_chunks::<8>().0.iter().map(|bytes| u64::from_le_bytes(*bytes)).collect();
                assert_eq!(addresses[0], addresses[1], "matching CFI: reversed={reversed}");
                assert_eq!(addresses[2], addresses[3], "matching CFI: reversed={reversed}");
                assert_ne!(addresses[0], addresses[2], "distinct unwind rules");
            }
        }
    }
}

#[test]
fn unsorted_unwind_edges_collect_dead_functions_across_record_runs() {
    use std::fmt::Write as _;
    bald_test_support_host_tools::skip_unless!(cfg!(target_os = "linux") && x86_64_host());
    let Some(reference_ld) = system_ld() else {
        return;
    };
    let mut t = TestDir::new();
    let mut source = String::new();
    for i in 0..6144 {
        writeln!(source, ".section .text.f{i},\"ax\",@progbits\nf{i}:\n.cfi_startproc\nmov $42,%eax\nadd ${i},%eax\nsub ${i},%eax\nret\n.cfi_endproc").unwrap();
    }
    source.push_str(".data\ntable:\n");
    for i in 0..6144 {
        if i % 4 != 0 {
            writeln!(source, ".quad f{i}").unwrap();
        }
    }
    source.push_str(".section .text.start,\"ax\",@progbits\n.globl _start\n_start:\nlea table(%rip),%rbx\ncall *(%rbx)\ncmp $42,%eax\njne 1f\ncall *36856(%rbx)\ncmp $42,%eax\njne 1f\nmov $42,%edi\njmp 2f\n1: mov $99,%edi\n2: mov $60,%eax\nsyscall\n.section .note.GNU-stack,\"\",@progbits\n");
    let object = t.object("cursor.s", &source);
    let image = t.path("cursor");
    let cache_path = t.path("cursor.cache");
    for reversed in [false, true] {
        if reversed {
            edit_relocations(&object, ".rela.eh_frame", |records| records.reverse());
        }
        for gc in [false, true] {
            let flag = if gc { "--gc-sections" } else { "--no-gc-sections" };
            let expected = if gc { 4608 } else { 6144 };
            if !reversed {
                Command::new(reference_ld)
                    .args([flag, "--eh-frame-hdr"])
                    .input_output(&object, &image)
                    .checked_as("link cursor oracle");
                assert_eq!(run(&image).status.code(), Some(42));
                assert_eq!(search_table(&image).len(), expected);
            }
            for (threads, cache) in [(1, false), (4, false), (4, true), (4, true)] {
                bald_ld()
                    .env("BALD_CACHE", if cache { cache_path.as_path() } else { Path::new("0") })
                    .args([
                        "--no-fork",
                        "--eh-frame-hdr",
                        // Force a full link so repeated cache-enabled
                        // runs exercise saved GC/FDE precomputation.
                        "--build-id=uuid",
                        flag,
                        &format!("--threads={threads}"),
                    ])
                    .input_output(&object, &image)
                    .checked_as("link cursor runs");
                assert_eq!(run(&image).status.code(), Some(42));
                let table = search_table(&image);
                assert_eq!(table.len(), expected, "gc={gc}, reversed={reversed}");
                assert!(table.windows(2).all(|pair| pair[0].0 < pair[1].0));
            }
        }
    }
}

/// A relocatable link that discards a duplicate COMDAT function turns its
/// FDE's reference into R_*_NONE (lld's `-r` does). That FDE describes
/// nothing: like GNU ld and lld, the final link drops it, rather than
/// indexing a bogus address in the search table.
#[test]
fn fdes_whose_function_a_relocatable_link_discarded_are_dropped() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let object = t.add_source(
        "two.s",
        "\t.text\n\t.globl _start\n_start:\n\t.cfi_startproc\n\tmov $60, %eax\n\
         \txor %edi, %edi\n\tsyscall\n\t.cfi_endproc\n\
         gone:\n\t.cfi_startproc\n\tret\n\t.cfi_endproc\n",
    );
    // As `-r` leaves it: the second FDE's pc_begin relocation is NONE.
    edit_relocations(&object, ".rela.eh_frame", |records| records[1][8..].fill(0));
    let exe = t.link_ok(&["--eh-frame-hdr"]);
    assert_eq!(search_table(&exe).len(), 1);
    assert_eq!(readelf_stdout(&["-wf"], &exe).matches(" FDE ").count(), 1);
}

/// A function that ends where it starts (basic-block sections leave such
/// FDEs) shares its address with the next one: like lld, it gets no
/// search-table entry, where two entries for one address made the lookup
/// ambiguous.
#[test]
fn empty_fdes_stay_out_of_the_search_table() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "z.s",
        "\t.text\n\t.globl _start\nempty:\n\t.cfi_startproc\n\t.cfi_endproc\n\
         _start:\n\t.cfi_startproc\n\tmov $60, %eax\n\txor %edi, %edi\n\tsyscall\n\
         \t.cfi_endproc\n",
    );
    let exe = t.link_ok(&["--eh-frame-hdr"]);
    let table = search_table(&exe);
    assert_eq!(table.len(), 1, "{table:?}");
    assert_eq!(run(&exe).status.code(), Some(0));
}

/// Records after an input `.eh_frame` zero terminator are dropped with a
/// warning; only the terminator survives here. GNU ld 2.42 to 2.47 cannot
/// parse such a section: it warns and copies it whole, so its unwinders also
/// stop at the terminator and never see the FDE after it.
#[test]
fn records_after_a_terminator_are_dropped_with_a_warning() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "term.s",
        "\t.section .eh_frame,\"a\",@unwind\n\t.long 0\n\t.text\n\t.globl _start\n\
         _start:\n\t.cfi_startproc\n\tmov $60, %eax\n\txor %edi, %edi\n\tsyscall\n\
         \t.cfi_endproc\n",
    );
    let (exe, out) = t.link(&[]);
    assert_success(&out);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("ignoring the records after a zero length"), "{stderr}");
    assert_eq!(section(&exe, ".eh_frame").1, 4);
    assert_eq!(readelf_stdout(&["-wf"], &exe).matches(" FDE ").count(), 0);
    assert_eq!(run(&exe).status.code(), Some(0));
}

/// GCC's configure probe for EH-compatible `--gc-sections`
/// (`gcc_cv_ld_eh_gc_sections`): the whole `.eh_frame` is one relocated
/// word, a zero terminator in the object.
const GCC_EH_GC_PROBE: &str = "\t.section .text\n.globl _start\n\t.type _start, @function\n_start:\n\
     \t.long foo\n\t.size _start, .-_start\n\t.section .text.foo,\"ax\",@progbits\n\t.type foo, @function\n\
     foo:\n\t.long 0\n\t.size foo, .-foo\n\t.section .gcc_except_table.foo,\"a\",@progbits\n.L0:\n\t.long 0\n\
     \t.section .eh_frame,\"a\",@progbits\n\t.long .L0\n";

/// LLD 23 splits `.eh_frame` at the zero terminator and rejects the
/// relocation in it: "relocation is not in any piece", with or without
/// `--gc-sections`. So does a record after a terminator. GCC's probe then
/// concludes "no", as it does with LLD.
#[test]
fn lld_mode_rejects_relocations_outside_eh_frame_records() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("conftest.s", GCC_EH_GC_PROBE);
    for extra in [&["--gc-sections"][..], &[], &["--eh-frame-hdr"], &["--eh-frame-hdr", "--gc-sections"]] {
        let args = [&["-flavor", "ld.lld", "--entry=_start"][..], extra].concat();
        let (_, out) = t.link(&args);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "{extra:?} linked:\n{stderr}");
        assert!(stderr.contains(".eh_frame: relocation is not in any piece"), "{stderr}");
        assert!(stderr.starts_with("bald: error: "), "{stderr}");
    }
    // `-r` copies `.eh_frame` whole, as LLD does.
    let (_, out) = t.link(&["-flavor", "ld.lld", "-r"]);
    assert_success(&out);

    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "after.s",
        "\t.section .eh_frame,\"a\",@unwind\n\t.long 0\n\t.text\n\t.globl _start\n\
         _start:\n\t.cfi_startproc\n\tmov $60, %eax\n\txor %edi, %edi\n\tsyscall\n\
         \t.cfi_endproc\n",
    );
    let (_, out) = t.link(&["-flavor", "ld.lld"]);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && stderr.contains("relocation is not in any piece"), "{stderr}");
}

/// An old g++ "eh" CIE needs no decoding without a header (gold PR 6048),
/// but the relocation in the following terminator still has no owner.
#[test]
fn lld_mode_checks_relocations_after_an_unknown_augmentation() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "old.s",
        ".text\n.globl _start\n_start: ret\n.section .eh_frame,\"a\",@progbits\n\
         .long 20\n.long 0\n.byte 1\n.string \"eh\"\n.quad 0\n.byte 1, 0x78, 16, 0\n.long _start\n",
    );
    let (_, out) = t.link(&["-flavor", "ld.lld"]);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && stderr.contains("relocation is not in any piece"), "{stderr}");
}

/// Both GCC probes inspect the output section table. If the LSDA disappears
/// GCC disables per-function exception tables, even for COMDAT functions.
/// GNU ld keeps the target but also relocates the length word to its address.
/// Preserve the zero terminator so an unwinder can still walk the result.
#[test]
fn gnu_gc_keeps_relocated_terminator_targets_without_corrupting_the_table() {
    for text in [".text.foo", ".text.startup.foo"] {
        let Some(mut t) = TestDir::x86_64() else { return };
        t.add_source("conftest.s", &GCC_EH_GC_PROBE.replace(".text.foo", text));
        for extra in [&[][..], &["--eh-frame-hdr"]] {
            let args = [&["--entry=_start", "--gc-sections"][..], extra].concat();
            let exe = t.link_ok(&args);
            assert_eq!(section(&exe, ".gcc_except_table").1, 4);
            assert_eq!(section(&exe, ".eh_frame").1, 4);
            assert!(readelf_stdout(&["-wf"], &exe).contains("ZERO terminator"));
        }
        // A partial link copies the input record. It needs a real relocation
        // against the retained section, not an R_X86_64_NONE tombstone.
        let obj = t.link_ok(&["-r", "--entry=_start", "--gc-sections"]);
        assert_eq!(section(&obj, ".gcc_except_table.foo").1, 4);
        let relocs = readelf_stdout(&["-rW"], &obj);
        assert!(relocs.lines().any(|l| l.contains("R_X86_64_32 ") && l.contains(".gcc_except_table.foo")), "{relocs}");
    }
}

#[test]
fn gnu_gc_follows_only_real_relocations_in_the_terminator() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "frame.s",
        ".text\n.globl _start\n_start: ret\n.section .eh_frame,\"a\",@progbits\n\
         .reloc ., R_X86_64_NONE, unused\n.long target\n.long after\n",
    );
    t.add_source(
        "tables.s",
        ".globl target, unused, after\n.section .table,\"a\"\ntarget: .long 1\n\
         .section .unused,\"a\"\nunused: .long 2\n.section .after,\"a\"\nafter: .long 3\n",
    );
    let (exe, out) = t.link(&["--gc-sections", "--why-live=target"]);
    assert_success(&out);
    let explanation = String::from_utf8_lossy(&out.stdout);
    assert!(explanation.contains(".eh_frame"), "{explanation}");
    assert_eq!(section(&exe, ".table").1, 4);
    let sections = readelf_stdout(&["-SW"], &exe);
    assert!(!sections.contains(".unused") && !sections.contains(".after"), "{sections}");
}

#[test]
fn replacing_script_controls_whether_the_frame_keeps_its_target() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("conftest.s", GCC_EH_GC_PROBE);
    for (spec, keep) in [("*(.eh_frame)", false), ("KEEP(*(.eh_frame))", true)] {
        let script = t.write(
            "frame.ld",
            format!(
                "SECTIONS {{ . = 0x401000; .text : {{ *(.text*) }} .eh_frame : {{ {spec} }} \
                     .gcc_except_table : {{ *(.gcc_except_table*) }} }}"
            ),
        );
        let exe = t.link_ok(&["--gc-sections", "--entry=_start", "-T", script.to_str().unwrap()]);
        let sections = readelf_stdout(&["-SW"], &exe);
        assert_eq!(sections.contains(".eh_frame"), keep, "{sections}");
        assert_eq!(sections.contains(".gcc_except_table"), keep, "{sections}");
    }
}

/// GNU ld drops a string that only the LSDA pointer of a dead function names,
/// also if the script keeps `.eh_frame`.
#[test]
fn a_kept_frame_does_not_keep_the_merged_strings_of_dead_functions() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "dead.s",
        ".section .text._start,\"ax\"\n.globl _start\n_start:\n.cfi_startproc\n.cfi_lsda 0x1b, .Llive\nret\n.cfi_endproc\n\
         .section .text.dead,\"ax\"\n.globl dead\ndead:\n.cfi_startproc\n.cfi_lsda 0x1b, .Ldead\nret\n.cfi_endproc\n\
         .section .rodata.live,\"aMS\",@progbits,1\n.Llive: .string \"named by _start\"\n\
         .section .rodata.dead,\"aMS\",@progbits,1\n.Ldead: .string \"named by dead\"\n",
    );
    for spec in ["*(.eh_frame)", "KEEP(*(.eh_frame))"] {
        let script = t.write(
            "frame.ld",
            format!(
                "SECTIONS {{ . = 0x401000; .text : {{ *(.text*) }} .rodata : {{ *(.rodata*) }} \
                     .eh_frame : {{ {spec} }} }}"
            ),
        );
        let arguments = ["--gc-sections", "--entry=_start", "-T", script.to_str().unwrap()];
        let bytes = std::fs::read(t.link_ok(&arguments)).unwrap();
        let has = |text: &[u8]| bytes.windows(text.len()).any(|window| window == text);
        assert!(!has(b"named by dead"), "{spec}");
        assert!(has(b"named by _start"), "{spec}");
    }
}

/// LLD keeps both tables. See compatibility.md.
#[test]
fn lld_mode_drops_the_tables_of_dead_functions() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source(
        "dead.s",
        ".section .text._start,\"ax\"\n.globl _start\n_start:\n.cfi_startproc\n.cfi_lsda 0x1b, .Llive\nret\n.cfi_endproc\n\
         .section .text.dead,\"ax\"\n.globl dead\ndead:\n.cfi_startproc\n.cfi_lsda 0x1b, .Ldead\nret\n.cfi_endproc\n\
         .section .live,\"a\"\n.Llive: .long 1\n.section .dead,\"a\"\n.Ldead: .long 2\n",
    );
    let (exe, out) = t.link(&["-flavor", "ld.lld", "--gc-sections", "--entry=_start"]);
    assert_success(&out);
    let sections = readelf_stdout(&["-SW"], &exe);
    assert!(sections.contains(" .live ") && !sections.contains(" .dead "), "{sections}");
}

/// GNU ld's own default script with its `.eh_frame` description replaced.
fn default_script_with_eh_frame(t: &TestDir, eh_frame: &str) -> Option<std::path::PathBuf> {
    let Some(ld) = system_ld() else {
        eprintln!("skipping: no system ld to take the default script from");
        return None;
    };
    let out = Command::new(ld).arg("--verbose").output().unwrap();
    let text = String::from_utf8_lossy(&out.stdout);
    let script = text.split("==================================================").nth(1)?;
    let line =
        script.lines().find(|line| line.trim_start().starts_with(".eh_frame ") && line.contains("ONLY_IF_RO"))?;
    let path = t.write("eh.ld", script.replacen(line, eh_frame, 1));
    Some(path)
}

fn link_with_script(t: &TestDir, script: &Path, exe: &Path, inputs: &[&Path], extra: &[&str]) {
    driver(t, "g++")
        .args(["-no-pie", "-o"])
        .arg(exe)
        .args(inputs)
        .arg(format!("-Wl,-T,{}", script.display()))
        .args(extra)
        .checked_output();
}

/// Script symbols and data commands in `.eh_frame` sit around the rebuilt
/// records.
#[test]
fn script_symbols_and_data_take_their_place_around_the_records() {
    let Some(t) = TestDir::x86_64() else { return };
    let Some(script) = default_script_with_eh_frame(
        &t,
        "  .eh_frame : { __eh_start = .; LONG(0xdeadbeef) KEEP (*(.eh_frame)) __eh_end = .; LONG(0) }",
    ) else {
        return;
    };
    let a = compile_cxx(&t, "a.cc", THROWS);
    let b = compile_cxx(&t, "b.cc", OTHER);
    let exe = t.path("out");
    link_with_script(&t, &script, &exe, &[&a, &b], &[]);
    assert_eq!(String::from_utf8_lossy(&run(&exe).stdout), "c1 a\nc2 a\nc3 1000\n22 6\n");
    let (start, end) = (sym_addr(&exe, "__eh_start"), sym_addr(&exe, "__eh_end"));
    assert!(end > start + 0x40, "{start:#x}..{end:#x}");
    assert_eq!(read_at_va(&exe, start, 4), 0xdeadbeef_u32.to_le_bytes());
}

/// Input sections a script puts ahead of the records in `.eh_frame` come
/// first, as in ld. They were laid over the records, and the two writers
/// raced: the output changed from link to link.
#[test]
fn inputs_beside_the_records_neither_overlap_nor_race() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let Some(script) = default_script_with_eh_frame(&t, "  .eh_frame : { KEEP (*(.foo)) KEEP (*(.eh_frame)) }") else {
        return;
    };
    let foo = t.object("foo.s", ".section .foo,\"a\"\n.fill 64,1,0x5a\n");
    let a = compile_cxx(&t, "a.cc", THROWS);
    let b = compile_cxx(&t, "b.cc", OTHER);
    let exe = t.path("out");
    let mut digests = std::collections::BTreeSet::new();
    for threads in [1, 2, 7, 16, 32] {
        let threads = format!("-Wl,--threads={threads}");
        link_with_script(&t, &script, &exe, &[&foo, &a, &b], &[&threads]);
        digests.insert(std::fs::read(&exe).unwrap());
    }
    assert_eq!(digests.len(), 1, "the output differs between links");
    assert_eq!(String::from_utf8_lossy(&run(&exe).stdout), "c1 a\nc2 a\nc3 1000\n22 6\n");
    let (offset, size) = section(&exe, ".eh_frame");
    let bytes = std::fs::read(&exe).unwrap();
    assert_eq!(&bytes[offset..offset + 64], &[0x5a; 64]);
    assert!(size > 64 + 0x40);
}

/// Input sections named like a section the linker makes (`.plt`, `.got`,
/// `.dynsym`, `.interp`, ...) join it, after the linker's contents. A
/// generated build-ID replaces inputs of its reserved name, as GNU ld does.
/// Ordinary inputs were laid over the linker's contents (and
/// raced their writer), or ran past the section with an internal error.
#[test]
fn inputs_named_like_linker_sections_follow_its_contents() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let lib = t.path("libs.so");
    t.write("lib.c", "int shared_fn(int x) { return x + 1; }\n");
    Command::new("gcc").args(["-shared", "-fPIC", "-o"]).arg(&lib).arg(t.path("lib.c")).checked_output();
    let main = t.object(
        "main.c",
        "#include <stdio.h>\nextern int shared_fn(int);\n\
         int main(void) { printf(\"hi %d\\n\", shared_fn(3)); return 0; }\n",
    );
    for (name, flags) in [
        (".plt", "ax"),
        (".got", "aw"),
        (".got.plt", "aw"),
        (".dynsym", "a"),
        (".gnu.hash", "a"),
        (".gnu.version", "a"),
        (".note.gnu.build-id", "a"),
        (".eh_frame_hdr", "a"),
    ] {
        let extra = t.object("extra.s", &format!(".section {name},\"{flags}\"\n.fill 64,1,0x5a\n"));
        let exe = t.path("out");
        let mut digests = std::collections::BTreeSet::new();
        for threads in [1, 2, 16, 32] {
            driver(&t, "gcc")
                .arg(format!("-Wl,--threads={threads},--build-id"))
                .arg("-o")
                .arg(&exe)
                .arg(&main)
                .arg(&extra)
                .arg(&lib)
                .arg(format!("-Wl,-rpath,{}", t.path("").display()))
                .checked_output();
            digests.insert(std::fs::read(&exe).unwrap());
        }
        assert_eq!(digests.len(), 1, "{name}: the output differs between links");
        assert_eq!(String::from_utf8_lossy(&run(&exe).stdout), "hi 4\n", "{name}");
        let (offset, size) = section(&exe, name);
        let bytes = std::fs::read(&exe).unwrap();
        if name == ".note.gnu.build-id" {
            assert_eq!(size, 36);
            assert_eq!(&bytes[offset..offset + 16], &[4, 0, 0, 0, 20, 0, 0, 0, 3, 0, 0, 0, b'G', b'N', b'U', 0]);
        } else {
            assert!(size >= 64, "{name}: missing input payload");
            assert_eq!(&bytes[offset + size - 64..offset + size], &[0x5a; 64], "{name}");
        }
    }
}

/// Notes retain the script's input order even in a description of their own name.
#[test]
fn a_note_section_of_its_own_name_preserves_the_script_input_order() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("foo.s", ".section .foo,\"a\"\n.byte 0x5a\n");
    t.add_source("main.s", "\t.text\n\t.globl _start\n_start:\n\tmov $60, %eax\n\txor %edi, %edi\n\tsyscall\n");
    let script =
        t.write("s.ld", "SECTIONS { .text : { *(.text) } .note.gnu.build-id : { *(.foo) *(.note.gnu.build-id) } }\n");
    let (exe, out) = t.link(&["-T", script.to_str().unwrap(), "--build-id"]);
    assert_success(&out);
    let (offset, size) = section(&exe, ".note.gnu.build-id");
    let bytes = std::fs::read(&exe).unwrap();
    // .foo, alignment padding, then the build-ID note.
    assert_eq!(size, 4 + 16 + 20);
    assert_eq!(&bytes[offset..offset + 4], &[0x5a, 0, 0, 0]);
    assert_eq!(&bytes[offset + 4..offset + 20], b"\x04\0\0\0\x14\0\0\0\x03\0\0\0GNU\0");
}

/// clang types `.eh_frame` `SHT_X86_64_UNWIND`; gcc's startup files type it
/// `SHT_PROGBITS`. Both are one output section.
#[test]
fn clang_unwind_sections_join_gcc_ones() {
    let Some(t) = TestDir::x86_64() else { return };
    let source = t.write("a.c", "int main(void) { return 7; }\n");
    let object = t.path("a.o");
    let mut clang = Command::new("clang");
    clang.args(["-c", "-fasynchronous-unwind-tables", "-o"]);
    if clang.arg(&object).arg(&source).output().is_err() {
        return;
    }
    assert!(readelf_stdout(&["-SW"], &object).contains("X86_64_UNWIND"));
    let mut link = driver(&t, "cc");
    link.arg("-o").arg(t.path("out")).arg(&object).checked_output();
    assert_eq!(run(&t.path("out")).status.code(), Some(7));
}

/// A CIE names its personality routine through a `DW.ref.*` pointer in a
/// section nothing else names: `--gc-sections` keeps it, or the first throw
/// jumps to a dead address.
#[test]
fn personality_pointers_survive_section_collection() {
    let Some(t) = TestDir::x86_64() else { return };
    let source = t.write(
        "e.cc",
        "struct D { ~D(); };\nD::~D() { __builtin_printf(\"dropped\\n\"); }\n\
         int f(int x) { D d; if (x > 1) throw x; return x; }\n\
         int main(int c, char **) { try { return f(c); } catch (int e) { \
         __builtin_printf(\"caught %d\\n\", e); return 0; } }\n",
    );
    let object = t.path("e.o");
    Command::new("c++")
        .args(["-O1", "-fPIE", "-ffunction-sections", "-fdata-sections", "-c", "-o"])
        .arg(&object)
        .arg(&source)
        .checked_as("compile C++");
    let mut link = driver(&t, "c++");
    link.args(["-pie", "-Wl,--gc-sections", "-o"]).arg(t.path("out")).arg(&object).checked_output();
    let ran = Command::new(t.path("out")).arg("x").output().unwrap();
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "dropped\ncaught 2\n");
}

fn link_frames(t: &TestDir, flavor: &[&str], extra: &[&str]) -> std::path::PathBuf {
    // TestDir::link defaults to ld.bfd. Exercise the real bald argv[0] too.
    let exe = t.path("frames");
    Command::new(bald_test_support_base::bald_executable())
        .args(flavor)
        .arg("--eh-frame-hdr")
        .args(extra)
        .args(&t.objects)
        .arg("-o")
        .arg(&exe)
        .checked_output();
    exe
}

const START_CFI: &str = ".globl _start\n_start:\n.cfi_startproc\nret\n.cfi_endproc\n";
const AUX_CFI: &str = ".section .text.aux,\"ax\"\n.globl aux\naux:\n.cfi_startproc\nret\n.cfi_endproc\n";

/// GNU ld indexes the renamed FDE too. LLD relocates it as ordinary data.
#[test]
fn suffixed_frame_records_follow_the_driver() {
    use bald_test_support_elf::elf_metadata::section_address;
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("main.s", START_CFI);
    let obj = t.add_source("aux.s", AUX_CFI);
    Command::new("objcopy").args(["--rename-section", ".eh_frame=.eh_frame.extra"]).arg(&obj).checked_output();
    let (offset, size) = section(&obj, ".eh_frame.extra");
    let mut bytes = std::fs::read(&obj).unwrap()[offset..offset + size].to_vec();
    // The assembler's PC32 field follows the CIE, FDE length and CIE pointer.
    let pc = u32::from_le_bytes(bytes[..4].try_into().unwrap()) as usize + 12;
    for flavor in [&[][..], &["--flavor", "ld.lld"], &["--flavor", "ld.bfd"]] {
        let exe = link_frames(&t, flavor, &[]);
        let hdr = section_address(&exe, ".eh_frame_hdr");
        let mut expected = vec![sym_addr(&exe, "_start")];
        let aux = sym_addr(&exe, "aux");
        if flavor.last() == Some(&"ld.bfd") {
            assert!(!readelf_stdout(&["-SW"], &exe).contains(".eh_frame.extra"));
            expected.push(aux);
        } else {
            let addr = section_address(&exe, ".eh_frame.extra");
            let delta = (aux as i64 - (addr + pc as u64) as i64) as i32;
            bytes[pc..pc + 4].copy_from_slice(&delta.to_le_bytes());
            assert_eq!(section(&exe, ".eh_frame.extra").1, size);
            assert_eq!(read_at_va(&exe, addr, size), bytes);
        }
        expected.sort_unstable();
        let pcs: Vec<_> = search_table(&exe).iter().map(|&(pc, _)| hdr.wrapping_add_signed(pc.into())).collect();
        assert_eq!(pcs, expected, "{flavor:?}");
    }
}

/// A retained payload keeps the code it points to, and therefore its real FDE.
/// An unreferenced sibling must be collectable even when it contains no CFI.
#[test]
fn suffixed_frame_data_has_ordinary_gc_edges() {
    let Some(mut t) = TestDir::x86_64() else { return };
    t.add_source("main.s", START_CFI);
    t.add_source("aux.s", AUX_CFI);
    t.add_source(
        "data.s",
        r#"
.section .eh_frame.payload,"awR",@progbits
.globl payload
payload: .quad aux
.long 0xdeadbeef
.section .eh_frame.dead,"a",@progbits
.long 0x4321
"#,
    );
    for flavor in [&[][..], &["--flavor", "ld.lld"]] {
        for args in [&[][..], &["--gc-sections"]] {
            let exe = link_frames(&t, flavor, args);
            let sections = readelf_stdout(&["-SW"], &exe);
            assert_eq!(sections.contains(".eh_frame.dead"), args.is_empty());
            let line = sections.lines().find(|line| line.contains(".eh_frame.payload")).unwrap();
            assert!(line.split_whitespace().any(|s| s == "WAR"), "{line}");
            let mut expected = sym_addr(&exe, "aux").to_le_bytes().to_vec();
            expected.extend(0xdeadbeef_u32.to_le_bytes());
            assert_eq!(read_at_va(&exe, sym_addr(&exe, "payload"), 12), expected);
            assert_eq!(search_table(&exe).len(), 2);
        }
    }

    // The partial link passes the ordinary relocation on and keeps the
    // real frames for both live functions, so the next link can index them.
    let partial = t.link_ok(&["-flavor", "ld.lld", "-r", "-e", "_start", "--gc-sections"]);
    assert!(!readelf_stdout(&["-SW"], &partial).contains(".eh_frame.dead"));
    let relocs = readelf_stdout(&["-Wr"], &partial);
    assert!(relocs.contains(".rela.eh_frame.payload") && relocs.contains("R_X86_64_64"), "{relocs}");
    t.objects = vec![partial];
    let exe = link_frames(&t, &[], &[]);
    assert_eq!(search_table(&exe).len(), 2);
    assert_eq!(read_at_va(&exe, sym_addr(&exe, "payload"), 8), sym_addr(&exe, "aux").to_le_bytes());
}
