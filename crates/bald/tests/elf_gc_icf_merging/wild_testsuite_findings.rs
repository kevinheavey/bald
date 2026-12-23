#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{bald_ok, read_at_va, readelf_stdout, sym_addr};
use bald_test_support_drivers::{CheckedCommand, uncached, write_fixture};
use std::os::unix::fs::PermissionsExt as _;
use std::path::{Path, PathBuf};
use std::process::Command;

fn cc_link(t: &TestDir, inputs: &[&Path], flags: &[&str]) -> PathBuf {
    let directory = t.path("driver");
    std::fs::create_dir_all(&directory).unwrap();
    let script = write_fixture(
        directory.join("ld"),
        format!("#!/bin/bash\nexec -a ld \"{}\" --no-fork --threads=1 \"$@\"\n", bald_bfd_executable().display()),
    );
    std::fs::set_permissions(&script, std::fs::Permissions::from_mode(0o755)).unwrap();
    let image = t.path("cc-image");
    uncached("cc")
        .arg(format!("-B{}", directory.display()))
        .args(inputs)
        .args(flags)
        .output_file(&image)
        .checked_as("cc link");
    image
}

fn symbol(image: &Path, name: &str) -> Vec<String> {
    readelf_stdout(&["-Ws"], image)
        .lines()
        .find_map(|line| {
            let fields: Vec<_> = line.split_whitespace().collect();
            (fields.len() >= 8 && fields[7] == name).then(|| fields.iter().map(|s| s.to_string()).collect())
        })
        .unwrap_or_else(|| panic!("missing symbol {name}"))
}

#[test]
fn unwind_search_header_is_opt_in() {
    let mut t = TestDir::new();
    let obj = t.object(
        "frame.s",
        ".text\n.globl _start\n_start:\n.cfi_startproc\nret\n.cfi_endproc\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    let image = t.path("out");
    bald_ok(&image, &[], &[&obj]);
    assert!(readelf_stdout(&["-SW"], &image).contains(".eh_frame "));
    assert!(!readelf_stdout(&["-SW"], &image).contains(".eh_frame_hdr"));
    assert!(!readelf_stdout(&["-Wl"], &image).contains("GNU_EH_FRAME"));
    bald_ok(&image, &["--eh-frame-hdr"], &[&obj]);
    assert!(readelf_stdout(&["-Wl"], &image).contains("GNU_EH_FRAME"));
}

#[test]
fn allocated_merged_strings_keep_their_element_metadata() {
    let mut t = TestDir::new();
    let obj = t.object("strings.s", ".text\n.globl _start\n_start: ret\n.section .rodata.str1.1,\"aMS\",@progbits,1\n.asciz \"hello\"\n.section .note.GNU-stack,\"\",@progbits\n");
    let comment = t.object(
        "comment.s",
        ".section .comment,\"MS\",@progbits,1\n.asciz \"producer\"\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    let image = t.path("out");
    bald_ok(&image, &[], &[&obj]);
    let sections = readelf_stdout(&["-SW"], &image);
    let row = sections.lines().find(|l| l.contains(" .rodata ")).unwrap();
    assert!(row.contains("AMS"), "{row}");
    assert!(row.contains(" 01 "), "{row}");
    let script = t.write(
        "layout.ld",
        "SECTIONS { .text 0x401000 : { *(.text) } .rodata : { *(.rodata*) } .comment : { *(.comment) } }",
    );
    bald_ok(&image, &["-T", script.to_str().unwrap()], &[&obj, &comment]);
    let sections = readelf_stdout(&["-SW"], &image);
    for name in [" .rodata ", " .comment "] {
        let row = sections.lines().find(|l| l.contains(name)).unwrap();
        assert!(row.contains("MS"), "{row}");
        assert!(row.contains(" 01 "), "{row}");
    }
}

#[test]
fn gc_keeps_the_systemtap_base_referenced_by_probe_notes() {
    let mut t = TestDir::new();
    let obj = t.object("probe.s", ".text\n.globl _start\n_start: mov $60,%eax\nmov $42,%edi\nsyscall\n.section .stapsdt.base,\"aG\",@progbits,probe_base,comdat\nprobe_base: .byte 0\n.section .note.stapsdt,\"\",@note\n.quad probe_base\n.section .note.GNU-stack,\"\",@progbits\n");
    let image = t.path("out");
    bald_ok(&image, &["--gc-sections"], &[&obj]);
    assert!(readelf_stdout(&["-SW"], &image).contains(".stapsdt.base"));
    assert_ne!(u64::from_str_radix(&symbol(&image, "probe_base")[1], 16).unwrap(), 0);
    assert_eq!(Command::new(image).status().unwrap().code(), Some(42));
}

#[test]
fn partial_local_stripping_preserves_relocation_values() {
    let mut t = TestDir::new();
    let obj = t.object("locals.s", ".text\n.globl _start\n_start: mov local_target(%rip),%edi\nmov $60,%eax\nsyscall\n.data\nlocal_target: .long 42\n.section .note.GNU-stack,\"\",@progbits\n");
    for flags in [vec!["-r", "-x"], vec!["-x", "-r"]] {
        let partial = t.path("partial.o");
        bald_ok(&partial, &flags, &[&obj]);
        assert!(!readelf_stdout(&["-Ws"], &partial).contains("local_target"));
        let image = t.path("out");
        bald_ok(&image, &[], &[&partial]);
        assert_eq!(Command::new(image).status().unwrap().code(), Some(42));
    }
}

#[test]
fn tls_common_coalesces_size_alignment_and_thread_storage() {
    let mut t = TestDir::new();
    let a = t.obj("a.c", "__thread char tls[3] __attribute__((common,aligned(32))); int ordinary[3];", &["-fcommon"]);
    let b = t.obj("b.c", "__thread char tls[7] __attribute__((common,aligned(16))); int ordinary[7];", &["-fcommon"]);
    let main = t.object(
        "main.c",
        r#"
#include <pthread.h>
#include <stdint.h>
extern __thread char tls[7]; extern int ordinary[7];
static void *check(void *p) { return (void *)(long)(tls[6] || ordinary[6]!=9); }
int main(void) {
 if ((uintptr_t)tls%32 || tls[6]) return 1;
 tls[6]=7; ordinary[6]=9;
 pthread_t thread; void *result;
 if (pthread_create(&thread,0,check,0) || pthread_join(thread,&result)) return 2;
 return result!=0 || tls[6]!=7;
}
"#,
    );
    let image = cc_link(&t, &[&main, &a, &b], &["-pthread", "-no-pie"]);
    Command::new(&image).checked_as("TLS COMMON runtime");
    let tls = symbol(&image, "tls");
    assert_eq!((&tls[2], &tls[3]), (&"7".to_string(), &"TLS".to_string()));
    let shared = cc_link(&t, &[&a, &b], &["-shared"]);
    assert_eq!(symbol(&shared, "tls")[3], "TLS");
}

#[test]
fn gc_drops_a_dead_groups_nonallocated_companions() {
    let mut t = TestDir::new();
    let obj = t.object("groups.s", ".text\n.globl _start\n_start: ret\n.section .text.dead,\"axG\",@progbits,dead,comdat\n.weak dead\ndead: ret\n.section .debug_dead,\"G\",@progbits,dead,comdat\ndead_debug: .long 7\n.section .debug_only,\"G\",@progbits,debug_only,comdat\n.long 9\n.section .note.GNU-stack,\"\",@progbits\n");
    let image = t.path("out");
    bald_ok(&image, &["--gc-sections"], &[&obj]);
    let sections = readelf_stdout(&["-SW"], &image);
    assert!(!sections.contains(".debug_dead"));
    assert!(sections.contains(".debug_only"));
    assert!(!readelf_stdout(&["-Ws"], &image).contains("dead_debug"));
}

#[test]
fn exported_unwind_terminator_retains_its_storage() {
    let mut t = TestDir::new();
    let obj = t.object("exports.s", ".section .debug_info,\"\",@progbits\n.globl debug_symbol\n.type debug_symbol,@object\ndebug_symbol: .byte 0\n.size debug_symbol,1\n.section .eh_frame,\"a\",@progbits\n.globl frame_symbol\n.type frame_symbol,@object\nframe_symbol: .long 0\n.size frame_symbol,4\n.section .note.GNU-stack,\"\",@progbits\n");
    let image = t.path("out.so");
    bald_ok(&image, &["-shared", "--export-dynamic", "--gc-sections", "--eh-frame-hdr"], &[&obj]);
    assert_eq!(symbol(&image, "frame_symbol")[2], "4");
    assert_eq!(symbol(&image, "debug_symbol")[2], "1");
    assert!(readelf_stdout(&["-SW"], &image).contains(".eh_frame"));
    assert!(!readelf_stdout(&["-Wl"], &image).contains("GNU_EH_FRAME"));
}

#[test]
fn full_scripts_compose_and_empty_sections_keep_explicit_load_addresses() {
    let mut t = TestDir::new();
    let obj = t.object(
        "script.s",
        ".text\n.globl _start\n_start: ret\n.data\n.quad 42\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    let first = t.path("first.ld");
    let second = t.path("second.ld");
    // `value=1;` with no spaces is a syntax error in GNU ld 2.44 (inside
    // SECTIONS) and in LLD 23 ("malformed number: ;"), and GNU ld reads
    // `empty_start=.;` in an output section as a file name ("cannot find
    // empty_start=.") -- the script lexer takes `=` as a name character. With
    // the spaces both accept the scripts, give `value` 2 (`^=` is XOR in
    // both) and pass the ASSERTs.
    std::fs::write(&first, "SECTIONS { .text 0x401000 : { *(.text) } value = 1; value ^= 3; }").unwrap();
    std::fs::write(&second, "SECTIONS { .data 0x403000 : { *(.data) } .empty : AT(0x700000) ALIGN(4096) { empty_start = .; } ASSERT(value==2,\"xor\") ASSERT(LOADADDR(.empty)==0x700000,\"empty LMA\") }").unwrap();
    let image = t.path("out");
    bald_ok(&image, &["-T", first.to_str().unwrap(), "-T", second.to_str().unwrap()], &[&obj]);
    assert_eq!(u64::from_str_radix(&symbol(&image, "value")[1], 16).unwrap(), 2);
}

#[test]
fn shared_references_demand_provide_definitions() {
    let mut t = TestDir::new();
    let provider =
        t.obj("provider.c", "extern char provided; long read_provided(void) { return (long)&provided; }", &["-fPIC"]);
    let shared = t.path("provider.so");
    Command::new("cc").arg("-shared").input_output(&provider, &shared).checked_as("reference DSO");
    let main = t.object("main.c", "long read_provided(void); int main(void) { return read_provided()!=42; }");
    let script = t.write("provide.ld", "SECTIONS { PROVIDE(provided = 42); } INSERT AFTER .text;");
    let image = cc_link(&t, &[&main, &shared], &["-no-pie", "-Wl,-T", script.to_str().unwrap()]);
    Command::new(image).checked_as("DSO-demanded PROVIDE");
}

#[test]
fn old_tags_undefs_and_last_emulation_match_gnu() {
    let mut t = TestDir::new();
    let obj = t.object("options.s", ".text\n.globl _start\n_start: ret\n.data\n.globl data\ndata: .quad 1\n.section .note.GNU-stack,\"\",@progbits\n");
    let image = t.path("out");
    bald_ok(&image, &["-shared", "--disable-new-dtags", "-z", "now"], &[&obj]);
    let dynamic = readelf_stdout(&["-Wd"], &image);
    assert!(dynamic.contains("(BIND_NOW)"), "{dynamic}");
    assert!(!dynamic.contains("(FLAGS)"), "{dynamic}");
    bald_ok(&image, &["-m", "invalid", "-m", "elf_x86_64"], &[&obj]);
    let undef = t.object(
        "undef.s",
        ".text\n.globl _start\n_start: ret\n.data\n.quad missing\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    bald_ok(&image, &["-z", "undefs"], &[&undef]);
}

#[test]
fn explicit_stack_warnings_and_default_script_rwx_policy() {
    let mut t = TestDir::new();
    let obj = t.object(
        "warning.s",
        ".text\n.globl _start\n_start: ret\n.data\n.long 1\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    let image = t.path("out");
    let result = bald_ok(&image, &["-z", "execstack", "--warn-execstack"], &[&obj]);
    assert!(String::from_utf8_lossy(&result.stderr).contains("executable stack"));
    let script = t.write("rwx.ld", "SECTIONS { . = 0x401000; .text : { *(.text) } .data : { *(.data) } }");
    let result = bald_ok(&image, &["-T", script.to_str().unwrap()], &[&obj]);
    assert!(String::from_utf8_lossy(&result.stderr).contains("RWX"));
    let result = bald_ok(&image, &["-flavor", "ld.lld", "-T", script.to_str().unwrap()], &[&obj]);
    assert!(result.stderr.is_empty(), "{}", String::from_utf8_lossy(&result.stderr));
    let result = bald_ok(&image, &["-T", script.to_str().unwrap(), "--warn-rwx-segments"], &[&obj]);
    assert!(String::from_utf8_lossy(&result.stderr).contains("RWX"));
}

#[test]
fn gdb_index_is_built_after_the_final_multi_cu_link() {
    let mut t = TestDir::new();
    let flags = &["-g", "-ggnu-pubnames", "-ffunction-sections"];
    let a = t.obj("a.c", "int a(int x) { return x*2; }", flags);
    let b = t.obj("b.c", "int b(int x) { return x+3; }", flags);
    let partial = t.path("partial.o");
    bald_ok(&partial, &["-r", "--gdb-index"], &[&a, &b]);
    let main = t.obj("main.c", "int a(int),b(int); int main(void) { return a(21)!=42 || b(39)!=42; }", flags);
    let image = cc_link(&t, &[&main, &partial], &["-Wl,--gdb-index"]);
    assert!(readelf_stdout(&["-SW"], &image).contains(".gdb_index"));
    Command::new(image).checked_as("multi-CU final link");
}

#[test]
fn empty_array_bounds_are_local_and_section_relative_in_gnu_mode() {
    let mut t = TestDir::new();
    let obj = t.object("bounds.s", ".text\n.globl _start\n_start: ret\n.data\n.quad __preinit_array_start,__preinit_array_end,__ehdr_start\n.section .note.GNU-stack,\"\",@progbits\n");
    let image = t.path("out");
    bald_ok(&image, &[], &[&obj]);
    for name in ["__preinit_array_start", "__preinit_array_end", "__ehdr_start"] {
        let row = symbol(&image, name);
        assert_eq!(row[4], "LOCAL");
        assert_ne!(row[6], "ABS");
    }
    assert_eq!(symbol(&image, "__preinit_array_start")[1], symbol(&image, "__preinit_array_end")[1]);
}

/// A script that loads the headers away from the default base moves
/// `__ehdr_start` with them, as GNU ld and lld do.
#[test]
fn ehdr_start_follows_headers_a_script_places() {
    let mut t = TestDir::new();
    let obj = t.object(
        "ehdr.s",
        ".text\n.globl _start\n_start: ret\n.data\n.quad __ehdr_start\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    let script =
        t.write("ehdr.ld", "SECTIONS { . = 0x20000000 + SIZEOF_HEADERS; .text : { *(.text) } .data : { *(.data) } }");
    let image = t.path("out");
    bald_ok(&image, &["-T", script.to_str().unwrap()], &[&obj]);
    assert_eq!(sym_addr(&image, "__ehdr_start"), 0x2000_0000);
    let data = readelf_stdout(&["-x", ".data"], &image);
    assert!(data.contains("00000020 00000000"), "{data}");
}

#[test]
fn partial_group_signatures_and_discarded_function_declarations_keep_metadata() {
    let mut t = TestDir::new();
    let signature = t.obj("signature.s", ".section .text.keep,\"axG\",@progbits,.Lsignature,comdat\n.globl keep\nkeep: ret\n.section .note.GNU-stack,\"\",@progbits\n", &["-Wa,-L"]);
    let partial = t.path("combined-signature.o");
    bald_ok(&partial, &["-r", "-X"], &[&signature]);
    let row = symbol(&partial, ".Lsignature");
    assert_ne!(row[6], "ABS");
    let winner = t.object("winner.s", ".section .text.keep,\"axG\",@progbits,key,comdat\n.globl keep\nkeep: ret\n.section .note.GNU-stack,\"\",@progbits\n");
    let loser = t.object("loser.s", ".section .text.keep,\"axG\",@progbits,key,comdat\n.globl missing\n.type missing,@function\nmissing: ret\n.section .note.GNU-stack,\"\",@progbits\n");
    let reference = t.object(
        "reference.s",
        ".text\n.globl _start\n_start: call missing\nret\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    bald_ok(&partial, &["-r"], &[&reference, &winner, &loser]);
    assert_eq!(symbol(&partial, "missing")[3], "FUNC");
}

#[test]
fn partial_stripping_keeps_locals_named_by_relocations() {
    let mut t = TestDir::new();
    let obj = t.object("named.s", ".text\n.globl _start\n_start:\n.byte 0xe8\n.reloc .,R_X86_64_PLT32,used-4\n.long 0\nmov %eax,%edi\nmov $60,%eax\nsyscall\n.section .text.used,\"ax\",@progbits\nused: mov $42,%eax\nret\nunused: nop\n.section .note.GNU-stack,\"\",@progbits\n");
    let partial = t.path("partial.o");
    bald_ok(&partial, &["-r", "-x"], &[&obj]);
    let symbols = readelf_stdout(&["-Ws"], &partial);
    assert!(symbols.lines().any(|line| line.ends_with(" used")));
    assert!(!symbols.lines().any(|line| line.ends_with(" unused")));
    let image = t.path("out");
    bald_ok(&image, &[], &[&partial]);
    assert_eq!(Command::new(image).status().unwrap().code(), Some(42));
}

/// GNU ld's `-r -s` drops the locals no relocation names, as `-r -x` does.
#[test]
fn partial_strip_all_discards_unnamed_locals() {
    let mut t = TestDir::new();
    let obj = t.object("strip.s", ".text\n.globl _start\n_start: call used\nret\nused: ret\nunused: nop\n.section .note.GNU-stack,\"\",@progbits\n");
    let partial = t.path("partial.o");
    bald_ok(&partial, &["-r", "-s"], &[&obj]);
    let symbols = readelf_stdout(&["-Ws"], &partial);
    assert!(symbols.lines().any(|line| line.ends_with(" _start")));
    assert!(!symbols.lines().any(|line| line.ends_with(" unused")), "{symbols}");
}

#[test]
fn tls_common_storage_survives_script_replay_and_partial_allocation() {
    let mut t = TestDir::new();
    let common = t.object("common.c", "__thread char value[7] __attribute__((common,aligned(32)));");
    let existing = t.object("existing.s", ".section .tbss,\"awT\",@nobits\n.globl existing\n.type existing,@tls_object\nexisting: .zero 5\n.section .note.GNU-stack,\"\",@progbits\n");
    let partial = t.path("allocated.o");
    bald_ok(&partial, &["-r", "-d"], &[&existing, &common]);
    let row = symbol(&partial, "value");
    assert_eq!(row[3], "TLS");
    assert_eq!(u64::from_str_radix(&row[1], 16).unwrap(), 32);
    let main = t.object(
        "main.c",
        "extern __thread char value[7]; int main(void) { if(value[6]) return 1; value[6]=42; return value[6]!=42; }",
    );
    let image = cc_link(&t, &[&main, &partial], &["-no-pie"]);
    Command::new(image).checked_as("allocated partial TLS COMMON");
    let script = t.write("tls.ld", "SECTIONS { .mytls 0x20000 : { *(.tbss) *(.tcommon) } }");
    let shared = t.path("scripted.so");
    bald_ok(&shared, &["-shared", "-T", script.to_str().unwrap()], &[&existing, &common]);
    let row = symbol(&shared, "value");
    assert_eq!(row[3], "TLS");
    assert_eq!(u64::from_str_radix(&row[1], 16).unwrap(), 32);
    assert!(readelf_stdout(&["-SW"], &shared).contains(".mytls"));
}

#[test]
fn losing_comdat_weak_names_survive_only_with_live_references() {
    let mut t = TestDir::new();
    let winner = t.object("winner.s", ".section .text.keep,\"axG\",@progbits,key,comdat\n.globl keep\nkeep: ret\n.section .note.GNU-stack,\"\",@progbits\n");
    let loser = t.object("loser.s", ".section .text.keep,\"axG\",@progbits,key,comdat\n.weak losing_only\n.type losing_only,@function\n.globl losing_strong\nlosing_strong:\nlosing_only: ret\n.section .note.GNU-stack,\"\",@progbits\n");
    let reference = t.object(
        "reference.s",
        ".weak losing_only\n.data\n.globl pointer\npointer: .quad losing_only\n.section .note.GNU-stack,\"\",@progbits\n");
    let main = t.object(
        "main.s",
        ".text\n.globl _start\n_start: mov $60,%eax\nmov $42,%edi\nsyscall\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    let image = t.path("out");
    for lld in [false, true] {
        let mode = if lld { "ld.lld" } else { "ld.bfd" };
        bald_ok(&image, &["-flavor", mode], &[&main, &winner, &loser, &reference]);
        if lld {
            assert_eq!(symbol(&image, "losing_only")[6], "UND");
        } else {
            assert!(!readelf_stdout(&["-Ws"], &image).contains("losing_only"));
        }
        // Either symtab policy must resolve the surviving weak reference to zero.
        assert_eq!(read_at_va(&image, sym_addr(&image, "pointer"), 8), [0; 8]);
        assert_eq!(Command::new(&image).status().unwrap().code(), Some(42));
        bald_ok(&image, &["-flavor", mode, "--gc-sections"], &[&main, &winner, &loser, &reference]);
        assert!(!readelf_stdout(&["-Ws"], &image).contains("losing_only"));
        assert_eq!(Command::new(&image).status().unwrap().code(), Some(42));
        bald_ok(
            &image,
            &["-flavor", mode, "--gc-sections", "-u", "losing_only", "--unresolved-symbols=ignore-all"],
            &[&main, &winner, &loser, &reference],
        );
        assert!(!readelf_stdout(&["-Ws"], &image).contains("losing_only"));
        assert_eq!(Command::new(&image).status().unwrap().code(), Some(42));
    }
}

#[test]
fn script_merging_reads_wide_terminators_as_whole_characters() {
    let mut t = TestDir::new();
    let obj = t.object("wide.s", ".text\n.globl _start\n_start: ret\n.section .wide,\"aMS\",@progbits,4\n.p2align 2\n.globl long_string,short_string\nlong_string: .long 0x100,0x41,0\nshort_string: .long 0x41,0\n.section .note.GNU-stack,\"\",@progbits\n");
    let script = t.write("wide.ld", "SECTIONS { .text 0x401000 : { *(.text) } .wide : { *(.wide) } }");
    let image = t.path("out");
    bald_ok(&image, &["-T", script.to_str().unwrap()], &[&obj]);
    assert_eq!(sym_addr(&image, "short_string"), sym_addr(&image, "long_string") + 4);
    assert_eq!(read_at_va(&image, sym_addr(&image, "long_string"), 12), [0, 1, 0, 0, 0x41, 0, 0, 0, 0, 0, 0, 0]);
}

/// Links of 8,192 or more input sections bin them in parallel, which left
/// out what the serial binning keeps: the element metadata every contributor
/// agrees on, and in ld.lld mode their OS flags.
#[test]
fn large_links_keep_section_flags_and_entry_sizes() {
    let mut t = TestDir::new();
    let obj = t.object(
        "a.s",
        ".text\n.globl _start\n_start: ret\n\
         .section .same,\"aMS\",@progbits,1\n.asciz \"a\"\n.section .mixed,\"aMS\",@progbits,1\n.asciz \"b\"\n\
         .section .held,\"awR\",@progbits\n.quad 1\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    let other = t.object(
        "b.s",
        ".section .same,\"aMS\",@progbits,1\n.asciz \"a\"\n.section .mixed,\"a\",@progbits\n.asciz \"b\"\n\
         .section .held,\"aw\",@progbits\n.quad 1\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    let padding: String = (0..8_192).map(|section| format!(".section .p{section},\"e\"\n.byte 0\n")).collect();
    let padding = t.object("padding.s", &padding);
    let script = t.write(
        "layout.ld",
        "SECTIONS { .text 0x401000 : { *(.text) } .same : { *(.same) } .mixed : { *(.mixed) } .held : { *(.held) } }",
    );
    let image = t.path("out");
    for flavor in ["ld.bfd", "ld.lld"] {
        let args = ["-flavor", flavor, "-T", script.to_str().unwrap()];
        let flags = |objects: &[&std::path::Path]| {
            bald_ok(&image, &args, objects);
            let sections = readelf_stdout(&["-SW"], &image);
            [".same", ".mixed", ".held"].map(|name| {
                let row = sections.lines().find(|line| line.contains(&format!(" {name} "))).unwrap();
                let fields: Vec<&str> = row.split_once(']').unwrap().1.split_whitespace().collect();
                (fields[5].to_owned(), fields[6].to_owned())
            })
        };
        let small = flags(&[&obj, &other]);
        assert_eq!((small[0].0.as_str(), small[0].1.as_str()), ("01", "AMS"), "{flavor}");
        assert_eq!((small[1].0.as_str(), small[1].1.as_str()), ("00", "A"), "{flavor}");
        assert_eq!(small[2].1, if flavor == "ld.lld" { "WAR" } else { "WA" });
        assert_eq!(flags(&[&obj, &other, &padding]), small, "{flavor}");
    }
}

/// Parallel binning aligned all of a file's sections of one name to the
/// strictest of them, leaving a hole before the first that code walking the
/// section from `__start_` to `__stop_` read as an entry.
#[test]
fn large_links_place_sections_of_mixed_alignment_without_holes() {
    let mut t = TestDir::new();
    let first = t.object(
        "a.s",
        ".text\n.globl _start\n_start: lea __start_set(%rip), %rax\n lea __stop_set(%rip), %rax\n\
         .section set,\"aw\",@progbits\n.p2align 2\n.long 1\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    let second = t.object(
        "b.s",
        ".section set,\"aw\",@progbits\n.p2align 2\n.long 2\n\
         .section set,\"aw\",@progbits,unique,1\n.p2align 3\n.long 3\n\
         .section set,\"aw\",@progbits,unique,2\n.p2align 2\n.long 4\n\
         .section set,\"aw\",@progbits,unique,3\n.p2align 4\n.long 5\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    let padding: String = (0..8_192).map(|section| format!(".section .p{section},\"e\"\n.byte 0\n")).collect();
    let padding = t.object("padding.s", &padding);
    let image = t.path("out");
    for flavor in ["ld.bfd", "ld.lld"] {
        for objects in [&[&*first, &second][..], &[&first, &second, &padding]] {
            bald_ok(&image, &["-flavor", flavor], objects);
            let start = sym_addr(&image, "__start_set");
            assert_eq!(sym_addr(&image, "__stop_set") - start, 20, "{flavor}");
            let entries: Vec<u8> = [1u32, 2, 3, 4, 5].iter().flat_map(|entry| entry.to_le_bytes()).collect();
            assert_eq!(read_at_va(&image, start, 20), entries, "{flavor}");
        }
    }
}
