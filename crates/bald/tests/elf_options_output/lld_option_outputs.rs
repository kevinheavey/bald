#![cfg(target_os = "linux")]
use bald_test_support_lld_work::{Linker, Work};
use std::path::Path;

/// LLD 23 takes the target, and with it EI_OSABI, from the first input only
/// while nothing has fixed the target yet (`inferMachineType` returns early
/// once `ekind` is set). A linker script's `OUTPUT_FORMAT` sets it, and glibc's
/// `libc.so` script carries one, so a direct `ld.lld … -lc` link (no `-m`)
/// writes EI_OSABI = 0 (`UNIX - System V`) even though `libc.so.6` is
/// ELFOSABI_GNU; only naming `libc.so.6` directly makes LLD copy its GNU OSABI.
/// The script below is glibc's `libc.so` minus its comments, pointing at the
/// system `libc.so.6`.
#[test]
fn lld_output_format_script_keeps_system_v_osabi() {
    let libc = Path::new("/lib/x86_64-linux-gnu/libc.so.6");
    bald_test_support_host_tools::skip_unless!(libc.is_file(), "skipping: no {}", libc.display());
    let Some(w) = Work::new(&["llvm-mc"]) else {
        return;
    };
    w.asm("start.o", ".globl _start\n_start:\n  call puts@PLT\n  ret\n");
    w.write("libc.so", &format!("OUTPUT_FORMAT(elf64-x86-64)\nGROUP ( {} )\n", libc.display()));
    let osabi = |linker: Linker, out: &str| {
        w.ld_ok(linker, &["-pie", "--dynamic-linker", "/lib64/ld-linux-x86-64.so.2", "start.o", "libc.so", "-o", out]);
        std::fs::read(w.path(out)).expect("read output")[7]
    };
    let reference = osabi(Linker::Reference, "ref");
    assert_eq!(reference, 0, "LLD 23 writes ELFOSABI_NONE once OUTPUT_FORMAT fixed the target");
    assert_eq!(osabi(Linker::Bald, "bald"), reference, "EI_OSABI differs from LLD 23");
    w.write("format.ld", "OUTPUT_FORMAT(elf64-x86-64)\n");
    for inputs in [
        vec![libc.to_str().unwrap()],
        vec!["format.ld", libc.to_str().unwrap()],
        vec![libc.to_str().unwrap(), "format.ld"],
    ] {
        let value = |linker, out| {
            let mut args = vec!["-shared", "start.o"];
            args.extend_from_slice(&inputs);
            args.extend_from_slice(&["-o", out]);
            w.ld_ok(linker, &args);
            std::fs::read(w.path(out)).unwrap()[7]
        };
        assert_eq!(value(Linker::Bald, "bald-order"), value(Linker::Reference, "ref-order"), "{inputs:?}");
    }
}

/// LLD 23 adds each `.deplibs` library with `addFile(…, withLOption=true)`
/// while parsing the object, after the command line has been read, so the
/// library gets the `--as-needed` state in force at the end of the command
/// line: with `--as-needed` in effect a dependent library nothing references is
/// not recorded as DT_NEEDED.
#[test]
fn lld_dependent_library_follows_as_needed() {
    let Some(w) = Work::new(&["llvm-mc", "llvm-readelf"]) else {
        return;
    };
    w.asm("helper.o", ".globl helper\nhelper:\n  ret\n");
    w.ld_ok(Linker::Reference, &["-shared", "helper.o", "-soname", "libhelper.so", "-o", "libhelper.so"]);
    w.asm(
        "main.o",
        ".globl _start\n_start:\n  ret\n\
         .section .deplibs,\"MS\",@llvm_dependent_libraries,1\n  .asciz \"helper\"\n",
    );
    let needed = |linker: Linker, out: &str| {
        w.ld_ok(linker, &["-pie", "--as-needed", "main.o", "-L.", "-o", out]);
        w.needed(out)
    };
    let reference = needed(Linker::Reference, "ref");
    assert!(reference.is_empty(), "LLD 23 drops the unused dependent library: {reference:?}");
    assert_eq!(needed(Linker::Bald, "bald"), reference, "DT_NEEDED differs from LLD 23");
    let libraries = |linker, out, flags: &[&str]| {
        let mut args = vec!["-pie", "main.o", "-L."];
        args.extend_from_slice(flags);
        args.extend_from_slice(&["-o", out]);
        w.ld_ok(linker, &args);
        w.needed(out)
    };
    for flags in [&["--no-as-needed", "--as-needed"][..], &["--as-needed", "--no-as-needed"]] {
        let reference = libraries(Linker::Reference, "ref-state", flags);
        assert_eq!(libraries(Linker::Bald, "bald-state", flags), reference, "{flags:?}");
    }
    // `-u helper` is a reference of its own, so the library defining it is
    // needed (GNU ld PR 32816; LLD 23 drops it).
    let requested = libraries(Linker::Bald, "bald-state", &["--as-needed", "-u", "helper"]);
    assert_eq!(requested, ["libhelper.so"]);
}

/// `--print-gc-sections` lists every input section garbage collection removes,
/// mergeable ones included: LLD 23 prints `removing unused section
/// a.o:(.rodata.dead.str1.1)` and `…:(.rodata.cst8)` (GNU ld 2.44 lists them
/// too, and so do crt1's `.rodata.cst4` in every gcc link).
#[test]
fn lld_print_gc_sections_reports_mergeable_sections() {
    let Some(w) = Work::new(&["llvm-mc"]) else {
        return;
    };
    w.asm(
        "a.o",
        ".section .text._start,\"ax\",@progbits\n.globl _start\n_start:\n  ret\n\
         .section .text.dead,\"ax\",@progbits\n.globl dead\ndead:\n  leaq .Lstr(%rip), %rdi\n  movsd .Lk(%rip), %xmm0\n  ret\n\
         .section .rodata.dead.str1.1,\"aMS\",@progbits,1\n.Lstr:\n  .asciz \"DEAD_STRING\"\n\
         .section .rodata.cst8,\"aM\",@progbits,8\n.Lk:\n  .quad 0x400a000000000000\n",
    );
    let report = |linker: Linker, out: &str| {
        let result = w.ld_ok(linker, &["--gc-sections", "--print-gc-sections", "a.o", "-o", out]);
        String::from_utf8_lossy(&result.stdout).into_owned() + &String::from_utf8_lossy(&result.stderr)
    };
    let reference = report(Linker::Reference, "ref");
    for section in [".rodata.dead.str1.1", ".rodata.cst8"] {
        assert!(reference.contains(section), "LLD 23 reports {section}:\n{reference}");
    }
    let bald = report(Linker::Bald, "bald");
    for section in [".text.dead", ".rodata.dead.str1.1", ".rodata.cst8"] {
        assert!(bald.contains(section), "bald does not report removing {section}:\n{bald}");
    }
}

/// LLD 23's `PackageMetadataNote` writes `n_descsz = strlen(json) + 1` (the
/// JSON and its NUL) and pads the descriptor to 4 bytes after that count; GNU
/// ld 2.44 instead counts the padding (`n_descsz` rounded up to 4).
#[test]
fn lld_package_metadata_note_counts_only_the_json_and_its_nul() {
    let Some(w) = Work::new(&["llvm-mc"]) else {
        return;
    };
    w.asm("a.o", ".globl _start\n_start:\n  ret\n");
    let json = r#"{"type":"rpm","name":"x"}"#;
    assert_eq!(json.len() % 4, 1, "the JSON plus its NUL must need padding");
    let descsz = |linker: Linker, out: &str| {
        w.ld_ok(linker, &["-shared", &format!("--package-metadata={json}"), "a.o", "-o", out]);
        let out = w.ok("llvm-readelf", &["-n", out]);
        String::from_utf8_lossy(&out.stdout)
            .lines()
            .find(|line| line.trim_start().starts_with("FDO"))
            .and_then(|line| line.split_whitespace().nth(1).map(str::to_owned))
            .unwrap_or_else(|| panic!("no FDO note in {out:?}"))
    };
    let reference = descsz(Linker::Reference, "ref.so");
    assert_eq!(reference, format!("{:#010x}", json.len() + 1), "LLD 23 counts the JSON and its NUL");
    assert_eq!(descsz(Linker::Bald, "bald.so"), reference, ".note.package n_descsz differs from LLD 23");
}

/// LLD 23 builds `.gdb_index` from `.debug_gnu_pubnames`/`pubtypes`; with none
/// in the inputs it silently writes an index with an empty symbol table and the
/// link succeeds, `--fatal-warnings` or not.
#[test]
fn lld_gdb_index_without_pubnames_links_under_fatal_warnings() {
    let Some(w) = Work::new(&["clang"]) else {
        return;
    };
    w.write("a.c", "int helper(int x) { return x + 1; }\nvoid _start(void) { helper(1); }\n");
    w.ok("clang", &["--target=x86_64-linux-gnu", "-g", "-O0", "-fPIC", "-c", "a.c", "-o", "a.o"]);
    let args = ["-shared", "--gdb-index", "--fatal-warnings", "a.o", "-o"];
    w.ld_ok(Linker::Reference, &[&args[..], &["ref.so"]].concat());
    let out = w.run(&w.ld_path(Linker::Bald), &[&args[..], &["bald.so"]].concat());
    assert!(out.status.success(), "bald refuses the link LLD 23 accepts:\n{}", String::from_utf8_lossy(&out.stderr));
}

/// lld loads a `.deplibs` name `foo` by searching `-L` for `libfoo.so` or
/// `libfoo.a`, and skips it only when that search finds a file already
/// loaded. Bald skipped it whenever any command-line file was named
/// `libfoo.*`, wherever it lived and whatever it held, so here the call
/// to `foo_sym` (only in `L2/libfoo.so`) was left undefined.
#[test]
fn dependent_libraries_are_not_skipped_for_unrelated_files_of_the_same_name() {
    let Some(w) = Work::new(&["llvm-mc", "llvm-ar"]) else {
        return;
    };
    for dir in ["L2", "L3"] {
        std::fs::create_dir_all(w.path(dir)).unwrap();
    }
    w.asm("f.o", ".globl foo_sym\n.type foo_sym,@function\nfoo_sym: ret\n");
    w.ld_ok(Linker::Reference, &["-shared", "-soname", "B", "-o", "L2/libfoo.so", "f.o"]);
    w.asm("other.o", ".globl other_sym\nother_sym: ret\n");
    w.ok("llvm-ar", &["rc", "L3/libfoo.a", "other.o"]);
    w.asm("libfoo.helpers.o", ".globl helper_sym\nhelper_sym: ret\n");
    w.asm(
        "d.o",
        ".section .deplibs,\"MS\",@llvm_dependent_libraries,1\n.asciz \"foo\"\n\
         .text\n.globl _start\n_start: call foo_sym@PLT\n",
    );
    for unrelated in ["L3/libfoo.a", "libfoo.helpers.o"] {
        for linker in [Linker::Reference, Linker::Bald] {
            w.ld_ok(linker, &["d.o", unrelated, "-LL2", "-o", "out"]);
            let dynamic = w.readelf(&["-d"], "out");
            assert!(dynamic.contains("[B]"), "{linker:?} with {unrelated}: {dynamic}");
        }
    }
}

/// An ELF64 little-endian file's program headers: (type, flags, offset,
/// vaddr, paddr, filesz, memsz, align).
fn program_headers(bytes: &[u8]) -> Vec<[u64; 8]> {
    let word = |at: usize, len: usize| {
        let mut value = [0u8; 8];
        value[..len].copy_from_slice(&bytes[at..at + len]);
        u64::from_le_bytes(value)
    };
    let (phoff, phnum) = (word(0x20, 8) as usize, word(0x38, 2) as usize);
    (0..phnum)
        .map(|i| {
            let at = phoff + i * 56;
            std::array::from_fn(|field| if field < 2 { word(at + 4 * field, 4) } else { word(at + 8 * (field - 1), 8) })
        })
        .collect()
}

/// LLD 23 writes `-z nobtcfi` and `-z wxneeded` as section-less
/// PT_OPENBSD_NOBTCFI and PT_OPENBSD_WXNEEDED headers on any target, flags
/// PF_X and every other field 0, right after PT_GNU_STACK and before
/// PT_GNU_PROPERTY and the notes; repeating a keyword adds nothing. A PHDRS
/// script lists its own headers (naming PT_OPENBSD_WXNEEDED as 0x65a3dbe7),
/// and a relocatable link has none. Bald refused `-z wxneeded` and dropped
/// `-z nobtcfi` as unknown.
#[test]
fn openbsd_z_markers_follow_lld() {
    let Some(w) = Work::new(&["llvm-mc"]) else {
        return;
    };
    w.asm(
        "a.o",
        ".globl _start\n_start: ret\n.data\n.quad _start\n\
         .section .note.gnu.property,\"a\",@note\n.p2align 3\n.long 4,16,5\n.asciz \"GNU\"\n\
         .long 0xc0000002,4,3\n.p2align 3\n\
         .section .note.x,\"a\",@note\n.long 4,4,1\n.asciz \"ABC\"\n.long 0\n",
    );
    w.write(
        "phdrs.lds",
        "PHDRS { ph PT_PHDR PHDRS; text PT_LOAD FILEHDR PHDRS; data PT_LOAD; wx PT_OPENBSD_WXNEEDED; \
         sc PT_OPENBSD_SYSCALLS FLAGS(5); }\n\
         SECTIONS { . = SIZEOF_HEADERS + 0x200000; .text : { *(.text) } :text .data : { *(.data) } :data }\n",
    );
    // Layout (and so every LOAD and section-covering header's place) is Bald's
    // own; the section-less headers and the order of the rest must be LLD's.
    let compared =
        |headers: Vec<[u64; 8]>| -> Vec<[u64; 8]> {
            headers
                .into_iter()
                .filter(|h| h[0] != 1)
                .map(|h| {
                    if matches!(h[0], 0x6474_e551 | 0x65a3_dbe0..=0x65a3_dbef) {
                        h
                    } else {
                        [h[0], 0, 0, 0, 0, 0, 0, 0]
                    }
                })
                .collect()
        };
    for kind in [
        &[][..],
        &["-pie"],
        &["-shared"],
        &["-static", "-z", "execstack", "-z", "stack-size=0x2000"],
        &["-z", "nognustack"],
        &["-T", "phdrs.lds"],
        &["-r"],
    ] {
        for keywords in
            [&[][..], &["-z", "wxneeded"], &["-z", "nobtcfi"], &["-z", "wxneeded", "-z", "nobtcfi", "-z", "wxneeded"]]
        {
            let headers = |linker, out: &str| {
                let mut args = vec!["a.o", "-o", out];
                args.extend_from_slice(kind);
                args.extend_from_slice(keywords);
                w.ld_ok(linker, &args);
                compared(program_headers(&std::fs::read(w.path(out)).unwrap()))
            };
            let reference = headers(Linker::Reference, "ref");
            assert_eq!(headers(Linker::Bald, "bald"), reference, "{kind:?} {keywords:?}");
            let marked = reference.iter().filter(|h| h[0] & !0xf == 0x65a3_dbe0 && h[1] == 1).count();
            let expected = if kind.contains(&"-r") || kind.contains(&"phdrs.lds") {
                0
            } else {
                keywords.contains(&"wxneeded") as usize + keywords.contains(&"nobtcfi") as usize
            };
            assert_eq!(marked, expected, "LLD 23 wrote {reference:x?} for {kind:?} {keywords:?}");
        }
    }
}
