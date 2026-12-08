//! Inputs, outputs and options: -r groups, binary output, compressed
//! debug sections, --gdb-index, --start-lib, LTO archive rescans and
//! plugin options.

use super::*;

/// Gold PR 21493: `gold -r` rewrote each COMDAT group's sh_info to point
/// at a section symbol, losing the group signatures `abc` and `xyz`. The
/// relocatable output must keep the signatures.
#[test]
fn pr_21493_relocatable_link_keeps_group_signatures() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "a",
        "        .globl  _start\n_start:\n callq foo\n\n\
         .section        .text.bar,\"axG\",@progbits,abc,comdat\n\
         .section        .text.foo,\"axG\",@progbits,xyz,comdat\n\
         .global foo\nfoo:\n        mov $60, %rax\n        mov $0, %rdi\n        syscall\n",
    );
    f.gold_ok(&["-r", "a.o", "-o", "r.o"]);
    let groups = f.readelf(&["-g"], "r.o");
    for (signature, member) in [("abc", ".text.bar"), ("xyz", ".text.foo")] {
        let group = groups
            .split("COMDAT group section")
            .find(|group| group.contains(&format!("[{signature}]")))
            .unwrap_or_else(|| panic!("no group with signature {signature}:\n{groups}"));
        assert!(group.contains(member), "group {signature} lost {member}:\n{group}");
    }
    f.gold_ok(&["r.o", "-o", "a"]);
    assert_eq!(f.exec("a").status.code(), Some(0));
}

/// Gold PR 21518: `gcc -pie -Wl,-Ttext,100,-e,_start16,--oformat,binary`
/// (GCC configured with default PIE) failed with "binary output format
/// not compatible with -shared or -pie"; GNU ld ignores -pie there. The
/// flat image must hold just the code, with no interpreter path or
/// dynamic data appended.
#[test]
#[ignore = "Bald differs from gold PR 21518's fix: -pie with --oformat binary appends .interp, notes and dynamic tables"]
fn pr_21518_pie_is_ignored_for_binary_output() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.write("a.S", ".text\n.code16\n  .globl _start16\n_start16:\n  movw $0x1234, %ax\n  ret\n");
    f.driver_link_ok(
        "gcc",
        &["-pie", "-Wl,-Ttext,100,-e,_start16,--oformat,binary", "-nostdlib", "-s", "-o", "foo.com", "a.S"],
    );
    let image = std::fs::read(f.path("foo.com")).unwrap();
    assert_eq!(image, [0xb8, 0x34, 0x12, 0xc3], "flat image is not just the code");
}

/// A C file with enough types that its debug sections compress.
fn debug_heavy_source() -> String {
    let mut source = String::new();
    for i in 0..200 {
        source += &format!("struct s{i} {{ int a{i}; long b{i}; char c{i}[{}]; }}; struct s{i} v{i};\n", i + 1);
    }
    source + "int main(void) { return 0; }\n"
}

/// Links `a.o` twice with `--compress-debug-sections=<mode>
/// --build-id=sha1` and checks the outputs are identical, with zeroed
/// `ch_reserved` in every ELF64 compression header.
#[track_caller]
fn check_reproducible_compressed_debug(f: &Fixture, mode: &str) {
    let option = format!("-Wl,--compress-debug-sections={mode},--build-id=sha1");
    f.driver_link_ok("gcc", &[&option, "a.o", "-o", "a1"]);
    f.driver_link_ok("gcc", &[&option, "a.o", "-o", "a2"]);
    let headers = f.compression_headers("a1");
    assert!(!headers.is_empty(), "no debug section was compressed");
    for header in &headers {
        assert_eq!(u32::from_le_bytes(header[0..4].try_into().unwrap()), 1, "ch_type is not ELFCOMPRESS_ZLIB");
        assert_eq!(&header[4..8], &[0; 4], "ch_reserved is not zero: {header:x?}");
    }
    let (first, second) = (std::fs::read(f.path("a1")).unwrap(), std::fs::read(f.path("a2")).unwrap());
    assert!(first == second, "two identical links differ (build ID included)");
}

/// Gold PR 21857: with gABI (SHF_COMPRESSED) debug compression gold left
/// the 64-bit `Chdr`'s `ch_reserved` uninitialised, so every link got a
/// different --build-id. Two identical links must be byte-identical with
/// `ch_reserved` zero.
#[test]
fn pr_21857_compressed_debug_sections_are_reproducible() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "a.c", &debug_heavy_source(), &["-g"]);
    check_reproducible_compressed_debug(&f, "zlib");
}

/// Gold PR 21857, with the option spelled as in the report
/// (`--compress-debug-sections=zlib-gabi`, which gold and GNU ld accept).
#[test]
#[ignore = "Bald rejects --compress-debug-sections=zlib-gabi (its --help lists it)"]
fn pr_21857_zlib_gabi_compressed_debug_sections_are_reproducible() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "a.c", &debug_heavy_source(), &["-g"]);
    check_reproducible_compressed_debug(&f, "zlib-gabi");
}

/// Gold PR 21894: --gdb-index read a 32-bit `.debug_ranges` base address
/// selection entry (0xffffffff) zero-extended, never matched it against
/// -1 and so recorded garbage CU ranges. The index's address table must
/// cover both functions of an i386 CU whose range list uses base entries.
#[test]
fn pr_21894_gdb_index_honours_32bit_range_list_base_entries() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.gas(
        "as",
        "r",
        "\t.section .text.f1,\"ax\",@progbits\n\t.globl f1\nf1:\t.byte 0x90,0x90,0x90,0x90,0x90,0x90,0xc3\n.Lf1end:\n\
         \t.section .text.f2,\"ax\",@progbits\n\t.globl _start\n_start:\t.byte 0x90,0x90,0x90,0x90,0x90,0x90,0x90,0x90,0xc3\n.Lf2end:\n\
         \t.section .debug_abbrev,\"\",@progbits\n\
         \t.uleb128 1, 0x11, 1\n\t.uleb128 0x03, 0x08\n\t.uleb128 0x11, 0x01\n\t.uleb128 0x55, 0x17\n\t.uleb128 0, 0\n\
         \t.uleb128 2, 0x2e, 0\n\t.uleb128 0x03, 0x08\n\t.uleb128 0x3f, 0x19\n\t.uleb128 0, 0\n\t.byte 0\n\
         \t.section .debug_info,\"\",@progbits\n\t.long .Linfo_end - .Linfo_start\n.Linfo_start:\n\
         \t.short 4\n\t.long .debug_abbrev\n\t.byte 4\n\t.uleb128 1\n\t.asciz \"r.c\"\n\t.long 0\n\t.long .debug_ranges\n\
         \t.uleb128 2\n\t.asciz \"f1\"\n\t.uleb128 2\n\t.asciz \"_start\"\n\t.byte 0\n.Linfo_end:\n\
         \t.section .debug_ranges,\"\",@progbits\n\
         \t.long 0xffffffff, f1\n\t.long 0, .Lf1end - f1\n\
         \t.long 0xffffffff, _start\n\t.long 0, .Lf2end - _start\n\t.long 0, 0\n",
        &["--32"],
    );
    f.gold_ok(&["-m", "elf_i386", "--gdb-index", "r.o", "-o", "r"]);
    let dump = f.readelf(&["--debug-dump=gdb_index"], "r");
    let ranges: Vec<(u64, u64)> = dump
        .split("Address table:")
        .nth(1)
        .expect("no address table")
        .lines()
        .skip(1)
        .take_while(|line| !line.trim().is_empty())
        .filter_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            Some((u64::from_str_radix(fields.first()?, 16).ok()?, u64::from_str_radix(fields.get(1)?, 16).ok()?))
        })
        .collect();
    for (name, size) in [("f1", 7), ("_start", 9)] {
        let start = f.symbol("r", name).expect(name);
        let covered = ranges.iter().any(|&(lo, hi)| lo <= start && start + size <= hi);
        assert!(covered, "{name} [{start:#x}, +{size}) is not in the address table {ranges:x?}");
    }
}

/// Gold PR 22406: `gold --start-lib` (an unterminated library group and no
/// input files) died with an internal error in set_thread_count. It must
/// be rejected with a plain diagnostic.
#[test]
fn pr_22406_unterminated_start_lib_without_inputs_is_diagnosed() {
    let Some(f) = Fixture::new(&[]) else { return };
    rejected(&f.gold(&["--start-lib"]), "--start-lib");
    rejected(&f.gold(&["--start-lib", "-o", "out"]), "--start-lib -o out");
}

/// Gold PR 22448: when a shared library already had `__mulodi4` undefined
/// and the LTO plugin's new object added the first regular reference to
/// it, gold did not rescan the archive defining it and failed with an
/// undefined reference. The archive member must be pulled in.
#[test]
fn pr_22448_lto_added_reference_rescans_archive() {
    let Some(f) = Fixture::native(&["gcc", "ar"]) else { return };
    // __divti3 calls appear only when LTO generates code for `/`.
    f.cc("gcc", "dso1.c", "__int128 __divti3(__int128 a, __int128 b) { return 1; }\n", &["-O1", "-fPIC"]);
    f.cc("gcc", "dso2.c", "__int128 dso2(__int128 a, __int128 b) { return a / b; }\n", &["-O1", "-fPIC"]);
    let x = f.cc("gcc", "x.c", "__int128 __divti3(__int128 a, __int128 b) { return 7; }\n", &["-O1", "-fPIC"]);
    f.cc("gcc", "lto.c", "__int128 lto(__int128 a, __int128 b) { return a / b; }\n", &["-O1", "-fPIC", "-flto"]);
    f.archive("libx.a", &[&x]);
    f.driver_link_ok("gcc", &["-shared", "-nostdlib", "dso1.o", "-o", "libdso1.so"]);
    f.driver_link_ok("gcc", &["-shared", "-nostdlib", "dso2.o", "libdso1.so", "-o", "libdso2.so"]);
    assert!(!f.nm(&[], "lto.o").contains("__divti3"), "the IR object already names __divti3");
    f.driver_link_ok(
        "gcc",
        &[
            "-O1",
            "-flto",
            "-fPIC",
            "-shared",
            "-nostdlib",
            "lto.o",
            "libx.a",
            "libdso2.so",
            "-Wl,--no-undefined",
            "-o",
            "liblto.so",
        ],
    );
    let defined = f.readelf(&["--dyn-syms"], "liblto.so").lines().any(|line| {
        let fields: Vec<&str> = line.split_whitespace().collect();
        fields.len() >= 8 && fields[7] == "__divti3" && fields[6] != "UND"
    });
    assert!(defined, "__divti3 was not taken from libx.a");
}

/// Gold PR 22500: a gold built without plugin support parsed `-plugin X`
/// as `-p -lugin` ("cannot find -lugin"). `-plugin`/`-plugin-opt` must be
/// taken as the plugin options.
#[test]
fn pr_22500_single_dash_plugin_options_are_plugin_options() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("a", ".text\n.globl _start\n_start: ret\n");
    let out = f.gold(&["-plugin", "./no-such-plugin.so", "-plugin-opt=foo", "a.o", "-o", "a"]);
    let text = no_crash(&out, "-plugin");
    assert!(!text.contains("-lugin"), "-plugin was misparsed:\n{text}");
}
