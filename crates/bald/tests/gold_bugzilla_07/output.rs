//! Output contents: `.gdb_index`, the TLS segment, the link map,
//! `.eh_frame` under `--sort-section` and local symbols in `.symtab`.

use super::*;

/// Gold PR 16108: gold wrote `.gdb_index` version 6 only; version 7 adds
/// the symbol kind and static/global attributes to each CU vector entry.
/// `--gdb-index` must produce version 7 with those attributes.
#[test]
fn pr_16108_gdb_index_version_7() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "m.c", "int main(void) { return 0; }\n", &["-g", "-ggnu-pubnames"]);
    f.driver_link_ok("gcc", &["-Wl,--gdb-index", "m.o", "-o", "m"]);
    let index = f.section_bytes("m", ".gdb_index");
    assert_eq!(u32::from_le_bytes(index[..4].try_into().unwrap()), 7);
    let dump = f.readelf(&["--debug-dump=gdb_index"], "m");
    assert!(dump.lines().any(|line| line.contains("main: 0 [global, function]")), "{dump}");
}

/// Gold PR 16320: gold padded the TLS segment's `p_memsz` up to its
/// alignment (0x2c of `.tdata` became 0x30) although there is no `.tbss`.
/// As with GNU ld, `p_filesz` and `p_memsz` must both equal the size of
/// `.tdata`.
#[test]
fn pr_16320_tls_memsz_not_padded() {
    let Some(f) = Fixture::native(&["g++"]) else { return };
    let src = "int i1 = 1;\nstatic int i2 = 2;\nint* const p1 __attribute__ ((aligned(32))) = &i1;\n\
               int* const p2 __attribute__ ((aligned(32))) = &i2;\n__thread int i3 = 1;\n\
               __thread char i4[40] = { 1 };\n";
    f.cc("g++", "x.cc", src, &["-O2", "-fPIC"]);
    f.gold_ok(&["-shared", "-z", "relro", "-o", "libx.so", "x.o"]);
    let (_, _, tdata) = f.section("libx.so", ".tdata").expect(".tdata");
    assert_eq!(tdata, 0x2c);
    let phdrs = f.readelf(&["-l"], "libx.so");
    let tls: Vec<&str> =
        phdrs.lines().find(|line| line.trim_start().starts_with("TLS")).unwrap().split_whitespace().collect();
    assert_eq!(tls[4], "0x00002c", "p_filesz: {phdrs}");
    assert_eq!(tls[5], "0x00002c", "p_memsz: {phdrs}");
}

/// Gold PR 16980: `-Map` left out sections that are not attached to a
/// segment, such as `.debug_line`, so the map did not say where they came
/// from. The map must list `.debug_line` and its input file.
#[test]
fn pr_16980_map_lists_debug_sections() {
    let Some(f) = Fixture::native(&["g++"]) else { return };
    f.cc("g++", "t.cc", "int main() {}\n", &["-g"]);
    f.driver_link_ok("g++", &["t.o", "-o", "t", "-Wl,-Map=t.map"]);
    assert!(f.section("t", ".debug_line").is_some());
    let map = std::fs::read_to_string(f.path("t.map")).unwrap();
    assert!(
        map.lines().any(|line| line.contains("t.o") && line.contains(".debug_line")),
        "no .debug_line input section in the map:\n{map}"
    );
}

/// Gold PR 17005: with `--sort-section=name`, gold sorted its optimized
/// `.eh_frame` data relative to the other input sections but wrote it at
/// the old offset, so the FDE relocations were off by 4 bytes and a C++
/// exception in an i386 PIE terminated the program. The exception must be
/// caught.
#[test]
fn pr_17005_eh_frame_with_sort_section_name() {
    let Some(f) = Fixture::native(&["g++"]) else { return };
    if !f.m32("g++") {
        return;
    }
    f.cc("g++", "a.cc", "void foo(void) {\n  throw 1;\n}\n", &["-m32", "-fPIE", "-g"]);
    let main = "void foo(void);\nint main()\n{\n  try {\n    foo();\n  }\n  catch (int i) {\n    return 0;\n  }\n  return -1;\n}\n";
    f.cc("g++", "b.cc", main, &["-m32", "-fPIE", "-g"]);
    f.driver_link_ok("g++", &["-m32", "-pie", "-Wl,-sort-section,name", "a.o", "b.o", "-o", "a32.out"]);
    let run = f.exec("a32.out");
    assert_eq!(run.status.code(), Some(0), "{:?}\n{}", run.status, stderr(&run));
}

/// Gold PR 17498: gold kept the assembler's temporary `.LC0` symbols for
/// string-merge sections in `.symtab`, making big programs much larger
/// than with GNU ld. By default (as with GNU ld's `--discard-locals` for
/// merge sections), `.L` locals in merged sections must be dropped.
#[test]
fn pr_17498_temporary_locals_in_merge_sections_discarded() {
    let Some(f) = Fixture::native(&["g++"]) else { return };
    let src = "void g(const char* x);\nvoid f() {\n  g(\"aoeuaoeuaoeuao\");\n}\n";
    f.cc("g++", "test.cpp", src, &["-fPIC", "-O2"]);
    assert!(f.nm(&[], "test.o").contains(".LC0"), "the object must carry .LC0");
    f.gold_ok(&["-shared", "test.o", "-o", "test.so"]);
    let syms = f.nm(&[], "test.so");
    assert!(!syms.contains(".LC0"), "{syms}");
}
