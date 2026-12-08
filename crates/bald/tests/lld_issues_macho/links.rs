//! Ordinary inputs that ld64.lld mislinks, rejects or crashes on.

use crate::{Lab, objdump, unwind_entries};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_macho::lld_pairs::Image;
use bald_test_support_macho::macho::{assert_success, have_clangxx, llvm_tool};
use std::path::Path;

/// LLD #56386: `main.o libfoo1.a libfoo2.a libbar.a` for x86_64, where
/// libfoo1.a holds an arm64 `_foo` and libfoo2.a an x86_64 one that libbar.a
/// needs. ld64.lld crashes ("cannot be TLV"); ld64 skips the incompatible
/// member and takes `_foo` from libfoo2.a.
#[test]
#[ignore = "Bald shares LLD #56386: the incompatible archive member hides the later definition (undefined _foo)"]
fn lld_56386_incompatible_archive_member_does_not_hide_a_later_definition() {
    let Some(lab) = Lab::new() else { return };
    let foo = "void foo(void) {}\n";
    let foo_arm64 = lab.cc("arm64-apple-macos11", "foo_arm64.c", foo, &[]);
    let foo_x86_64 = lab.cc("x86_64-apple-macos11", "foo_x86_64.c", foo, &[]);
    let bar = lab.cc("x86_64-apple-macos11", "bar.c", "void foo(void);\nint bar(void) { foo(); return 0; }\n", &[]);
    let main = lab.cc("x86_64-apple-macos11", "main.c", "int bar(void);\nint main(void) { return bar(); }\n", &[]);
    let archive = |name: &str, member: &Path| {
        let path = lab.path(name);
        let out = llvm_tool("llvm-ar").arg("rcs").arg(&path).arg(member).output().unwrap();
        assert_success(&out, "llvm-ar");
        path
    };
    let libfoo1 = archive("libfoo1.a", &foo_arm64);
    let libfoo2 = archive("libfoo2.a", &foo_x86_64);
    let libbar = archive("libbar.a", &bar);
    lab.system_stub("");
    let path = lab.link_ok("x86_64", "a.out", &[&main, &libfoo1, &libfoo2, &libbar], &["-L.", "-lSystem"]);
    let image = Image::read(&path);
    let text = image.section("__TEXT", "__text").unwrap();
    let foo = image.value("_foo");
    assert!((text.address..text.address + text.size).contains(&foo), "_foo is not defined in __text");
}

/// LLD #62786: `--reproduce` with `-L` naming an empty directory writes a
/// tarball without that directory, so replaying its response file fails
/// with "directory not found" (an error under `-fatal_warnings`).
#[test]
#[ignore = "Bald shares LLD #62786: the reproduce tarball leaves out an empty -L directory, so its replay fails"]
fn lld_62786_reproduce_tarball_replays_with_an_empty_search_directory() {
    let Some(lab) = Lab::new() else { return };
    lab.cc("arm64-apple-macos11", "main.c", "int main(void) { return 0; }\n", &[]);
    lab.system_stub("");
    std::fs::create_dir_all(lab.path("foo")).unwrap();
    let flags = ["-L.", "-lSystem", "-Lfoo", "--reproduce=repro.tar", "-fatal_warnings"];
    lab.link_ok("arm64", "a.out", &[Path::new("main.o")], &flags);
    let unpacked = lab.path("unpacked");
    std::fs::create_dir_all(&unpacked).unwrap();
    let tar = std::process::Command::new("tar").arg("xf").arg(lab.path("repro.tar")).current_dir(&unpacked).output();
    let Ok(tar) = tar else {
        eprintln!("skipping: tar is missing");
        return;
    };
    assert_success(&tar, "tar");
    let root = std::fs::read_dir(&unpacked).unwrap().next().unwrap().unwrap().path();
    let replay = std::process::Command::new(bald_test_support_base::bald_as(lab.md.dir.path(), "ld64.lld"))
        .current_dir(&root)
        .env("BALD_CACHE", "0")
        .env("BALD_INCREMENTAL", "0")
        .arg("@response.txt")
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&replay.stderr);
    assert!(replay.status.success(), "the replay failed:\n{stderr}");
    assert!(!stderr.contains("not found"), "the replay misses a directory:\n{stderr}");
}

/// LLD #64865: a dylib with neither `LC_DYLD_INFO_ONLY` nor
/// `LC_DYLD_EXPORTS_TRIE` (only `LC_SYMTAB`) is refused by ld64.lld, so its
/// symbols are undefined; ld64 takes the exports from the symbol table.
#[test]
fn lld_64865_dylib_without_export_trie_exports_its_symbol_table() {
    let Some(lab) = Lab::new() else { return };
    let dylib = lab.yaml("libmc3.dylib", MINIMAL_DYLIB);
    let main = lab.cc(
        "x86_64-apple-macos11",
        "main.c",
        "int MC_Error_Message(void);\nint main(void) { return MC_Error_Message(); }\n",
        &[],
    );
    lab.system_stub("");
    let path = lab.link_ok("x86_64", "a.out", &[&main, &dylib], &["-L.", "-lSystem"]);
    let binds = objdump(&["--bind", "--lazy-bind"], &path);
    assert!(
        binds.lines().any(|l| l.contains("_MC_Error_Message") && l.contains("libmc3")),
        "_MC_Error_Message is not bound to libmc3:\n{binds}"
    );
}

/// An x86_64 dylib, `/usr/lib/libmc3.dylib`, defining `_MC_Error_Message`
/// in its symbol table and with no dyld info or export trie.
const MINIMAL_DYLIB: &str = "--- !mach-o
FileHeader:
  magic:           0xFEEDFACF
  cputype:         0x1000007
  cpusubtype:      0x3
  filetype:        0x6
  ncmds:           6
  sizeofcmds:      400
  flags:           0x100085
  reserved:        0x0
LoadCommands:
  - cmd:             LC_SEGMENT_64
    cmdsize:         152
    segname:         __TEXT
    vmaddr:          0
    vmsize:          4096
    fileoff:         0
    filesize:        4096
    maxprot:         5
    initprot:        5
    nsects:          1
    flags:           0
    Sections:
      - sectname:        __text
        segname:         __TEXT
        addr:            0x200
        size:            6
        offset:          0x200
        align:           4
        reloff:          0x0
        nreloc:          0
        flags:           0x80000400
        reserved1:       0x0
        reserved2:       0x0
        reserved3:       0x0
        content:         B801000000C3
  - cmd:             LC_SEGMENT_64
    cmdsize:         72
    segname:         __LINKEDIT
    vmaddr:          4096
    vmsize:          4096
    fileoff:         4096
    filesize:        35
    maxprot:         1
    initprot:        1
    nsects:          0
    flags:           0
  - cmd:             LC_SYMTAB
    cmdsize:         24
    symoff:          4096
    nsyms:           1
    stroff:          4112
    strsize:         19
  - cmd:             LC_DYSYMTAB
    cmdsize:         80
    ilocalsym:       0
    nlocalsym:       0
    iextdefsym:      0
    nextdefsym:      1
    iundefsym:       1
    nundefsym:       0
    tocoff:          0
    ntoc:            0
    modtaboff:       0
    nmodtab:         0
    extrefsymoff:    0
    nextrefsyms:     0
    indirectsymoff:  0
    nindirectsyms:   0
    extreloff:       0
    nextrel:         0
    locreloff:       0
    nlocrel:         0
  - cmd:             LC_ID_DYLIB
    cmdsize:         48
    dylib:
      name:            24
      timestamp:       1
      current_version: 0
      compatibility_version: 0
    Content:         '/usr/lib/libmc3.dylib'
    ZeroPadBytes:    3
  - cmd:             LC_BUILD_VERSION
    cmdsize:         24
    platform:        1
    minos:           720896
    sdk:             720896
    ntools:          0
LinkEditData:
  NameList:
    - n_strx:          1
      n_type:          0xF
      n_sect:          1
      n_desc:          0
      n_value:         512
  StringTable:
    - ''
    - _MC_Error_Message
...
";

/// LLD #72404: a dylib with no code of its own gets a `__TEXT` segment with
/// no sections from ld64.lld; ld64 writes an empty `__TEXT,__text`, which
/// `install_name_tool` relies on.
#[test]
fn lld_72404_dylib_without_code_has_an_empty_text_section() {
    let Some(lab) = Lab::new() else { return };
    let lib = lab.cc("arm64-apple-macos11", "a.c", "int foobar(int a, int b) { return a + b; }\n", &[]);
    lab.link_ok("arm64", "liba.dylib", &[&lib], &["-dylib", "-install_name", "/usr/lib/liba.dylib"]);
    let path = lab.link_ok("arm64", "libdummy.dylib", &[], &["-dylib", "-L.", "-la"]);
    let image = Image::read(&path);
    let text = image.section("__TEXT", "__text").expect("no __TEXT,__text section");
    assert_eq!(text.size, 0, "__text of a dylib without code");
}

/// LLD #139439: a relative-offset table holds `L2_end - table`, where L2 is
/// an 8-byte literal: the non-extern relocation points just past the end of
/// `__TEXT,__literal8`. ld64.lld reports "offset is outside the section" (or
/// crashes in `isCodeSection`); ld64 links it, keeping each end eight bytes
/// past its start.
#[test]
#[ignore = "Bald shares LLD #139439: a relocation to the end of __literal8 fails with \"offset is outside the section\""]
fn lld_139439_relocation_to_the_end_of_a_literal_section() {
    let Some(lab) = Lab::new() else { return };
    // The IR from the report, with the two tables global so that the test can find them.
    let ir = "@L1 = private constant [1 x i8] zeroinitializer, align 1
@L2 = private unnamed_addr constant [8 x i8] c\"\\01\\02\\03\\04\\05\\06\\07\\08\", align 1
@L3 = private constant [1 x i8] c\"\\09\", align 1
@starts = constant [3 x i32] [i32 trunc (i64 sub (i64 ptrtoint (ptr @L1 to i64), i64 ptrtoint (ptr @starts to i64)) to i32), i32 trunc (i64 sub (i64 ptrtoint (ptr @L2 to i64), i64 ptrtoint (ptr @starts to i64)) to i32), i32 trunc (i64 sub (i64 ptrtoint (ptr @L3 to i64), i64 ptrtoint (ptr @starts to i64)) to i32)], align 4
@ends = constant [3 x i32] [i32 trunc (i64 sub (i64 ptrtoint (ptr getelementptr inbounds ([1 x i8], ptr @L1, i64 1, i64 0) to i64), i64 ptrtoint (ptr @ends to i64)) to i32), i32 trunc (i64 sub (i64 ptrtoint (ptr getelementptr inbounds ([8 x i8], ptr @L2, i64 1, i64 0) to i64), i64 ptrtoint (ptr @ends to i64)) to i32), i32 trunc (i64 sub (i64 ptrtoint (ptr getelementptr inbounds ([1 x i8], ptr @L3, i64 1, i64 0) to i64), i64 ptrtoint (ptr @ends to i64)) to i32)], align 4
";
    let object = lab.cc("x86_64-apple-macos11", "tables.ll", ir, &["-Wno-override-module"]);
    let relocations = objdump(&["-r"], &object);
    assert!(relocations.contains("__literal8"), "the input lacks the section relocation:\n{relocations}");
    let path = lab.link_ok("x86_64", "out.dylib", &[&object], &["-dylib", "-undefined", "dynamic_lookup"]);
    let image = Image::read(&path);
    let (starts, ends) = (image.value("_starts"), image.value("_ends"));
    // Entry `index` of a table holds its target minus the table's address.
    let target = |table: u64, index: u64| table.wrapping_add_signed(i64::from(image.u32(table + 4 * index) as i32));
    for (index, length) in [1, 8, 1].into_iter().enumerate() {
        let index = index as u64;
        assert_eq!(target(ends, index) - target(starts, index), length, "literal {index}: end minus start");
    }
    assert_eq!(image.bytes(target(starts, 1), 8), [1, 2, 3, 4, 5, 6, 7, 8], "the 8-byte literal");
}

/// LLD #161645: libtool, gcc and cctools run ld64 with `-r`,
/// `-keep_private_externs` and `-no_compact_unwind`, and cctools' strip
/// without `-arch`, which ld64 then takes from the first object.
#[test]
#[ignore = "Bald shares LLD #161645: a link without -arch fails with \"must specify -arch\" instead of using the objects' architecture"]
fn lld_161645_relocatable_link_without_arch_uses_the_object_architecture() {
    let Some(lab) = Lab::new() else { return };
    let object = lab.cc(
        "arm64-apple-macos11",
        "a.c",
        "__attribute__((visibility(\"hidden\"))) int f(void) { return 1; }\n",
        &[],
    );
    let out = lab.run(&[
        "-r".as_ref(),
        "-keep_private_externs".as_ref(),
        "-no_compact_unwind".as_ref(),
        object.as_os_str(),
        "-o".as_ref(),
        lab.path("r.o").as_os_str(),
    ]);
    assert_success(&out, "ld64.lld -r without -arch");
    let data = std::fs::read(lab.path("r.o")).unwrap();
    assert_eq!(Le::get_at::<u32>(&data, 4), 0x0100_000c, "the output is not arm64");
    assert_eq!(Le::get_at::<u32>(&data, 12), 1, "the output is not MH_OBJECT");
}

/// LLD #193646: a multi-document libSystem.tbd re-exports
/// `/usr/lib/system/libsystem_kernel.dylib`, which a sibling document in the
/// same file defines. ld64.lld resolves the install name to a file in the
/// SDK on disk instead; ld64 uses the sibling document.
#[test]
#[ignore = "Bald shares LLD #193646: a re-exported install name resolves to the -syslibroot file before the sibling .tbd document"]
fn lld_193646_tbd_sibling_document_wins_over_the_sdk_file() {
    let Some(lab) = Lab::new() else { return };
    let kernel = |symbol: &str, version: &str| {
        format!(
            "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\n\
             install-name: '/usr/lib/system/libsystem_kernel.dylib'\ncurrent-version: {version}\n\
             parent-umbrella:\n  - targets: [ arm64-macos ]\n    umbrella: System\n\
             exports:\n  - targets: [ arm64-macos ]\n    symbols: [ {symbol} ]\n"
        )
    };
    let system = format!(
        "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\ninstall-name: '/usr/lib/libSystem.B.dylib'\n\
         current-version: 1311\nreexported-libraries:\n  - targets: [ arm64-macos ]\n\
         \x20   libraries: [ '/usr/lib/system/libsystem_kernel.dylib' ]\n\
         exports:\n  - targets: [ arm64-macos ]\n    symbols: [ dyld_stub_binder ]\n{}...\n",
        kernel("_sibling_only", "1")
    );
    let stub = lab.write("libSystem.tbd", system);
    lab.write("sdk/usr/lib/system/libsystem_kernel.tbd", format!("{}...\n", kernel("_disk_only", "99")));
    std::fs::create_dir_all(lab.path("empty")).unwrap();
    let main = lab.cc(
        "arm64-apple-macos11",
        "main.c",
        "int sibling_only(void);\nint main(void) { return sibling_only(); }\n",
        &[],
    );
    // With nothing on disk the sibling document is used.
    lab.link_ok("arm64", "control.out", &[&main, &stub], &["-syslibroot", "empty"]);
    let path = lab.link_ok("arm64", "a.out", &[&main, &stub], &["-syslibroot", "sdk"]);
    let binds = objdump(&["--bind", "--lazy-bind"], &path);
    assert!(binds.contains("_sibling_only"), "no binding of _sibling_only:\n{binds}");
}

/// LLD #216154: an object with an empty `__text` whose one symbol is the
/// local `ltmp0` lands on the address of the next object's function, and
/// ld64.lld adds an `__unwind_info` entry with encoding 0 there, which
/// shadows the function's real entry.
#[test]
fn lld_216154_empty_text_section_adds_no_unwind_entry() {
    let Some(lab) = Lab::new() else { return };
    let empty = lab.asm(
        "arm64-apple-macos",
        "empty",
        ".section __TEXT,__text,regular,pure_instructions\nltmp0:\n\
         .section __TEXT,__cstring,cstring_literals\nl_.str:\n  .asciz \"data only\"\n.subsections_via_symbols\n",
    );
    let func = lab.asm(
        "arm64-apple-macos",
        "func",
        ".section __TEXT,__text,regular,pure_instructions\n.globl _foo\n_foo:\n    ret\nLfunc_end0:\n\
         .section __TEXT,__gcc_except_tab\nLexception0:\n    .byte 0xff\n\
         .section __LD,__compact_unwind,regular,debug\n    .quad _foo\n    .long Lfunc_end0-_foo\n\
         \x20   .long 0x04000000\n    .quad ___gxx_personality_v0\n    .quad Lexception0\n.subsections_via_symbols\n",
    );
    let path = lab.link_ok("arm64", "out.dylib", &[&empty, &func], &["-dylib", "-undefined", "dynamic_lookup"]);
    let foo = Image::read(&path).value("_foo");
    let entries = unwind_entries(&path);
    let at_foo: Vec<_> = entries.iter().filter(|(offset, _)| *offset == foo).collect();
    assert_eq!(at_foo.len(), 1, "_foo at {foo:#x} has entries {entries:x?}");
    assert_ne!(at_foo[0].1, 0, "_foo's entry has encoding 0: {entries:x?}");
}

/// LLD #225513: under ThinLTO, ld64.lld drops the export `_example` when
/// `__example` (C `_example`) is also defined; both must be exported.
#[test]
fn lld_225513_thinlto_keeps_names_differing_by_an_underscore() {
    let Some(lab) = Lab::new() else { return };
    let object = lab.cc(
        "arm64-apple-macos11",
        "repro.c",
        "int example(void) { return 1; }\nint _example(void) { return 2; }\n",
        &["-flto=thin", "-O1"],
    );
    let path = lab.link_ok("arm64", "out.dylib", &[&object], &["-dylib"]);
    let exports = objdump(&["--exports-trie"], &path);
    for name in ["_example", "__example"] {
        assert!(exports.lines().any(|l| l.split_whitespace().last() == Some(name)), "{name} not exported:\n{exports}");
    }
}

/// LLD #237430: with `--icf=safe_thunks`, `_b` (identical to the
/// address-significant `_a`) becomes a thunk, and `b _b+4` then lands four
/// bytes into the thunk instead of on `_b`'s `ret`.
#[test]
fn lld_237430_safe_thunks_branch_with_addend_reaches_the_original_body() {
    let Some(lab) = Lab::new() else { return };
    let object = lab.asm(
        "arm64-apple-macos",
        "icf",
        ".text\n.globl _a, _b, _caller\n_a:\n  nop\n  ret\n\n_b:\n  nop\n  ret\n\n_caller:\n  b _b+4\n\n\
         .addrsig\n.addrsig_sym _a\n.addrsig_sym _b\n\n.subsections_via_symbols\n",
    );
    let path = lab.link_ok("arm64", "out.dylib", &[&object], &["-dylib", "--icf=safe_thunks"]);
    let image = Image::read(&path);
    let caller = image.value("_caller");
    let branch = image.u32(caller);
    assert_eq!(branch >> 26, 0b000101, "_caller does not start with b: {branch:#x}");
    let offset = (((branch & 0x03ff_ffff) << 6) as i32 >> 6) as i64 * 4;
    let target = (caller as i64 + offset) as u64;
    assert_eq!(image.u32(target), 0xd65f_03c0, "b _b+4 does not land on a ret (at {target:#x})");
    // The ret it reaches belongs to a body that is _a's or _b's, not a thunk.
    let bodies = [image.value("_a") + 4, image.value("_b") + 4];
    assert!(bodies.contains(&target), "b _b+4 lands at {target:#x}, not in a function body ({bodies:x?})");
}

/// LLD #237789: in an LTO link ld64.lld drops the `__eh_frame` FDEs of
/// global functions of the LTO object: `throw_le` and `throw_oor` (cold,
/// frameless, noreturn) end up with compact encoding 0 and no FDE, so
/// exceptions thrown through them terminate.
#[test]
fn lld_237789_lto_keeps_the_fdes_of_global_functions() {
    let Some(lab) = Lab::new() else { return };
    if !have_clangxx() {
        eprintln!("skipping: clang++ is missing");
        return;
    }
    let flags = ["-O3", "-flto=thin", "-fomit-frame-pointer", "-std=c++20"];
    let throwers = lab.cc(
        "arm64-apple-macos13",
        "a.cpp",
        "struct E1 { int v; };\nstruct E2 { const char *m; };\n\
         [[noreturn, gnu::cold, clang::minsize]] __attribute__((noinline)) void throw_le() { throw E1{1}; }\n\
         [[noreturn, gnu::cold, clang::minsize]] __attribute__((noinline)) void throw_oor(char const *m) { throw E2{m}; }\n",
        &flags,
    );
    let main = lab.cc(
        "arm64-apple-macos13",
        "b.cpp",
        "struct E1 { int v; };\nstruct E2 { const char *m; };\nextern \"C\" int puts(const char *);\n\
         [[noreturn]] void throw_le();\n[[noreturn]] void throw_oor(char const *);\n\
         __attribute__((noinline)) int f(int x) { if (x > 3) throw_le(); if (x > 2) throw_oor(\"y\"); return x; }\n\
         int main(int argc, char **) {\n  try { f(argc + 3); } catch (E1 const &) { puts(\"caught le\"); }\n\
         \x20 try { f(argc + 1); } catch (E2 const &) { puts(\"caught oor\"); }\n}\n",
        &flags,
    );
    lab.system_stub(", _puts");
    lab.write(
        "libc++.tbd",
        "--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos ]\ninstall-name: '/usr/lib/libc++.1.dylib'\n\
         exports:\n  - targets: [ arm64-macos ]\n    symbols: [ ___cxa_allocate_exception, ___cxa_throw, \
         ___cxa_begin_catch, ___cxa_end_catch, ___gxx_personality_v0, __ZTVN10__cxxabiv117__class_type_infoE, \
         __Unwind_Resume, ___cxa_free_exception ]\n...\n",
    );
    let path = lab.link_ok("arm64", "t", &[&throwers, &main], &["-L.", "-lSystem", "-lc++"]);
    let image = Image::read(&path);
    let entries = unwind_entries(&path);
    let frames = llvm_tool("llvm-objdump").arg("--dwarf=frames").arg(&path).output().unwrap();
    assert_success(&frames, "llvm-objdump --dwarf=frames");
    let frames = String::from_utf8_lossy(&frames.stdout);
    let fde_starts: Vec<u64> = frames
        .lines()
        .filter(|l| l.contains(" FDE "))
        .filter_map(|l| u64::from_str_radix(l.split("pc=").nth(1)?.split("...").next()?, 16).ok())
        .collect();
    for name in ["__Z8throw_lev", "__Z9throw_oorPKc"] {
        let address = image.value(name);
        let offset = address - image.segment("__TEXT").unwrap().vmaddr;
        let encoding = entries.iter().find(|(o, _)| *o == offset).map(|(_, e)| *e);
        assert!(encoding.is_some_and(|e| e != 0), "{name}: compact encoding {encoding:x?} in {entries:x?}");
        // A DWARF-mode encoding (arm64 mode 3) needs the function's FDE.
        if encoding.unwrap() & 0x0f00_0000 == 0x0300_0000 {
            assert!(fde_starts.contains(&address), "{name} at {address:#x} has no FDE:\n{frames}");
        }
    }
}
