//! Ports of the Windows linker cases in Zig's test/link/windows.zig.
//! The upstream revision and coverage are recorded in README.md.
//! Copyright (c) Zig contributors. See LICENSE.zig in this directory.

mod objects;

use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_pe::pe::{
    P, bald, bald_msvc, export_rva, has, hex, output_with_timeout, pe_command, pe_data_directory, pe_section,
    read_at_rva, readobj, run, run_err, stderr, tools,
};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

const GNU: &str = "x86_64-w64-windows-gnu";
const MSVC: &str = "x86_64-pc-windows-msvc";

fn link(target: &str, entry: &str, image: &Path) -> Command {
    if target == GNU {
        let mut command = bald(entry, image);
        command.args(["-m", "i386pep"]);
        command
    } else {
        bald_msvc(entry, image)
    }
}

fn assert_exit(image: &Path, expected: i32) {
    let Some(mut command) = pe_command(image) else {
        eprintln!("skipping: PE runner unavailable for {}", image.display());
        return;
    };
    let (output, timed_out) =
        output_with_timeout(command.current_dir(image.parent().unwrap()), Duration::from_secs(60));
    assert!(!timed_out, "{} timed out", image.display());
    assert_eq!(output.status.code(), Some(expected), "{}: {}", image.display(), stderr(&output));
}

#[test]
fn abs_symbol() {
    if !tools() {
        eprintln!("skipping: clang and llvm-readobj required");
        return;
    }
    for target in [GNU, MSVC] {
        let t = P::new();
        let absolute = t.assemble("abs", target, ".globl foo\n.set foo, 0xcafecafe\n");
        let copy = t.assemble("abs_reloc", target, ".data\n.globl foo_copy\nfoo_copy:\n.long foo\n");
        let relocations = readobj(&["--relocations", "--symbols"], &copy);
        let data = relocations.split_once("Section (2) .data {").unwrap().1.split_once('}').unwrap().0;
        assert_eq!(data.lines().filter(|line| !line.trim().is_empty()).count(), 1, "{data}");
        assert!(data.contains("0x0 IMAGE_REL_AMD64_ADDR32 foo ("), "{data}");
        let foo =
            relocations.split("  Symbol {").find(|entry| entry.lines().any(|line| line.trim() == "Name: foo")).unwrap();
        assert!(foo.contains("Section: IMAGE_SYM_UNDEFINED (0)"), "{foo}");

        let main = t.cc_target(
            target,
            "copy.c",
            "extern unsigned foo_copy; int entry(void) { return foo_copy != 0xcafecafe; }",
        );
        let image = t.path("copy.exe");
        run(link(target, "entry", &image).args([&main, &copy, &absolute]));
        let (data_rva, data) = pe_section(&image, b".data");
        assert_eq!(data[..4], 0xcafe_cafeu32.to_le_bytes());
        let base_relocations = readobj(&["--coff-basereloc"], &image);
        assert!(
            !base_relocations
                .lines()
                .filter_map(|line| line.trim().strip_prefix("Address: "))
                .map(hex)
                .any(|rva| rva == data_rva),
            "the copied constant has a base relocation:\n{base_relocations}"
        );
        assert_exit(&image, 0);

        // Use a direct load so both ABIs emit REL32 against foo itself.
        let main = t.assemble("bad", target, ".text\n.globl entry\nentry:\n movl foo(%rip), %eax\n ret\n");
        let relocations = readobj(&["--relocations"], &main);
        assert!(relocations.contains("IMAGE_REL_AMD64_REL32 foo ("), "{relocations}");
        // Place the image high enough that the REL32 load of the absolute value cannot fit.
        let failed = t.path("bad.exe");
        let mut command = link(target, "entry", &failed);
        let diagnostic = if target == GNU {
            command.arg("--image-base=0x200000000");
            "IMAGE_REL_AMD64_REL32 against symbol `foo' defined in *ABS*"
        } else {
            command.arg("/base:0x200000000");
            "absolute AMD64 REL32 relocation value"
        };
        let error = run_err(command.args([&main, &absolute]));
        assert!(error.contains(diagnostic), "{error}");
        assert!(!failed.exists());
    }
}

fn build_dll(t: &P, target: &str, name: &str, object: &Path, exports: &str) -> (PathBuf, PathBuf) {
    let dll = t.path(&format!("{name}.dll"));
    let library = t.path(&format!("{name}.lib"));
    let definition = t.path(&format!("{name}.def"));
    std::fs::write(&definition, format!("EXPORTS\n{exports}")).unwrap();
    if target == GNU {
        run(bald("dll_entry", &dll)
            .args(["-m", "i386pep", "--shared", "--no-insert-timestamp"])
            .arg(format!("--out-implib={}", library.display()))
            .args([object, &definition]));
    } else {
        run(bald_msvc("dll_entry", &dll)
            .arg("/dll")
            .arg(format!("/implib:{}", library.display()))
            .arg(format!("/def:{}", definition.display()))
            .arg(object));
    }
    (dll, library)
}

fn assert_import_library(library: &Path, target: &str, kind: &str, names: &[&str]) {
    let dump = run(Command::new("llvm-nm").arg("--print-armap").arg(library));
    let mut index: Vec<_> = dump
        .lines()
        .filter_map(|line| line.split_once(" in ").map(|(name, _)| name))
        .filter(|name| name.contains("foo"))
        .collect();
    index.sort_unstable();
    let mut expected: Vec<_> = names.iter().map(|name| format!("__imp_{name}")).collect();
    if kind == "code" {
        expected.extend(names.iter().map(ToString::to_string));
    } else if target == GNU {
        // GNU data imports also publish the name slot used by auto-import.
        expected.extend(names.iter().map(|name| format!("__nm_{name}")));
    }
    expected.sort_unstable();
    assert_eq!(index, expected, "{dump}");

    if target == MSVC {
        let dump = readobj(&[], library);
        let members: Vec<_> =
            dump.split("File: ").skip(1).filter(|member| member.contains("Format: COFF-import-file")).collect();
        assert_eq!(members.len(), names.len(), "{dump}");
        let dll = library.with_extension("dll");
        for (member, name) in members.into_iter().zip(names) {
            assert_eq!(member.lines().next().unwrap(), dll.file_name().unwrap().to_str().unwrap());
            for field in [
                "Format: COFF-import-file-x86-64",
                &format!("Type: {kind}"),
                "Name type: name",
                &format!("Export name: {name}"),
            ] {
                assert!(member.lines().any(|line| line == field), "{member}");
            }
            let symbols: Vec<_> = member.lines().filter_map(|line| line.strip_prefix("Symbol: ")).collect();
            let mut expected = vec![format!("__imp_{name}")];
            if kind == "code" {
                expected.push((*name).to_owned());
            }
            assert_eq!(symbols, expected, "{member}");
        }
    }
}

fn assert_names(dump: &str, field: &str, expected: &[&str]) {
    let mut names: Vec<_> = dump.lines().filter_map(|line| line.trim().strip_prefix(field)).collect();
    names.sort_unstable();
    assert_eq!(names, expected, "{dump}");
}

fn assert_exports(image: &Path, names: &[&str]) {
    let (rva, _) = pe_data_directory(image, 0);
    let directory = read_at_rva(image, u64::from(rva), 40);
    assert_eq!(&directory[..12], &[0; 12]); // flags, timestamp, and version
    assert_eq!(Le::get_at::<u32>(&directory, 16), 1); // ordinal base
    assert_eq!(Le::get_at::<u32>(&directory, 20) as usize, names.len()); // export address count
    assert_eq!(Le::get_at::<u32>(&directory, 24) as usize, names.len()); // named export count
    assert_names(&readobj(&["--coff-exports"], image), "Name: ", names);
}

fn assert_imports(image: &Path, dll: &str, expected: &[&str]) {
    let dump = readobj(&["--coff-imports"], image);
    assert_names(&dump, "Name: ", &[dll]);
    let mut symbols: Vec<_> = dump
        .lines()
        .filter_map(|line| line.trim().strip_prefix("Symbol: "))
        .map(|symbol| symbol.split_once(" (").expect("import name and hint").0)
        .collect();
    symbols.sort_unstable();
    assert_eq!(symbols, expected, "{dump}");
}

#[test]
fn dynamic_lib_code() {
    if !tools() || !has("llvm-nm") {
        eprintln!("skipping: clang, llvm-readobj and llvm-nm required");
        return;
    }
    for target in [GNU, MSVC] {
        let t = P::new();
        let provider = t.cc_target(
            target,
            "provider.c",
            r"
int dll_entry(void) { return 1; }
unsigned long long foo1(void) { return 0x1122334411223344ULL; }
unsigned long long foo2(void) { return 0xaabbccddaabbccddULL; }
",
        );
        let (dll, library) = build_dll(&t, target, "code", &provider, "foo1\nfoo2\n");
        let names = ["foo1", "foo2"];
        assert_exports(&dll, &names);
        assert_import_library(&library, target, "code", &names);

        let main = t.cc_target(
            target,
            "entry.c",
            r"
unsigned long long foo1(void);
__declspec(dllimport) unsigned long long foo2(void);
int entry(void) { return foo1() + foo2() != 0xbbde0021bbde0021ULL; }
",
        );
        let relocations = readobj(&["--relocations"], &main);
        assert!(relocations.contains("IMAGE_REL_AMD64_REL32 foo1 ("), "{relocations}");
        assert!(relocations.contains("IMAGE_REL_AMD64_REL32 __imp_foo2 ("), "{relocations}");
        let image = t.path("code.exe");
        run(link(target, "entry", &image).args([&main, &library]));
        assert_imports(&image, "code.dll", &names);
        assert_exit(&image, 0);
    }
}

#[test]
fn dynamic_lib_data() {
    if !tools() || !has("llvm-nm") {
        eprintln!("skipping: clang, llvm-readobj and llvm-nm required");
        return;
    }
    for target in [GNU, MSVC] {
        let t = P::new();
        let provider = t.assemble(
            "provider",
            target,
            r"
.text
.globl dll_entry
dll_entry:
    mov $1, %eax
    ret
.data
.p2align 3
.globl foo_array, foo_strong, foo_strong_alias
foo_strong:
foo_strong_alias:
    .quad 0x1122334411223344
foo_array:
    .short 0xffff, 0xabcd
",
        );
        let (dll, library) =
            build_dll(&t, target, "data", &provider, "foo_array DATA\nfoo_strong DATA\nfoo_strong_alias DATA\n");
        let names = ["foo_array", "foo_strong", "foo_strong_alias"];
        assert_exports(&dll, &names);
        assert_import_library(&library, target, "data", &names);
        let strong = export_rva(&dll, "foo_strong");
        assert_eq!(strong, export_rva(&dll, "foo_strong_alias"));
        assert_eq!(read_at_rva(&dll, strong, 8), 0x1122_3344_1122_3344u64.to_le_bytes());
        assert_eq!(read_at_rva(&dll, export_rva(&dll, "foo_array"), 4), [0xff, 0xff, 0xcd, 0xab]);

        let main = t.cc_target(
            target,
            "entry.c",
            r"
__declspec(dllimport) extern unsigned short foo_array[2];
__declspec(dllimport) extern unsigned long long foo_strong, foo_strong_alias;
int entry(void) {
    return foo_array[1] + foo_strong + foo_strong_alias != 0x2244668822451255ULL;
}
",
        );
        let image = t.path("data.exe");
        run(link(target, "entry", &image).args([&main, &library]));
        assert_imports(&image, "data.dll", &names);
        assert_exit(&image, 0);
    }
}
#[test]
fn explicit_extern_lib_name() {
    if !tools() || !has("llvm-ar") {
        eprintln!("skipping: clang, llvm-readobj and llvm-ar required");
        return;
    }
    let t = P::new();
    let provider = |name: &str, value| {
        let object = t.cc_target(
            GNU,
            &format!("{name}.c"),
            &format!("int dll_entry(void) {{ return 1; }} unsigned char foo(void) {{ return {value}; }}"),
        );
        build_dll(&t, GNU, name, &object, "foo\n").0
    };
    let lib1 = provider("lib1", 43);
    let lib2 = provider("lib2", 42);
    let member = t.cc_target(GNU, "lib3.c", "unsigned char foo(void); unsigned char callFoo(void) { return foo(); }");
    let archive = t.llvm_ar("lib3.a", &[&member]);
    let main = t.cc_target(
        GNU,
        "entry.c",
        "unsigned char foo(void), callFoo(void); int entry(void) { return foo() + callFoo(); }",
    );
    for caller in [&main, &member] {
        let dump = readobj(&["--relocations"], caller);
        assert!(dump.contains("IMAGE_REL_AMD64_REL32 foo ("), "{dump}");
    }

    let unqualified = t.path("unqualified.exe");
    run(link(GNU, "entry", &unqualified).args([&main, &lib2, &lib1, &archive]));
    assert_imports(&unqualified, "lib1.dll", &["foo"]);
    assert_exit(&unqualified, 86);

    // A .def IMPORTS binding selects the provider for every reference to
    // foo, including the unqualified call in the extracted archive member.
    let definition = t.path("qualified.def");
    std::fs::write(&definition, "IMPORTS\n foo = lib2.foo\n").unwrap();
    let qualified = t.path("qualified.exe");
    run(link(GNU, "entry", &qualified).args([&main, &lib1, &definition, &archive]));
    assert_imports(&qualified, "lib2.dll", &["foo"]);
    assert_exit(&qualified, 84);
}
