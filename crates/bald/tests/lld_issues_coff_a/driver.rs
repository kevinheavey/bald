use crate::{asm, asm_for, console, ready, stderr_of};
use bald_test_support_pe::pe::{bald_as_lld_link, has, header_field, hex, readobj, run};
use std::process::Command;

const MAIN: &str = ".text\n.globl mainCRTStartup\nmainCRTStartup: movl $42, %eax\n ret\n";

/// LLD #35687: `/CLRTHREADATTRIBUTE:STA` was taken for an input file name;
/// link.exe accepts the option (it only matters for CLR images).
#[test]
#[ignore = "Bald shares LLD #35687: /CLRTHREADATTRIBUTE is rejected as an unknown option"]
fn lld_35687_clrthreadattribute_is_accepted() {
    let Some(t) = ready() else { return };
    let main = asm(&t, "main", MAIN);
    let output = console(&t, &t.path("clr.exe")).arg("/CLRTHREADATTRIBUTE:STA").arg(&main).output().unwrap();
    assert!(output.status.success(), "{}", stderr_of(&output));
}

/// LLD #35850: an input named without an extension gets `.obj` appended only
/// when it has no directory part; link.exe also finds `.\main` and
/// `sub\main` as `main.obj`.
#[test]
#[ignore = "Bald shares LLD #35850: ./main is not resolved to ./main.obj (only bare and some relative names are)"]
fn lld_35850_extensionless_inputs_with_a_path_get_obj() {
    let Some(t) = ready() else { return };
    let object = asm(&t, "main", MAIN);
    std::fs::create_dir_all(t.path("sub")).unwrap();
    std::fs::copy(&object, t.path("sub/mainx.obj")).unwrap();
    std::fs::copy(&object, t.path("mainx.obj")).unwrap();
    for input in ["mainx", "./mainx", "sub/mainx", "./sub/mainx"] {
        let output = console(&t, &t.path("ext.exe")).arg(input).current_dir(t.dir.path()).output().unwrap();
        assert!(output.status.success(), "{input}: {}", stderr_of(&output));
    }
}

/// LLD #35851: quotes around directories in the `LIB` environment variable
/// (as Visual Studio's environment scripts may write them) are not stripped,
/// so libraries in those directories are not found.
#[test]
#[ignore = "Bald shares LLD #35851: quoted LIB entries are not unquoted, so the library is not found"]
fn lld_35851_quoted_lib_environment_directories() {
    let Some(t) = ready() else { return };
    let foo = asm(&t, "foo", ".text\n.globl foo\nfoo: movl $42, %eax\n ret\n");
    std::fs::create_dir_all(t.path("libdir")).unwrap();
    run(Command::new("llvm-lib").arg(format!("/out:{}", t.path("libdir/foolib.lib").display())).arg(&foo));
    let main = asm(&t, "m", ".text\n.globl mainCRTStartup\nmainCRTStartup: jmp foo\n");
    let libdir = t.path("libdir");
    let missing = t.path("missing");
    for value in [format!("\"{}\"", libdir.display()), format!("\"{}\";\"{}\"", missing.display(), libdir.display())] {
        let output = console(&t, &t.path("q.exe")).env("LIB", &value).arg(&main).arg("foolib.lib").output().unwrap();
        assert!(output.status.success(), "LIB={value}: {}", stderr_of(&output));
    }
}

/// LLD #37507: `-RELEASE` drew an "unknown argument" warning; it is a
/// link.exe option that sets the PE checksum.
#[test]
fn lld_37507_release_option_is_accepted_and_sets_the_checksum() {
    let Some(t) = ready() else { return };
    let main = asm(&t, "main", MAIN);
    for spelling in ["-RELEASE", "/release"] {
        let image = t.path("release.exe");
        let output = console(&t, &image).arg(spelling).arg(&main).output().unwrap();
        assert!(output.status.success(), "{}", stderr_of(&output));
        assert!(!stderr_of(&output).to_lowercase().contains("unknown"), "{spelling}: {}", stderr_of(&output));
        assert_ne!(hex(&header_field(&image, "CheckSum")), 0, "{spelling}");
    }
}

/// LLD #48151: module-definition keywords link.exe ignores (with LNK4017),
/// such as `NAME x WINDOWAPI`, `DESCRIPTION` and `STACKSIZE`, are fatal
/// "unknown directive" errors.
#[test]
#[ignore = "Bald shares LLD #48151: reserved .def keywords (WINDOWAPI, DESCRIPTION) are fatal errors"]
fn lld_48151_reserved_def_keywords_are_not_fatal() {
    let Some(t) = ready() else { return };
    let main = asm(&t, "main", MAIN);
    let def = t.path("handyftp.def");
    std::fs::write(&def, "NAME HANDYFTP WINDOWAPI\n\nDESCRIPTION 'Handy FTP'\n\nSTACKSIZE 128000\n").unwrap();
    let output = console(&t, &t.path("h.exe")).arg(format!("/def:{}", def.display())).arg(&main).output().unwrap();
    assert!(output.status.success(), "{}", stderr_of(&output));
}

/// LLD #43865: a forwarder export in a .def file ignored its ordinal, NONAME
/// and PRIVATE: `Sleep=kernel32.Sleep @123 NONAME PRIVATE` must export
/// ordinal 123 without a name and leave Sleep out of the import library.
#[test]
fn lld_43865_def_forwarder_keeps_ordinal_noname_private() {
    let Some(t) = ready() else { return };
    let object = asm(&t, "fw", ".text\n.globl other\nother: ret\n");
    let def = t.path("fw.def");
    std::fs::write(&def, "EXPORTS\n  Sleep=kernel32.Sleep @123 NONAME PRIVATE\n  other\n").unwrap();
    let dll = t.path("fw.dll");
    let implib = t.path("fw.lib");
    run(bald_as_lld_link(t.dir.path())
        .args(["/dll", "/noentry", "/nodefaultlib"])
        .arg(format!("/out:{}", dll.display()))
        .arg(format!("/implib:{}", implib.display()))
        .arg(format!("/def:{}", def.display()))
        .arg(&object));
    let exports = readobj(&["--coff-exports"], &dll);
    let forwarder = exports
        .split("Export {")
        .find(|block| block.contains("ForwardedTo: kernel32.Sleep"))
        .unwrap_or_else(|| panic!("no forwarder: {exports}"));
    assert!(forwarder.contains("Ordinal: 123"), "{forwarder}");
    assert!(!forwarder.contains("Name: Sleep"), "NONAME forwarder has a name: {forwarder}");
    if has("llvm-nm") {
        let symbols = run(Command::new("llvm-nm").arg(&implib));
        assert!(!symbols.contains("Sleep"), "PRIVATE forwarder in the import library: {symbols}");
    }
}

/// LLD #32631: a .def file's `EXPORTS foo` did not find the i386 fastcall
/// definition `@foo@8`, as link.exe does.
#[test]
fn lld_32631_def_export_finds_fastcall_definition() {
    let Some(t) = ready() else { return };
    let object = asm_for(&t, "i686-windows-msvc", "fc", ".text\n.globl @foo@8\n@foo@8: movl $42, %eax\n ret $8\n");
    let def = t.path("fc.def");
    std::fs::write(&def, "EXPORTS\n  foo\n").unwrap();
    let dll = t.path("fc.dll");
    run(bald_as_lld_link(t.dir.path())
        .args(["/dll", "/machine:x86", "/noentry", "/nodefaultlib", "/safeseh:no"])
        .arg(format!("/def:{}", def.display()))
        .arg(format!("/out:{}", dll.display()))
        .arg(&object));
    let exports = readobj(&["--coff-exports"], &dll);
    assert!(exports.contains("Name: foo"), "{exports}");
    let text = header_field(&dll, "BaseOfCode");
    assert!(exports.contains(&format!("RVA: {text}")), "export does not point at @foo@8: {exports}");
}
