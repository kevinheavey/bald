use crate::{asm, console, first_rip_load_value, ready, stderr_of, wine_exit};
use bald_test_support_pe::pe::{assert_runs_42, bald_as_lld_link, has, readobj, run};
use std::process::Command;

/// LLD #31950: `lld-link foo1.lib main.obj foo2.obj`, with `foo` in both the
/// library member and foo2.obj, reports a duplicate symbol. link.exe reads
/// every object before any library, so foo2.obj's `foo` wins and the
/// library member is never loaded.
#[test]
#[ignore = "Deliberate choice (LLD #31950): lld-link mode loads the earlier library's member, as lld-link does, and reports the duplicate"]
fn lld_31950_object_definition_beats_earlier_library() {
    let Some(t) = ready() else { return };
    let foo1 = asm(&t, "foo1", ".text\n.globl foo\nfoo: movl $1, %eax\n ret\n");
    let foo2 = asm(&t, "foo2", ".text\n.globl foo\nfoo: movl $42, %eax\n ret\n");
    let main = asm(&t, "main", ".text\n.globl mainCRTStartup\nmainCRTStartup: jmp foo\n");
    let library = t.llvm_lib("foo1.lib", &[&foo1]);
    let image = t.path("dup.exe");
    let output = console(&t, &image).arg(&library).arg(&main).arg(&foo2).output().unwrap();
    assert!(output.status.success(), "{}", stderr_of(&output));
    assert_runs_42(&image);
}

/// LLD #33600: with /debug, two libraries whose members have the same path
/// made the PDB writer fail. Both members must become PDB modules.
#[test]
fn lld_33600_same_member_path_in_two_libraries_with_pdb() {
    let Some(t) = ready() else { return };
    let source = t.path("x.c");
    let object = t.path("x.obj");
    let compile = |text: &str| {
        std::fs::write(&source, text).unwrap();
        run(Command::new("clang")
            .args(["--target=x86_64-pc-windows-msvc", "-g", "-gcodeview", "-c"])
            .arg(&source)
            .arg("-o")
            .arg(&object)
            .current_dir(t.dir.path()));
    };
    compile("int one(void) { return 1; }\n");
    let first = t.llvm_lib("a.lib", &[&object]);
    compile("int two(void) { return 41; }\n");
    let second = t.llvm_lib("b.lib", &[&object]);
    std::fs::remove_file(&object).unwrap();
    let main = t.cc_flags(
        "x86_64-pc-windows-msvc",
        "mm.c",
        "int one(void); int two(void);\nint mainCRTStartup(void) { return one() + two(); }\n",
        &["-g", "-gcodeview"],
    );
    let image = t.path("pd.exe");
    let pdb = t.path("pd.pdb");
    let output = console(&t, &image)
        .arg("/debug")
        .arg(format!("/pdb:{}", pdb.display()))
        .args([&main, &first, &second])
        .output()
        .unwrap();
    assert!(output.status.success(), "{}", stderr_of(&output));
    assert!(pdb.exists());
    if has("llvm-pdbutil") {
        let modules = run(Command::new("llvm-pdbutil").args(["dump", "-modules"]).arg(&pdb));
        let count =
            modules.lines().filter(|line| line.trim_start().starts_with("Mod ") && line.contains("x.obj`")).count();
        assert_eq!(count, 2, "{modules}");
    }
    assert_runs_42(&image);
}

/// LLD #37596: an import thunk from an import library replaced by a later
/// object definition of the same symbol left a corrupt thunk that crashed
/// the import table writer. The link must either fail with a duplicate
/// symbol diagnostic or produce a working image.
#[test]
fn lld_37596_object_definition_after_import_thunk_does_not_crash() {
    let Some(t) = ready() else { return };
    let Some(imports) = t.import_lib("ff", &["foo"]) else {
        eprintln!("skipping: llvm-dlltool unavailable");
        return;
    };
    let main = asm(&t, "mt", ".text\n.globl mainCRTStartup\nmainCRTStartup: call foo\n call bar\n ret\n");
    let definer = asm(&t, "fb", ".text\n.globl foo\n.globl bar\nfoo: movl $42, %eax\n ret\nbar: ret\n");
    let archive = t.llvm_lib("fb.lib", &[&definer]);
    for (case, last) in [("object", &definer), ("archive", &archive)] {
        let image = t.path(&format!("{case}.exe"));
        let output = console(&t, &image).arg(&main).arg(&imports).arg(last).output().unwrap();
        let error = stderr_of(&output);
        assert!(!error.contains("panicked") && output.status.code().is_some(), "{case}: {error}");
        if output.status.success() {
            readobj(&["--coff-imports"], &image);
            assert_runs_42(&image);
        } else {
            assert!(error.contains("duplicate") && error.contains("foo"), "{case}: {error}");
        }
    }
}

/// LLD #36679: on x86-64 an undefined weak function resolved to a non-zero
/// address (image base + 2 GiB) instead of 0, so `if (foo)` was taken.
#[test]
fn lld_36679_undefined_weak_function_is_null_on_x64() {
    let Some(t) = ready() else { return };
    let object = t.cc_flags(
        "x86_64-pc-windows-msvc",
        "noop.c",
        "void foo(void) __attribute__((weak));\nint mainCRTStartup(void) { if (foo) return 2; return 1; }\n",
        &["-O0"],
    );
    let image = t.path("noop.exe");
    let output = console(&t, &image).arg(&object).output().unwrap();
    assert!(output.status.success(), "{}", stderr_of(&output));
    assert_eq!(first_rip_load_value(&image), 0);
    if let Some(code) = wine_exit(&image) {
        assert_eq!(code, 1);
    }
}

/// LLD #38324: an unresolved `extern_weak` function in LLVM IR, compared to
/// null in a DLL, ended up as image base + 0x80000000 instead of 0.
#[test]
fn lld_38324_unresolved_extern_weak_is_null_in_dll() {
    let Some(t) = ready() else { return };
    let ir = t.path("t.ll");
    std::fs::write(
        &ir,
        "target triple = \"x86_64-pc-windows-msvc\"\n\
         declare extern_weak i8 @__elements_dll_main(ptr, i32, ptr)\n\
         define i8 @_DllMainCRTStartup(ptr %0, i32 %1, ptr %2) {\n\
         entry:\n  %slot = alloca ptr\n  store ptr @__elements_dll_main, ptr %slot\n\
           %a = load ptr, ptr %slot\n  %b = icmp eq ptr %a, null\n  br i1 %b, label %null, label %call\n\
         null:\n  ret i8 1\n\
         call:\n  %c = call i8 %a(ptr null, i32 0, ptr null)\n  ret i8 %c\n}\n",
    )
    .unwrap();
    let object = t.path("t.obj");
    run(Command::new("clang").args(["--target=x86_64-pc-windows-msvc", "-O0", "-c"]).arg(&ir).arg("-o").arg(&object));
    let dll = t.path("t.dll");
    let output = bald_as_lld_link(t.dir.path())
        .args(["/dll", "/nodefaultlib"])
        .arg(format!("/out:{}", dll.display()))
        .arg(&object)
        .output()
        .unwrap();
    assert!(output.status.success(), "{}", stderr_of(&output));
    assert_eq!(first_rip_load_value(&dll), 0);
}

/// LLD #41971: an i686 LTO link of two static libraries (a 17-byte constant
/// copy loop and a user `memcpy`) crashed lld-link.
#[test]
fn lld_41971_i686_lto_with_user_memcpy_links() {
    let Some(t) = ready() else { return };
    let flags = ["-Oz", "-flto"];
    let main = t.cc_flags(
        "i686-unknown-windows",
        "main.c",
        "void TlsDriverEntryPoint() {\n  unsigned char *ret = 0;\n\
         const unsigned char ext[17] = {0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1};\n\
         int length = 17;\n  const char *Source = (void *)ext;\n\
         while (length--) { *(ret++) = *(Source++); }\n}\n",
        &flags,
    );
    let memcpy = t.cc_flags(
        "i686-unknown-windows",
        "memcpy.c",
        "typedef unsigned int size_t;\nvoid *memcpy(void *dest, const void *src, size_t n) { return 0; }\n",
        &flags,
    );
    let main_lib = t.llvm_lib("main.lib", &[&main]);
    let memcpy_lib = t.llvm_lib("memcpy.lib", &[&memcpy]);
    let dll = t.path("f.dll");
    let output = bald_as_lld_link(t.dir.path())
        .args(["/MACHINE:X86", "/DLL", "/ENTRY:TlsDriverEntryPoint"])
        .arg(format!("/OUT:{}", dll.display()))
        .args([&main_lib, &memcpy_lib])
        .output()
        .unwrap();
    assert!(output.status.success(), "{}", stderr_of(&output));
    assert!(readobj(&["--file-headers"], &dll).contains("IMAGE_FILE_DLL"));
}

/// LLD #44670: an i686-windows-gnu LTO link of code built with
/// `-fno-exceptions` still produced a `.eh_frame` section.
#[test]
fn lld_44670_lto_without_exceptions_has_no_eh_frame() {
    let Some(t) = ready() else { return };
    let object = t.cc_flags(
        "i686-unknown-windows-gnu",
        "test.c",
        "void entry() {\n}\n",
        &[
            "-g",
            "-fno-builtin",
            "-ffunction-sections",
            "-fdata-sections",
            "-fno-common",
            "-fno-stack-protector",
            "-nostdlib",
            "-nostdlibinc",
            "-Oz",
            "-march=i586",
            "-gcodeview",
            "-fno-exceptions",
            "-flto",
        ],
    );
    let dll = t.path("test.dll");
    let output = bald_as_lld_link(t.dir.path())
        .args(["/NOLOGO", "/NODEFAULTLIB", "/OPT:REF", "/Machine:X86", "/DLL", "/ENTRY:entry"])
        .args(["/SUBSYSTEM:EFI_BOOT_SERVICE_DRIVER", "/BASE:0", "/DEBUG", "/SAFESEH:NO"])
        .arg(format!("/OUT:{}", dll.display()))
        .arg(&object)
        .output()
        .unwrap();
    assert!(output.status.success(), "{}", stderr_of(&output));
    let sections = readobj(&["--sections"], &dll);
    assert!(!sections.contains(".eh_frame"), "{sections}");
}
