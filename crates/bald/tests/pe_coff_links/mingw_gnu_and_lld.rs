use crate::support::bald_command;
use crate::support::clang_tools;
use crate::support::gnu_ld;
use crate::support::imported_dlls;
use crate::support::text;
use bald_test_support_drivers::write_fixture;
use bald_test_support_pe::pe::P;
use std::path::Path;
use std::process::Command;

/// GNU ld links a program that imports from one DLL named directly on the
/// command line (pe-dll.c's implied import library) and from another through an
/// import library, with a `-T` script whose `.idata` output section lists the
/// `.idata$2`..`.idata$7` groups as GNU's default script does; the image
/// imports from both DLLs.
#[test]
fn gnu_script_idata_holds_a_directly_linked_dll_beside_import_libraries() {
    let Some(t) = clang_tools(&[]).then(P::new) else { return };
    let target = "x86_64-w64-mingw32";
    let lib = t.cc_target(target, "lib.c", "int get(void) { return 2; }\n");
    let lib2 = t.cc_target(target, "lib2.c", "int get2(void) { return 5; }\n");
    let app =
        t.cc_target(target, "app.c", "int get(void);\nint get2(void);\nint start(void) { return get() + get2(); }\n");
    let script = write_fixture(
        t.path("idata.x"),
        "SECTIONS\n{\n  .text __image_base__ + __section_alignment__ : { *(.text) *(.text$*) }\n  \
         .data BLOCK(__section_alignment__) : { *(.data) *(.rdata) *(.rdata$*) }\n  \
         .idata BLOCK(__section_alignment__) :\n  {\n    KEEP (SORT(*)(.idata$2))\n    \
         KEEP (SORT(*)(.idata$3))\n    LONG (0); LONG (0); LONG (0); LONG (0); LONG (0);\n    \
         . = ALIGN(8);\n    KEEP (SORT(*)(.idata$4))\n    __IAT_start__ = .;\n    SORT(*)(.idata$5)\n    \
         __IAT_end__ = .;\n    KEEP (SORT(*)(.idata$6))\n    KEEP (SORT(*)(.idata$7))\n  }\n  \
         .reloc BLOCK(__section_alignment__) : { *(.reloc) }\n}\n",
    );
    for (dll, object, implib) in [("lib.dll", &lib, None), ("lib2.dll", &lib2, Some("lib2.a"))] {
        let mut command = bald_command(&t, "x86_64-w64-mingw32-ld");
        command.args(["-m", "i386pep", "--dll", "-e", "0", "--export-all-symbols", "-o"]).arg(t.path(dll)).arg(object);
        if let Some(implib) = implib {
            command.arg("--out-implib").arg(t.path(implib));
        }
        let output = command.output().unwrap();
        assert!(output.status.success(), "{dll}: {}", text(&output));
    }
    let link = |program: &mut Command, image: &Path| {
        program
            .args(["-m", "i386pep", "-e", "start", "-o"])
            .arg(image)
            .arg(&app)
            .arg(t.path("lib.dll"))
            .arg(t.path("lib2.a"))
            .arg("-T")
            .arg(&script)
            .output()
            .unwrap()
    };
    if gnu_ld().exists() {
        let reference = t.path("ref.exe");
        let output = link(&mut Command::new(gnu_ld()), &reference);
        assert!(output.status.success(), "GNU ld: {}", text(&output));
        assert_eq!(imported_dlls(&reference), ["lib2.dll", "lib.dll"]);
    }
    let image = t.path("bald.exe");
    let output = link(&mut bald_command(&t, "x86_64-w64-mingw32-ld"), &image);
    assert!(output.status.success(), "bald: {}", text(&output));
    let mut dlls = imported_dlls(&image);
    dlls.sort();
    assert_eq!(dlls, ["lib.dll", "lib2.dll"]);
}

/// GNU ld turns a DLL input into an implied import library whose members are
/// named after the DLL its export directory names (`alpha_dll_d000000.o`) and
/// sorts the `.idata$N` groups by those names (`SORT(*)`), so the import
/// descriptors follow the DLL names: with `z/alpha.dll` and `a/zeta.dll`,
/// alpha.dll comes first whichever order or directory the command line uses.
/// The descriptor order is the loader's load order and, for independent DLLs,
/// the order their DllMain and constructors run in.
#[test]
fn gnu_direct_dll_import_descriptors_follow_the_dll_names() {
    let Some(t) = clang_tools(&[]).then(P::new) else { return };
    let target = "x86_64-w64-mingw32";
    let alpha = t.cc_target(target, "alpha.c", "int get(void) { return 2; }\n");
    let zeta = t.cc_target(target, "zeta.c", "int get2(void) { return 5; }\n");
    let app =
        t.cc_target(target, "app.c", "int get(void);\nint get2(void);\nint start(void) { return get() + get2(); }\n");
    for (dir, dll, object) in [("z", "alpha.dll", &alpha), ("a", "zeta.dll", &zeta)] {
        std::fs::create_dir_all(t.path(dir)).unwrap();
        let output = bald_command(&t, "x86_64-w64-mingw32-ld")
            .args(["-m", "i386pep", "--dll", "-e", "0", "--export-all-symbols", "-o"])
            .arg(t.path(dir).join(dll))
            .arg(object)
            .output()
            .unwrap();
        assert!(output.status.success(), "{dll}: {}", text(&output));
    }
    let link = |program: &mut Command, image: &Path| {
        let output = program
            .current_dir(t.dir.path())
            .args(["-m", "i386pep", "-e", "start", "-o"])
            .arg(image)
            .arg(&app)
            .args(["-La", "-Lz", "-lzeta", "-lalpha"])
            .output()
            .unwrap();
        assert!(output.status.success(), "{}", text(&output));
        imported_dlls(image)
    };
    if gnu_ld().exists() {
        assert_eq!(link(&mut Command::new(gnu_ld()), &t.path("ref.exe")), ["alpha.dll", "zeta.dll"], "GNU ld");
    }
    assert_eq!(link(&mut bald_command(&t, "x86_64-w64-mingw32-ld"), &t.path("bald.exe")), ["alpha.dll", "zeta.dll"]);
}

/// GNU ld finds a stdcall or fastcall function by its cdecl name for names
/// the command line forces too, not only for objects' references.
#[test]
fn gnu_forced_symbols_get_the_stdcall_fixup() {
    let Some(t) = clang_tools(&[]).then(P::new) else { return };
    let source = ".text\n.globl _start\n_start: ret\n.globl _sc@8\n_sc@8: ret $8\n.globl @fc@8\n@fc@8: ret\n";
    let object = t.assemble("decorated", "i686-w64-mingw32", &source.replace("@fc@8", "\"@fc@8\""));
    let link = |program: &mut Command, flag: &str| {
        let image = t.path("forced.exe");
        program.args(["-m", "i386pe", "-e", "_start", flag, "-o"]).arg(image).arg(&object).output().unwrap()
    };
    let reference = gnu_ld().with_file_name("i686-w64-mingw32-ld");
    for (flag, name) in
        [("--require-defined=_sc", "_sc"), ("--require-defined=_fc", "_fc"), ("--defsym=_alias=_sc", "_sc")]
    {
        let warning = format!("resolving {name} by linking to ");
        if reference.exists() {
            let output = link(&mut Command::new(&reference), flag);
            assert!(output.status.success() && text(&output).contains(&warning), "GNU ld {flag}: {}", text(&output));
        }
        let output = link(&mut bald_command(&t, "i686-w64-mingw32-ld"), flag);
        assert!(output.status.success() && text(&output).contains(&warning), "{flag}: {}", text(&output));
    }
}

/// Clang's `.gcc_except_table` is read-only and GCC's is not, on i386. Only
/// link.exe warns of one name's differing attributes (LNK4078); neither MinGW
/// linker does, and `--fatal-warnings` must not refuse the link.
#[test]
fn mingw_links_do_not_warn_of_differing_section_attributes() {
    let Some(t) = clang_tools(&[]).then(P::new) else { return };
    let object = |name: &str, flags: &str, text: &str| {
        let source = format!("{text}.section .gcc_except_table,\"{flags}\"\n.long 1\n");
        t.assemble(name, "i686-w64-mingw32", &source)
    };
    let main = object("main", "dr", ".text\n.globl _start\n_start: ret\n");
    let other = object("other", "dw", "");
    for name in ["ld.lld", "i686-w64-mingw32-ld"] {
        let output = bald_command(&t, name)
            .args(["-m", "i386pe", "-e", if name == "ld.lld" { "start" } else { "_start" }, "--fatal-warnings", "-o"])
            .arg(t.path("sections.exe"))
            .args([&main, &other])
            .output()
            .unwrap();
        assert!(output.status.success(), "{name}: {}", text(&output));
        assert!(!text(&output).contains("different attributes"), "{name}: {}", text(&output));
    }
}

/// ld.lld's MinGW driver translates these options for lld-link, but goes on
/// reading `-Map x` as ld does, not as `/map` and an input file.
#[test]
fn lld_mingw_options_after_a_translated_one_stay_gnu() {
    let Some(t) = P::with_tools() else { return };
    let object = t.cc_flags(
        "x86_64-w64-windows-gnu",
        "s.c",
        "int start(void) { return 0; }\nvoid *__delayLoadHelper2(void) { return 0; }\n",
        &["-O1"],
    );
    for first in ["--functionpadmin", "--undefined-glob=zz*", "--dependent-load-flag=0x800", "--delayload=x.dll"] {
        let _ = std::fs::remove_file(t.path("s.map"));
        let mut link = bald_command(&t, "ld.lld");
        link.current_dir(t.dir.path()).args(["-m", "i386pep", first]).arg(&object);
        link.args(["-Map", "s.map", "-entry", "start", "-subsystem", "windows", "-stack", "0x300000", "-o", "s.exe"]);
        let output = link.output().unwrap();
        assert!(output.status.success(), "{first}: {}", text(&output));
        assert!(t.path("s.map").exists(), "{first}");
    }
}

/// ld.lld's MinGW driver warns of these itself, and passes
/// `--fatal-warnings` on to lld-link, which never sees them.
#[test]
fn lld_mingw_driver_warnings_are_never_fatal() {
    let Some(t) = P::with_tools() else { return };
    let object = t.assemble("d", "x86_64-w64-windows-gnu", ".text\n.globl start\nstart: ret\n");
    for option in ["--build-id=sha1", "--guard-longjmp"] {
        let output = bald_command(&t, "ld.lld")
            .args(["-m", "i386pep", "-e", "start", "--fatal-warnings", option, "-o"])
            .arg(t.path("d.exe"))
            .arg(&object)
            .output()
            .unwrap();
        assert!(output.status.success(), "{option}: {}", text(&output));
        assert!(text(&output).contains("warning: "), "{option}: {}", text(&output));
    }
}
