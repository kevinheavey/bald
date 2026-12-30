use bald_test_support_pe::pe::{
    P, PeCommand, bald, export_rva, lld_link, pe_data_directory, pe_has_section, pe_section, readobj, run, run_err,
    stderr,
};
use std::path::Path;

const TRIPLE: &str = "x86_64-windows-msvc";

/// A DLL object whose hand-built `.edata` exports `f` as `only`.
const EDATA: &str = "  .text
  .globl f, g, _DllMainCRTStartup
f: ret
g: ret
_DllMainCRTStartup: movl $1, %eax
  ret
  .section .edata,\"dr\"
  .long 0, 0
  .short 0, 0
  .long name@IMGREL
  .long 1, 1, 1
  .long funcs@IMGREL, names@IMGREL, ords@IMGREL
funcs: .long f@IMGREL
names: .long fname@IMGREL
ords: .short 0
name: .asciz \"e.dll\"
fname: .asciz \"only\"
";

/// An ordinary executable used by the driver-option tests.
const INFO: &str = "  .text
  .globl mainCRTStartup
mainCRTStartup:
  movl info(%rip), %eax
  ret
  .section .inf,\"dr\"
info: .long 42
";

fn exports(image: &Path) -> Vec<String> {
    (readobj(&["--coff-exports"], image).lines())
        .filter_map(|line| line.trim().strip_prefix("Name: ").map(str::to_owned))
        .collect()
}

/// `path` within a string of assembly source, where a backslash starts an escape.
fn escaped(path: &Path) -> String {
    path.display().to_string().replace('\\', "\\\\")
}

/// A single slash can introduce a switch or name a file at the root.
/// Ask the same filesystem as the eventual open, even for a late --chroot.
#[cfg(unix)]
#[test]
fn slash_input_under_chroot() {
    use bald_test_support_base::{bald_as, bald_executable};
    use bald_test_support_drivers::uncached_in;

    let Some(t) = P::with_tools() else { return };
    let object = t.assemble("host", TRIPLE, INFO);
    let root = t.path("root");
    std::fs::create_dir(&root).unwrap();
    let dir = t.dir.path();
    let mut native = uncached_in(bald_executable(), dir);
    let mut coff = t.as_lld_link();
    coff.current_dir(dir);
    let mut mingw = uncached_in(bald_as(dir, "ld.lld"), dir);
    for driver in [&mut native, &mut coff] {
        driver.args(["/entry:mainCRTStartup", "/subsystem:console", "/nodefaultlib", "/out:image.exe"]);
    }
    mingw.args(["-m", "i386pep", "-e", "mainCRTStartup", "-o", "image.exe"]);
    let file = format!("bald-root-object-{}", std::process::id());
    for (mut link, prefix) in [(native, ""), (coff, ""), (mingw, "--Xlink=")] {
        link.arg(format!("{prefix}/{file}")).arg(format!("--chroot={}", root.display()));
        let error = run_err(&mut link);
        assert!(error.contains(&format!("unknown option /{file}")), "{error}");
        let input = root.join(&file);
        std::fs::copy(&object, &input).unwrap();
        run(&mut link);
        let image = t.path("image.exe");
        assert!(pe_has_section(&image, b".inf"));
        std::fs::remove_file(image).unwrap();
        std::fs::remove_file(input).unwrap();
    }
}

#[test]
fn input_edata_is_the_export_table_in_both_personalities() {
    let Some(t) = P::with_tools() else { return };
    let object = t.assemble("e", TRIPLE, EDATA);
    let dll = t.path("lld.dll");
    let output =
        t.as_lld_link().args(["/dll", "/noentry", "/export:g"]).path_arg("/out", &dll).arg(&object).output().unwrap();
    assert!(output.status.success(), "{}", stderr(&output));
    // lld-link warns when an input `.edata` overrides exports.
    assert!(stderr(&output).contains("literal .edata sections override exports"));
    assert_eq!(exports(&dll), ["only"]);
    let reference = t.path("reference.dll");
    run(lld_link("_DllMainCRTStartup", &reference).args(["/dll", "/noentry", "/export:g"]).arg(&object));
    for image in [&dll, &reference] {
        assert_eq!(exports(image), ["only"]);
        assert!(!pe_has_section(image, b".edata"));
        let (rva, bytes) = pe_section(image, b".rdata");
        let (directory, size) = pe_data_directory(image, 0);
        assert!(u64::from(directory) >= rva && size >= 0x28);
        assert!(u64::from(directory) - rva + u64::from(size) <= bytes.len() as u64);
    }
    // GNU ld takes the input table too, instead of auto-exporting.
    let gnu = t.path("gnu.dll");
    run(bald("_DllMainCRTStartup", &gnu).arg("--shared").arg(&object));
    assert_eq!(exports(&gnu), ["only"]);
}

#[test]
fn lnk_info_sections_are_discarded_in_lld_personalities() {
    let Some(t) = P::with_tools() else { return };
    let source = INFO.replace("\"dr\"", "\"dri\"");
    let object = t.assemble("i", TRIPLE, &source);
    let exe = t.path("i.exe");
    let error = run_err(t.as_lld_link().arg("/subsystem:console").path_arg("/out", &exe).arg(&object));
    assert!(error.contains("discarded"), "{error}");
    let source = source.replace("movl info(%rip), %eax", "movl $42, %eax");
    let object = t.assemble("unused", TRIPLE, &source);
    run(t.as_lld_link().arg("/subsystem:console").path_arg("/out", &exe).arg(&object));
    assert!(!pe_has_section(&exe, b".inf"));
}

#[test]
fn section_shared_data_keeps_bss_attributes() {
    let Some(t) = P::with_tools() else { return };
    let object = t.assemble(
        "d",
        TRIPLE,
        "  .text
  .globl _DllMainCRTStartup
_DllMainCRTStartup: movl counter(%rip), %eax
  addl initd(%rip), %eax
  ret
  .data
initd: .long 5
  .bss
counter: .long 0
",
    );
    let dll = t.path("d.dll");
    run(t.as_lld_link().args(["/dll", "/noentry", "/section:.data,RWS"]).path_arg("/out", &dll).arg(&object));
    let reference = t.path("reference.dll");
    run(lld_link("_DllMainCRTStartup", &reference).args(["/dll", "/noentry", "/section:.data,RWS"]).arg(&object));
    for image in [&dll, &reference] {
        let sections = readobj(&["--sections"], image);
        for name in [".data", ".bss"] {
            let header = sections.split("Section {").find(|block| block.contains(&format!("Name: {name} "))).unwrap();
            assert_eq!(header.contains("IMAGE_SCN_MEM_SHARED"), name == ".data", "{}: {header}", image.display());
            assert!(header.contains("IMAGE_SCN_MEM_READ"), "{header}");
            assert!(header.contains("IMAGE_SCN_MEM_WRITE"), "{header}");
        }
        assert_eq!(&pe_section(image, b".data").1[..4], &[5, 0, 0, 0]);
    }
}

#[test]
fn executable_with_exports_gets_an_import_library() {
    let Some(t) = P::with_tools() else { return };
    let object = t.assemble("i", TRIPLE, INFO);
    let link = |name: &str, extra: &[&str]| {
        run(t
            .as_lld_link()
            .arg("/subsystem:console")
            .args(extra)
            .arg(format!("/out:{}", t.path(&format!("{name}.exe")).display()))
            .arg(&object));
        t.path(&format!("{name}.lib")).exists()
    };
    assert!(link("exported", &["/export:mainCRTStartup"]));
    assert!(!link("plain", &[]));
    assert!(!link("noimplib", &["/export:mainCRTStartup", "/noimplib"]));
}

#[test]
fn bare_input_names_are_searched_and_get_obj() {
    let Some(t) = P::with_tools() else { return };
    let object = t.assemble("i", TRIPLE, INFO);
    let sub = t.path("sub");
    std::fs::create_dir(&sub).unwrap();
    std::fs::copy(&object, sub.join("main.obj")).unwrap();
    std::fs::copy(&object, sub.join("other.o")).unwrap();
    for (name, input, env) in [("a", "main", None), ("b", "other.o", None), ("c", "main.obj", Some("sub"))] {
        let mut command = t.as_lld_link();
        command.current_dir(t.dir.path()).env_remove("LIB");
        match env {
            Some(lib) => command.env("LIB", lib),
            None => command.arg("/libpath:sub"),
        };
        run(command.args(["/subsystem:console", input]).arg(format!("/out:{name}.exe")));
        assert!(t.path(&format!("{name}.exe")).exists());
    }
    let error = run_err(t.as_lld_link().current_dir(t.dir.path()).args([
        "/subsystem:console",
        "/libpath:sub",
        "nothere",
        "/out:d.exe",
    ]));
    assert!(error.contains("nothere"), "{error}");
}

#[test]
fn bare_drectve_tokens_are_refused() {
    let Some(t) = P::with_tools() else { return };
    let object = t.assemble(
        "bare",
        TRIPLE,
        "  .section .drectve,\"yn\"
  .ascii \"foo.lib /EXPORT:bar\"
  .text
  .globl bar
bar: ret
",
    );
    let error = run_err(t.as_lld_link().args(["/dll", "/noentry"]).path_arg("/out", &t.path("bare.dll")).arg(&object));
    assert!(error.contains("foo.lib is not allowed in .drectve"), "{error}");
}

#[test]
fn link_precedes_and_underscore_link_follows_the_command_line() {
    let Some(t) = P::with_tools() else { return };
    let object = t.assemble("i", TRIPLE, INFO);
    let exe = t.path("i.exe");
    let command = || {
        let mut command = t.as_lld_link();
        command
            .env_remove("LINK")
            .env_remove("_LINK_")
            .arg("/entry:mainCRTStartup")
            .path_arg("/out", &exe)
            .arg(&object);
        command
    };
    // LINK precedes explicit arguments; _LINK_ follows them, as in link.exe
    // (LLD #220973 prepends both).
    run(command().env("LINK", "/entry:nothere \"/subsystem:console\""));
    run_err(command().env("_LINK_", "/entry:nothere /subsystem:console"));
    run(command().env("_LINK_", "/subsystem:console"));
}

#[test]
fn librarian_mode_is_refused_clearly() {
    let Some(t) = P::with_tools() else { return };
    let object = t.assemble("i", TRIPLE, INFO);
    // `/lib` must come first, before the helper's `--no-fork`.
    t.as_lld_link();
    let link = t.path(&format!("lld-link{}", std::env::consts::EXE_SUFFIX));
    let error = run_err(std::process::Command::new(link).arg("/LIB").arg(&object).path_arg("/out", &t.path("i.lib")));
    assert!(error.contains("librarian mode) is not supported"), "{error}");
}

/// `/INFERASANLIBS` (as `cl /fsanitize=address` objects ask) adds the
/// AddressSanitizer runtime for the CRT in use: its import library, and all of
/// that CRT's thunk library, whose registration nothing references.
#[test]
fn infer_asan_libs_adds_the_runtime_for_the_crt() {
    let Some(t) = P::with_tools() else { return };
    let library = |name: &str, src: &str| {
        let object = t.cc(&format!("{name}.c"), src);
        t.llvm_lib(&format!("{name}.lib"), &[&object])
    };
    // Each CRT names a library that defines the allocator the static thunk
    // replaces, as libcmt names libucrt: the thunk must load before it.
    library("ucrt", "int crt_free(void){ return 1; }\n");
    for crt in ["msvcrt", "libcmt"] {
        library(crt, &format!("#pragma comment(lib, \"ucrt\")\nint {crt}_marker = 1;\n"));
    }
    library("clang_rt.asan_dynamic-x86_64", "int asan_runtime(void){ return 3; }\n");
    for (thunk, free) in [("dynamic", ""), ("static", "int crt_free(void){ return 2; }\n")] {
        let src = format!("__attribute__((section(\".{thunk}\"), used)) static int registered = 7;\n{free}");
        library(&format!("clang_rt.asan_{thunk}_runtime_thunk-x86_64"), &src);
    }
    let main = |crt: &str| {
        let src = format!(
            "#pragma comment(lib, \"{crt}\")\n#pragma comment(linker, \"/InferAsanLibs\")\n\
             extern int {crt}_marker;\nint asan_runtime(void);\nint crt_free(void);\n\
             int entry(void){{ return asan_runtime() + {crt}_marker + crt_free(); }}\n"
        );
        t.cc(&format!("main-{crt}.c"), &src)
    };
    let link = |object: &Path, extra: &[&str]| {
        let mut command = t.as_lld_link();
        command.args(["/entry:entry", "/subsystem:console"]).path_arg("/libpath", t.dir.path());
        command.args(extra).path_arg("/out", &t.path("asan.exe")).arg(object);
        command
    };
    for (crt, thunk, other) in [("msvcrt", ".dynamic", ".static"), ("libcmt", ".static", ".dynamic")] {
        run(&mut link(&main(crt), &[]));
        let image = t.path("asan.exe");
        assert!(pe_has_section(&image, thunk.as_bytes()) && !pe_has_section(&image, other.as_bytes()), "{crt}");
        // The command line can turn the inference off.
        let error = run_err(&mut link(&main(crt), &["/inferasanlibs:no"]));
        assert!(error.contains("asan_runtime"), "{error}");
    }
}

/// link.exe forms lld-link leaves out, for Bald under its own name: `/NOD`
/// for `/NODEFAULTLIB`, an extensionless `/DEFAULTLIB` naming an explicitly
/// supplied library, and a `.idata$2` section that holds no import descriptors.
#[test]
fn link_exe_spellings_and_non_descriptor_idata() {
    let Some(t) = P::with_tools() else { return };
    let main = t.assemble(
        "main.obj",
        TRIPLE,
        ".text\n.globl entry\nentry: call provided\nret\n.section .idata$2,\"dr\"\n.long 1\n\
         .section .drectve,\"yn\"\n.ascii \" /defaultlib:missing\"\n",
    );
    std::fs::create_dir(t.path("sdk libs")).unwrap();
    let provider = t.assemble("provider.obj", TRIPLE, ".text\n.globl provided\nprovided: ret\n");
    let library = t.llvm_lib("sdk libs/provider.lib", &[&provider]);
    let link = |extra: &[&str]| {
        let mut command = std::process::Command::new(bald_test_support_base::bald_executable());
        command.args(["--no-fork", "/entry:entry", "/subsystem:console"]).args(extra);
        command.path_arg("/out", &t.path("a.exe")).arg(&main).arg(&library);
        command
    };
    // Without /NOD, the directive's missing library stops the link.
    assert!(run_err(&mut link(&[])).contains("missing"));
    run(&mut link(&["/nod", "/defaultlib:provider"]));
    run(&mut link(&["/NOD:missing.lib", "/defaultlib:PROVIDER"]));
}

/// link.exe takes the later of `/ENTRY` and `/NOENTRY`. lld-link gives
/// `/NOENTRY` precedence wherever it appears. In either case a surviving
/// `/ENTRY` must identify the right function in the image.
#[test]
fn named_and_disabled_entry_requests_reach_the_pe_header() {
    let Some(t) = P::with_tools() else { return };
    let object = t.assemble("dll.obj", TRIPLE, ".text\n.globl first, second\nfirst: ret\nsecond: nop\nret\n");
    let cases: &[(&[&str], Option<&str>, Option<&str>)] = &[
        (&["/entry:first", "/ENTRY:second"], Some("second"), Some("second")),
        (&["/ENTRY:second", "/entry:first"], Some("first"), Some("first")),
        (&["/noentry", "/entry:first"], Some("first"), None),
        (&["/entry:first", "/noentry"], None, None),
        (&["/ENTRY:first", "/NOENTRY", "/ENTRY:second"], Some("second"), None),
        (&["/NOENTRY", "/entry:first", "/NOENTRY"], None, None),
    ];
    for (index, &(flags, native, llvm)) in cases.iter().enumerate() {
        for driver in ["bald", "bald-lld", "reference"] {
            let image = t.path(&format!("entry-{index}-{driver}.dll"));
            let mut command = match driver {
                "bald" => {
                    let mut command = std::process::Command::new(bald_test_support_base::bald_executable());
                    command.arg("--no-fork");
                    command
                }
                "bald-lld" => t.as_lld_link(),
                _ => lld_link("first", &image),
            };
            run(command
                .args(["/dll", "/nodefaultlib", "/subsystem:console", "/export:first", "/export:second"])
                .args(flags)
                .path_arg("/out", &image)
                .arg(&object));
            let headers = readobj(&["--file-headers"], &image);
            let entry = headers.lines().find_map(|s| s.trim().strip_prefix("AddressOfEntryPoint: 0x")).unwrap();
            let first = export_rva(&image, "first");
            let second = export_rva(&image, "second");
            assert!(first != 0 && second != 0 && first != second, "fixture must distinguish both symbols and zero");
            let expected = match if driver == "bald" { native } else { llvm } {
                Some("first") => first,
                Some("second") => second,
                None => 0,
                other => panic!("unexpected fixture symbol {other:?}"),
            };
            assert_eq!(u64::from_str_radix(entry, 16).unwrap(), expected, "{driver} {flags:?}");
        }
    }
}

/// lld-link reads a module definition only through `/DEF:`; a `.def` among
/// the inputs is an unknown file type there. Bald's own driver still takes
/// one as a module definition, as GNU ld does.
#[test]
fn positional_module_definition_is_refused_by_lld_link() {
    let Some(t) = P::with_tools() else { return };
    let object = t.assemble("posdef", TRIPLE, ".text\n.globl f\nf: ret\n");
    let definition = t.path("posdef.def");
    std::fs::write(&definition, "LIBRARY named\nEXPORTS\n  f\n").unwrap();
    let dll = t.path("posdef.dll");
    let error =
        run_err(t.as_lld_link().args(["/dll", "/noentry"]).path_arg("/out", &dll).arg(&object).arg(&definition));
    assert!(error.contains("posdef.def: unknown file type"), "{error}");
    assert!(!dll.exists());
    let reference = t.path("posdef-reference.dll");
    let output = lld_link("f", &reference).args(["/dll", "/noentry"]).arg(&object).arg(&definition).output().unwrap();
    assert!(!output.status.success() && stderr(&output).contains("unknown file type"), "{}", stderr(&output));
    run(t.as_lld_link().args(["/dll", "/noentry"]).path_arg("/out", &dll).arg(&object).path_arg("/def", &definition));
    assert!(readobj(&["--coff-exports"], &dll).contains("Name: f"));
}

/// lld-link reads the command line's `/DEFAULTLIB`s once its queue drains:
/// after the libraries that members' directives name, even members a
/// library supplies, so such a library defines a name first.
#[test]
fn command_line_default_libraries_follow_those_members_name() {
    let Some(t) = P::with_tools() else { return };
    let main = t.assemble("main", TRIPLE, ".text\n.globl entry\nentry: call x\ncall y\nret\n");
    let x =
        t.assemble("x", TRIPLE, ".text\n.globl x\nx: ret\n.section .drectve,\"yn\"\n.ascii \" /defaultlib:named\"\n");
    let named = t.assemble("named_y", TRIPLE, ".text\n.globl y\ny: ret\n");
    let late = t.assemble("late_y", TRIPLE, ".text\n.globl y\ny: ret\n");
    let members = t.llvm_lib("members.lib", &[&x]);
    t.llvm_lib("named.lib", &[&named]);
    t.llvm_lib("late.lib", &[&late]);
    let mut command = std::process::Command::new(bald_test_support_base::bald_executable());
    command.args(["--no-fork", "/entry:entry", "/subsystem:console", "/defaultlib:late"]);
    command.path_arg("/libpath", &t.path("")).path_arg("/map", &t.path("a.map"));
    run(command.path_arg("/out", &t.path("a.exe")).arg(&main).arg(&members));
    let map = std::fs::read_to_string(t.path("a.map")).unwrap();
    let y = map.lines().find(|line| line.split_whitespace().nth(1) == Some("y")).unwrap();
    assert!(y.ends_with("named:named_y.obj"), "{y}");
}

/// A member that loads before lld-link reads the command line's
/// `/DEFAULTLIB`s can suppress one: it is never read.
#[test]
fn members_suppress_command_line_default_libraries_before_they_are_read() {
    let Some(t) = P::with_tools() else { return };
    let main = t.assemble("main", TRIPLE, ".text\n.globl entry\nentry: call x\ncall y\nret\n");
    let x = t.assemble(
        "x",
        TRIPLE,
        ".text\n.globl x\nx: ret\n.section .drectve,\"yn\"\n.ascii \" /nodefaultlib:late.lib\"\n",
    );
    let late = t.assemble("late_y", TRIPLE, ".text\n.globl y\ny: ret\n");
    let members = t.llvm_lib("members.lib", &[&x]);
    t.llvm_lib("late.lib", &[&late]);
    let mut command = std::process::Command::new(bald_test_support_base::bald_executable());
    command.args(["--no-fork", "/entry:entry", "/subsystem:console", "/defaultlib:late"]);
    command.path_arg("/libpath", &t.path("")).path_arg("/out", &t.path("a.exe")).arg(&main).arg(&members);
    let error = run_err(&mut command);
    assert!(error.contains("undefined symbol") && error.contains('y'), "{error}");
}

/// A directive's `/NODEFAULTLIB` and `/DEFAULTLIB` name the library their
/// name resolves to, as lld-link compares them: not every library of that
/// file name.
#[test]
fn directives_name_command_line_default_libraries_by_resolved_path() {
    let Some(t) = P::with_tools() else { return };
    std::fs::create_dir_all(t.path("sub")).unwrap();
    std::fs::create_dir_all(t.path("lp")).unwrap();
    let main = t.assemble("main", TRIPLE, ".text\n.globl entry\nentry: call x\ncall y\nret\n");
    let directive = ".section .drectve,\"yn\"\n.ascii \" /nodefaultlib:late.lib\"\n";
    let x = t.assemble("x", TRIPLE, &format!(".text\n.globl x\nx: ret\n{directive}"));
    let searched = t.assemble("searched_y", TRIPLE, ".text\n.globl y\ny: ret\n");
    let named = t.assemble("named_y", TRIPLE, ".text\n.globl y\ny: ret\n");
    let members = t.llvm_lib("members.lib", &[&x]);
    t.llvm_lib("lp/late.lib", &[&searched]);
    let late = t.llvm_lib("sub/late.lib", &[&named]);
    let mut command = std::process::Command::new(bald_test_support_base::bald_executable());
    command.args(["--no-fork", "/entry:entry", "/subsystem:console"]).path_arg("/defaultlib", &late);
    command.path_arg("/libpath", &t.path("lp")).path_arg("/map", &t.path("a.map"));
    run(command.path_arg("/out", &t.path("a.exe")).arg(&main).arg(&members));
    let map = std::fs::read_to_string(t.path("a.map")).unwrap();
    let y = map.lines().find(|line| line.split_whitespace().nth(1) == Some("y")).unwrap();
    assert!(y.ends_with("late:named_y.obj"), "{y}");
}

/// A bare `/DEFAULTLIB` skips a library of its file name only when the
/// command line gives that library, not when a directive named its path.
#[test]
fn bare_default_libraries_read_beside_a_same_named_default_library() {
    let Some(t) = P::with_tools() else { return };
    std::fs::create_dir_all(t.path("sub")).unwrap();
    std::fs::create_dir_all(t.path("lp")).unwrap();
    let other = t.path("sub/l1.lib");
    let directive = format!(".section .drectve,\"yn\"\n.ascii \" /defaultlib:\\\"{}\\\"\"\n", escaped(&other));
    let main = t.assemble("main", TRIPLE, &format!(".text\n.globl entry\nentry: call y\nret\n{directive}"));
    let z = t.assemble("z", TRIPLE, ".text\n.globl z\nz: ret\n");
    let y = t.assemble("y", TRIPLE, ".text\n.globl y\ny: ret\n");
    t.llvm_lib("sub/l1.lib", &[&z]);
    t.llvm_lib("lp/l1.lib", &[&y]);
    let mut command = std::process::Command::new(bald_test_support_base::bald_executable());
    command.args(["--no-fork", "/entry:entry", "/subsystem:console", "/defaultlib:l1.lib"]);
    run(command.path_arg("/libpath", &t.path("lp")).path_arg("/out", &t.path("a.exe")).arg(&main));
}

/// A member a later default library keeps lld-link from loading never names
/// its own default libraries, even ones that do not exist.
#[test]
fn members_a_default_library_supersedes_request_nothing() {
    let Some(t) = P::with_tools() else { return };
    std::fs::create_dir_all(t.path("sub")).unwrap();
    let main = t.assemble("main", TRIPLE, ".text\n.globl entry\nentry: call s0\nret\n");
    let other = t.path("sub/l0.lib");
    let directive = format!(".section .drectve,\"yn\"\n.ascii \" /defaultlib:\\\"{}\\\"\"\n", escaped(&other));
    let first = t.assemble("m0", TRIPLE, &format!(".text\n.globl s2\ns2: call s3\nret\n{directive}"));
    let missing = ".section .drectve,\"yn\"\n.ascii \" /defaultlib:missing_lib\"\n";
    let second = t.assemble("m1", TRIPLE, &format!(".text\n.globl s1\ns1: ret\n{missing}"));
    let x0 = t.assemble("x0", TRIPLE, ".text\n.globl s0, s1\ns0: ret\ns1: nop\nret\n");
    let members = t.llvm_lib("l1.lib", &[&first, &second]);
    t.llvm_lib("sub/l0.lib", &[&x0]);
    let mut command = std::process::Command::new(bald_test_support_base::bald_executable());
    command.args(["--no-fork", "/entry:entry", "/subsystem:console", "/alternatename:s3=s1", "/include:s2"]);
    run(command.path_arg("/map", &t.path("a.map")).path_arg("/out", &t.path("a.exe")).arg(&main).arg(&members));
    let map = std::fs::read_to_string(t.path("a.map")).unwrap();
    let s1 = map.lines().find(|line| line.split_whitespace().nth(1) == Some("s1")).unwrap();
    assert!(s1.ends_with("l0:x0.obj"), "{s1}");
}
