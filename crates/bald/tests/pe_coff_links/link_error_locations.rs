//! What the errors of a failed PE link name: every symbol, demangled, the
//! source lines, functions and objects that use or define it, and the input
//! or option at fault.

use crate::support::{assemble, bald_command, cc_for, clang_tools, mc_tools};
use bald_test_support_pe::pe::P;
use std::process::Command;

const X64: &str = "x86_64-pc-windows-msvc";
const MINGW: &str = "x86_64-w64-mingw32";

const BASE: &str = "\
int f(int);
int start(void) { return f(1); }
int two(void) {
  return f(2) + f(3);
}
";

/// lld-link in the directory of `t`, so that messages name inputs as given.
fn lld_link(t: &P, args: &[&str]) -> Command {
    let mut command = bald_command(t, "lld-link");
    command.current_dir(t.path("")).args(["/subsystem:console", "/entry:start", "/nodefaultlib", "/out:o.exe"]);
    command.args(args);
    command
}

/// A GNU-style link named `name`, of 64-bit PE.
fn mingw(t: &P, name: &str, args: &[&str]) -> Command {
    let mut command = bald_command(t, name);
    command.current_dir(t.path("")).args(["-m", "i386pep", "-e", "start", "-o", "o.exe"]).args(args);
    command
}

/// A failed link's standard error.
#[track_caller]
fn fails(mut command: Command) -> String {
    let output = command.output().unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    assert!(!output.status.success(), "{stderr}");
    stderr
}

/// A link's standard error, whatever its outcome.
fn says(mut command: Command) -> String {
    String::from_utf8_lossy(&command.output().unwrap().stderr).into_owned()
}

#[track_caller]
fn has(text: &str, parts: &[&str]) {
    for part in parts {
        assert!(text.contains(part), "missing {part:?} in:\n{text}");
    }
}

/// MSBuild knows an error by `error:` or `error CODE:`, not by `error[CODE]:`.
#[test]
fn lld_link_errors_have_the_form_msbuild_reads() {
    let t = P::new();
    for args in [&["missing.obj"][..], &["/base:zz"]] {
        assert!(fails(lld_link(&t, args)).starts_with("bald: error: "));
    }
    if clang_tools(&[]) {
        cc_for(&t, X64, "u.c", "void a(void); void b(void); void start(void) { a(); b(); }\n", &[]);
        let error = fails(lld_link(&t, &["u.obj"]));
        has(&error, &["bald: error: undefined symbol `a`\n", "\n\nbald: error: undefined symbol `b`\n"]);
    }
}

/// CodeView gives each use's line, on every machine.
#[test]
fn undefined_symbols_name_their_codeview_lines_and_functions() {
    if !clang_tools(&[]) {
        return;
    }
    for (target, prefix) in [(X64, ""), ("aarch64-pc-windows-msvc", ""), ("i686-pc-windows-msvc", "_")] {
        let t = P::new();
        cc_for(&t, target, "base.c", BASE, &["-O0", "-g"]);
        let error = fails(lld_link(&t, &["base.obj"]));
        has(
            &error,
            &[
                &format!("undefined symbol `{prefix}f`"),
                "base.c:2\n",
                &format!(">>>               base.obj:({prefix}start)"),
                "base.c:4\n",
                &format!(">>>               base.obj:({prefix}two)"),
            ],
        );
    }
}

/// DWARF does for MinGW, in GNU ld's mode as in LLD's, and the note on more
/// errors names an option these command lines have.
#[test]
fn mingw_undefined_symbols_are_all_named_with_dwarf_lines() {
    if !clang_tools(&[]) {
        return;
    }
    let t = P::new();
    cc_for(&t, MINGW, "base.c", BASE, &["-O0", "-gdwarf-5"]);
    cc_for(&t, MINGW, "more.cpp", "void g(int); void h() { g(1); }\n", &[]);
    for name in ["ld", "ld.lld"] {
        let error = fails(mingw(&t, name, &["base.obj", "more.obj"]));
        has(&error, &["`f`", "base.c:2\n", "base.obj:(start)", "`g(int)`", "more.obj:(h())"]);
        let error = fails(mingw(&t, name, &["base.obj", "more.obj", "--error-limit=1"]));
        has(&error, &["too many errors emitted, stopping now (use --error-limit=0 to see all errors)"]);
        has(&fails(mingw(&t, name, &["base.obj", "more.obj", "--no-demangle"])), &["`_Z1gi`", "more.obj:(_Z1hv)"]);
    }
}

/// Every duplicate is reported, with both definitions' lines.
#[test]
fn duplicate_symbols_are_all_named_with_both_places() {
    if !clang_tools(&[]) {
        return;
    }
    let t = P::new();
    let source = "int one() { return 1; }\nint two() { return 2; }\nextern \"C\" int start() { return 0; }\n";
    cc_for(&t, X64, "a.cpp", source, &["-g"]);
    cc_for(&t, X64, "b.cpp", &source.replace("extern \"C\" int start() { return 0; }\n", ""), &["-g"]);
    let error = fails(lld_link(&t, &["a.obj", "b.obj"]));
    has(&error, &["`int __cdecl one(void)`", "`int __cdecl two(void)`", "a.cpp:1", "b.cpp:1", "a.cpp:2", "b.cpp:2"]);
    let error = fails(lld_link(&t, &["a.obj", "b.obj", "/demangle:no"]));
    has(&error, &["`?one@@YAHXZ`", "`?two@@YAHXZ`"]);
}

/// Bitcode's undefined names, and those `/export` and `/include` want, are
/// all reported too.
#[test]
fn undefined_bitcode_export_and_include_names_are_all_reported() {
    if !clang_tools(&[]) {
        return;
    }
    let t = P::new();
    cc_for(&t, X64, "bit.cpp", "void g(int); void h(); extern \"C\" void start() { g(1); h(); }\n", &["-flto"]);
    has(&fails(lld_link(&t, &["bit.obj"])), &["void __cdecl g(int)", "void __cdecl h(void)"]);
    cc_for(&t, X64, "ok.c", "int start(void) { return 0; }\n", &[]);
    has(&fails(lld_link(&t, &["ok.obj", "/export:nope", "/export:nope2"])), &["`nope`", "`nope2`"]);
    has(&fails(lld_link(&t, &["ok.obj", "/include:nope", "/include:nope2"])), &["`nope`", "`nope2`"]);
    cc_for(&t, MINGW, "gnu.c", "int start(void) { return 0; }\n", &[]);
    has(&fails(mingw(&t, "ld.lld", &["gnu.obj", "--require-defined=nope"])), &["`nope` forced by --require-defined"]);
    has(&fails(lld_link(&t, &["ok.obj", "/delayload:x.dll"])), &["`__delayLoadHelper2` forced by /DELAYLOAD\n"]);
}

/// An imported symbol defined locally is demangled as other names are.
#[test]
fn locally_defined_import_warnings_are_demangled() {
    if !clang_tools(&[]) {
        return;
    }
    let t = P::new();
    cc_for(&t, X64, "use.cpp", "__declspec(dllimport) void g(int); extern \"C\" void start() { g(1); }\n", &[]);
    cc_for(&t, X64, "def.cpp", "void g(int) {}\n", &[]);
    let warning = says(lld_link(&t, &["use.obj", "def.obj"]));
    has(&warning, &["use.obj: locally defined symbol imported: void __cdecl g(int) (defined in def.obj) [LNK4217]"]);
    let warning = says(lld_link(&t, &["use.obj", "def.obj", "/demangle:no"]));
    has(&warning, &["imported: ?g@@YAXH@Z (defined"]);
}

/// A bad relocation, machine, directive or debug section names its object.
#[test]
fn errors_in_an_object_name_the_object() {
    if !clang_tools(&["llvm-mc"]) {
        return;
    }
    let t = P::new();
    let start = ".globl start\nstart:\n ret\n";
    assemble(&t, "reloc", ".globl start\nstart:\n movl $x, %eax\n ret\n.data\nx: .long 1\n");
    has(
        &fails(lld_link(&t, &["reloc.obj", "/largeaddressaware"])),
        &["reloc.obj:(start): relocation against `x`: ", "exceeds 32 bits"],
    );
    has(&fails(lld_link(&t, &["reloc.obj", "/machine:x86"])), &["reloc.obj: input machine 0x8664"]);
    assemble(&t, "merge", &format!("{start}.section .drectve,\"yn\"\n.ascii \"/merge:zz\"\n"));
    has(&fails(lld_link(&t, &["merge.obj"])), &["merge.obj: /MERGE requires source=destination"]);
    assemble(&t, "symbols", &format!("{start}.section .debug$S,\"dr\"\n.long 4, 0xf1, 0x100\n"));
    has(&fails(lld_link(&t, &["symbols.obj", "/debug"])), &["symbols.obj: ", "truncated CodeView debug subsection"]);
    let mut damaged = std::fs::read(t.path("reloc.obj")).unwrap();
    // The first section's first relocation names no symbol.
    let at = u32::from_le_bytes(damaged[20 + 24..20 + 28].try_into().unwrap()) as usize;
    damaged[at + 4..at + 8].fill(0x7f);
    std::fs::write(t.path("damaged.obj"), damaged).unwrap();
    has(&fails(lld_link(&t, &["damaged.obj"])), &["damaged.obj: COFF relocation symbol is outside the symbol table"]);
    assemble(&t, "types", &format!("{start}.section .debug$T,\"dr\"\n.long 4\n.short 0x50, 0x1515\n"));
    has(&fails(lld_link(&t, &["types.obj", "/debug"])), &["types.obj: ", "truncated CodeView record"]);
}

/// An ELF library member is called that, not COFF for an unknown machine.
#[test]
fn an_elf_library_member_is_not_taken_for_an_unknown_machine() {
    if !clang_tools(&["llvm-ar"]) {
        return;
    }
    let t = P::new();
    cc_for(&t, X64, "use.c", "void f(void); void start(void) { f(); }\n", &[]);
    cc_for(&t, "x86_64-linux-gnu", "elf.c", "void f(void) {}\n", &[]);
    let archived = Command::new("llvm-ar").current_dir(t.path("")).args(["rc", "elf.lib", "elf.obj"]).status();
    assert!(archived.unwrap().success());
    has(&fails(lld_link(&t, &["use.obj", "elf.lib"])), &["elf.lib(elf.obj): not a COFF object, but ELF\n"]);
}

/// Every input and library that is missing is named, not only the first.
#[test]
fn every_missing_input_and_library_is_named() {
    if !clang_tools(&[]) {
        return;
    }
    let t = P::new();
    cc_for(&t, X64, "ok.c", "int start(void) { return 0; }\n", &[]);
    for args in [&["n1.obj", "n2.lib"][..], &["ok.obj", "n1.obj", "n2.lib"]] {
        has(&fails(lld_link(&t, args)), &["error: cannot open n1.obj: ", "error: cannot open n2.lib: "]);
    }
    let mut defaults = bald_command(&t, "lld-link");
    defaults.current_dir(t.path("")).args(["/subsystem:console", "/entry:start", "/out:o.exe", "ok.obj"]);
    defaults.args(["/defaultlib:n1", "/defaultlib:n2"]);
    let error = fails(defaults);
    has(&error, &["cannot find default library `n1`", "cannot find default library `n2`"]);
    cc_for(&t, MINGW, "gnu.c", "int start(void) { return 0; }\n", &[]);
    for name in ["ld", "ld.lld"] {
        has(&fails(mingw(&t, name, &["gnu.obj", "n1.o", "n2.o"])), &["cannot open n1.o: ", "cannot open n2.o: "]);
        has(&fails(mingw(&t, name, &["gnu.obj", "-ln1", "-ln2"])), &["cannot find -ln1", "cannot find -ln2"]);
    }
}

/// A strong reference to a name another object references weakly is placed
/// as any undefined reference is, and each such name is reported.
#[test]
fn strong_references_beside_weak_ones_are_named_with_their_places() {
    if !clang_tools(&[]) {
        return;
    }
    let t = P::new();
    let weak = "__attribute__((weak)) void a(void), b(void);\nvoid start(void) { if (a) a(); if (b) b(); }\n";
    cc_for(&t, MINGW, "weak.c", weak, &[]);
    cc_for(&t, MINGW, "strong.c", "void a(void), b(void);\nvoid use(void) {\n a();\n b(); }\n", &["-g", "-O0"]);
    let error = fails(mingw(&t, "ld", &["weak.obj", "strong.obj"]));
    has(&error, &["undefined symbol `a`", "undefined symbol `b`", "strong.c:3\n", "strong.c:4\n", "strong.obj:(use)"]);
}

/// A weak reference that cannot reach address zero, in an object read before
/// the strong one, reported its relocation out of range instead of the name.
#[test]
fn a_weak_reference_out_of_reach_does_not_hide_the_undefined_name() {
    if !mc_tools(&[]) {
        return;
    }
    let t = P::new();
    let weak = "\t.text\n\t.globl start\nstart:\n\tleaq gone(%rip), %rax\n\tret\n\t.weak gone\n";
    let weak = t.assemble("weak", MINGW, weak);
    let strong = t.assemble("strong", MINGW, "\t.text\nuse:\n\tcall gone\n\tret\n");
    let [weak, strong] = [&weak, &strong].map(|path| path.to_str().unwrap());
    for inputs in [[weak, strong], [strong, weak]] {
        has(&fails(mingw(&t, "ld", &inputs)), &["undefined symbol `gone`", "strong.obj:("]);
    }
    let alone = fails(mingw(&t, "ld", &[weak]));
    assert!(alone.contains("relocation against `gone`") && !alone.contains("undefined"), "{alone}");
}

/// A statement after `LIBRARY name` is not one of its attributes.
#[test]
fn an_unknown_definition_statement_is_reported_on_its_own_line() {
    if !clang_tools(&[]) {
        return;
    }
    let t = P::new();
    cc_for(&t, X64, "ok.c", "int start(void) { return 0; }\n", &[]);
    std::fs::write(t.path("bad.def"), "LIBRARY foo\nBOGUS x\n").unwrap();
    has(&fails(lld_link(&t, &["ok.obj", "/dll", "/def:bad.def"])), &["bad.def:2: unknown directive: BOGUS"]);
}

/// Every duplicate resource is reported, and one with the manifest the
/// linker makes does not name a temporary file.
#[test]
fn duplicate_resources_are_all_reported_by_stable_names() {
    if !clang_tools(&["llvm-rc"]) {
        return;
    }
    let t = P::new();
    cc_for(&t, X64, "ok.c", "int start(void) { return 0; }\n", &[]);
    for name in ["r1", "r2"] {
        let script = "1 RCDATA { \"a\" }\n2 RCDATA { \"b\" }\n1 24 { \"<assembly/>\" }\n";
        std::fs::write(t.path(&format!("{name}.rc")), script).unwrap();
        let status = Command::new("llvm-rc")
            .current_dir(t.path(""))
            .args(["/fo", &format!("{name}.res"), &format!("{name}.rc")])
            .status();
        assert!(status.unwrap().success());
    }
    let error = fails(lld_link(&t, &["ok.obj", "r1.res", "r2.res", "/manifest:no"]));
    has(&error, &["name ID 1/", "name ID 2/", "r1.res", "r2.res"]);
    let whole = std::fs::read(t.path("r1.res")).unwrap();
    std::fs::write(t.path("cut.res"), &whole[..whole.len() - 6]).unwrap();
    has(&fails(lld_link(&t, &["ok.obj", "cut.res", "/manifest:no"])), &["cut.res"]);
    let error = fails(lld_link(&t, &["ok.obj", "r1.res", "/manifest:embed"]));
    has(&error, &["type MANIFEST", "in r1.res and in <embedded manifest>"]);
}

/// `/force` with `/incremental` counts an edited object's uses as a full
/// link does, though its report names only the first three.
#[test]
fn incremental_force_links_recount_an_edited_objects_uses() {
    if !clang_tools(&[]) {
        return;
    }
    let t = P::new();
    cc_for(&t, X64, "ok.c", "int start(void) { return 0; }\n", &[]);
    let user = |i: usize, body: &str| {
        cc_for(&t, X64, &format!("u{i}.c"), &format!("int f(void); int u{i}(void) {{ return {body}; }}\n"), &[]);
    };
    (1..=5).for_each(|i| user(i, "1 + f()"));
    let inputs = ["ok.obj", "u1.obj", "u2.obj", "u3.obj", "u4.obj", "u5.obj", "/force", "/opt:noref"];
    let relink = || {
        let mut command = lld_link(&t, &inputs);
        command.arg("/incremental").env_remove("BALD_CACHE");
        says(command)
    };
    has(&relink(), &["referenced 2 more times"]);
    for (body, count) in [("2", "referenced 1 more times"), ("f() + f()", "referenced 3 more times")] {
        user(5, body);
        assert_eq!(relink(), says(lld_link(&t, &inputs)));
        has(&relink(), &[count]);
    }
}

/// The size alone did not say which of a link's objects was at fault.
#[test]
fn a_partial_exception_record_names_its_object() {
    if !clang_tools(&[]) {
        return;
    }
    let t = P::new();
    let records = |bytes: usize| format!(".section .pdata,\"dr\"\n.zero {bytes}\n");
    for (arch, machine, whole, partial) in
        [("x86_64", "x64", 12, 8), ("aarch64", "arm64", 8, 4), ("arm64ec", "arm64ec", 8, 4)]
    {
        let triple = format!("{arch}-pc-windows-msvc");
        cc_for(&t, &triple, "good.s", &format!(".text\n.globl start\nstart: ret\n{}", records(whole)), &[]);
        cc_for(&t, &triple, "bad.s", &format!(".text\nret\n{}", records(partial)), &[]);
        let error = fails(lld_link(&t, &[&format!("/machine:{machine}"), "good.obj", "bad.obj"]));
        let size = whole + partial;
        has(
            &error,
            &[&format!(
                "unexpected .pdata size: {size} is not a multiple of {whole}\n>>> {partial} bytes in bad.obj\n"
            )],
        );
        assert!(!error.contains("good.obj"), "{error}");
    }
    // Whole records that an excessive alignment pads.
    let aligned = ".text\nret\n.section .pdata,\"dr\"\n.p2align 6\n.zero 12\n";
    cc_for(&t, X64, "good.s", &format!(".text\n.globl start\nstart: ret\n{}", records(12)), &[]);
    cc_for(&t, X64, "bad.s", aligned, &[]);
    let error = fails(lld_link(&t, &["good.obj", "bad.obj"]));
    has(&error, &["is not a multiple of 12\n>>> aligned to 64 bytes in bad.obj\n"]);
    assert!(!error.contains("good.obj"), "{error}");
}
