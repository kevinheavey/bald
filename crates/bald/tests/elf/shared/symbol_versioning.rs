use super::*;

/// Compile `source` (C, or C++ when `name` ends in `.cc`), link it into a
/// shared library with bald and `script` (none when empty) plus `flags`, and
/// return the defined dynamic symbols as `BIND NAME@VERSION` lines, or the
/// link's stderr when it fails.
fn link_versioned(t: &TestDir, name: &str, source: &str, script: &str, flags: &[&str]) -> Result<String, String> {
    let compiler = if name.ends_with(".cc") { "c++" } else { "cc" };
    let object = compile_with(t, compiler, &["-fPIC"], name, source);
    let library = t.path(&format!("{name}.so"));
    let mut command = with_bald(compiler, t);
    command.arg("-shared").output_file(&library).arg(&object);
    if !script.is_empty() {
        let map = t.write(&format!("{name}.map"), script);
        command.arg(format!("-Wl,--version-script={}", map.display()));
    }
    let output = command.args(flags).output().unwrap();
    if !output.status.success() {
        return Err(String::from_utf8_lossy(&output.stderr).into_owned());
    }
    Ok(dynsym_defined(&library))
}

fn versioning_fixture() -> Option<TestDir> {
    if !elf_x86_64_host() || !glibc_static_available() {
        eprintln!("skipping: x86-64 C toolchain unavailable");
        return None;
    }
    Some(TestDir::new())
}

const TWO_VERSIONS: &str = "int foo_v1(void) { return 1; }\n\
    int foo_v2(void) { return 2; }\n\
    __asm__(\".symver foo_v1,foo@V1\");\n\
    __asm__(\".symver foo_v2,foo@@V2\");\n\
    int bar(void) { return 3; }\n";

#[test]
fn symver_names_are_hidden_only_by_their_own_version_node() {
    let Some(t) = versioning_fixture() else { return };
    // V1's `local: *` hides foo@V1, which belongs to V1, but not foo@@V2:
    // a wildcard in one node never reaches another node's versioned name.
    let script = "V1 { global: bar; local: *; };\nV2 { } V1;\n";
    assert_eq!(link_versioned(&t, "own.c", TWO_VERSIONS, script, &[]).unwrap(), "GLOBAL bar@@V1\nGLOBAL foo@@V2");
    // The node's own `global:` patterns keep the name despite its `local: *`.
    let script = "V1 { global: bar; foo; local: *; };\nV2 { } V1;\n";
    assert_eq!(
        link_versioned(&t, "kept.c", TWO_VERSIONS, script, &[]).unwrap(),
        "GLOBAL bar@@V1\nGLOBAL foo@@V2\nGLOBAL foo@V1"
    );
}

#[test]
fn no_undefined_version_accepts_names_defined_by_symver() {
    let Some(t) = versioning_fixture() else { return };
    let flags = ["-Wl,--no-undefined-version"];
    let script = "V1 { global: foo; bar; }; V2 { global: foo; } V1;\n";
    assert_eq!(
        link_versioned(&t, "both.c", TWO_VERSIONS, script, &flags).unwrap(),
        "GLOBAL bar@@V1\nGLOBAL foo@@V2\nGLOBAL foo@V1\nGLOBAL foo_v1\nGLOBAL foo_v2"
    );
    // foo is defined at V1 only, so V2's claim on it is still undefined.
    let source = "int foo_v1(void) { return 1; }\n\
        __asm__(\".symver foo_v1,foo@V1\");\n\
        int bar(void) { return 3; }\n";
    let script = "V1 { global: bar; local: *; };\nV2 { global: foo; } V1;\n";
    let error = link_versioned(&t, "missing.c", source, script, &flags).unwrap_err();
    assert!(error.contains("foo: undefined version: V2"), "{error}");
}

#[test]
fn symver_definition_needs_a_declared_version() {
    let Some(t) = versioning_fixture() else { return };
    let source = "int foo_v3(void) { return 3; }\n\
        __asm__(\".symver foo_v3,foo@@VER_X\");\n\
        int bar(void) { return 10; }\n";
    // Neither a script lacking the node nor no script at all declares VER_X.
    for (name, script) in [("node.c", "VER_1 { global: bar; };\n"), ("none.c", "")] {
        let error = link_versioned(&t, name, source, script, &[]).unwrap_err();
        assert!(error.contains("version node not found for symbol foo@@VER_X"), "{error}");
    }
}

#[test]
fn unresolved_versioned_references_are_errors_even_when_weak() {
    let Some(t) = versioning_fixture() else { return };
    // A weak reference to foo@VER_NOPE that no input provides cannot become
    // an unversioned import, in a library or an executable.
    let reference = "extern int foo_ref(void) __attribute__((weak));\n\
        __asm__(\".symver foo_ref, foo@VER_NOPE\");\n";
    let library = format!("{reference}int callfoo(void) {{ return foo_ref ? foo_ref() : 7; }}\n");
    let error = link_versioned(&t, "weak.c", &library, "", &[]).unwrap_err();
    assert!(error.contains("undefined symbol: foo@VER_NOPE"), "{error}");
    let strong = library.replace(" __attribute__((weak))", "");
    let error = link_versioned(&t, "strong.c", &strong, "", &[]).unwrap_err();
    assert!(error.contains("undefined reference to `foo@VER_NOPE'"), "{error}");
    let main = t.path("main.c");
    std::fs::write(&main, format!("{reference}int main(void) {{ return foo_ref ? foo_ref() : 7; }}\n")).unwrap();
    let output = with_bald("cc", &t).output_file(t.path("main")).arg(&main).output().unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success() && stderr.contains("undefined symbol: foo@VER_NOPE"), "{stderr}");
}

#[test]
fn default_symver_versions_only_what_the_script_leaves_unversioned() {
    let Some(t) = versioning_fixture() else { return };
    let source = "int foo(void) { return 1; }\nint bar(void) { return 2; }\n";
    let flags = ["-Wl,--default-symver", "-Wl,-soname,libx.so"];
    // The script's `local: *` still hides bar; the soname is not a `global: *`.
    let script = "V1 { global: foo; local: *; };\n";
    assert_eq!(link_versioned(&t, "hidden.c", source, script, &flags).unwrap(), "GLOBAL foo@@V1");
    let script = "V1 { global: foo; };\n";
    assert_eq!(link_versioned(&t, "open.c", source, script, &flags).unwrap(), "GLOBAL bar@@libx.so\nGLOBAL foo@@V1");
}

#[test]
fn one_name_has_one_default_version() {
    let Some(t) = versioning_fixture() else { return };
    let script = "V1 { global: *; };\nV2 { } V1;\n";
    // Two defaults of foo are refused, as GNU ld refuses them.
    let source = "int a(void) { return 1; }\nint b(void) { return 2; }\n\
        __asm__(\".symver a,foo@@V1\");\n__asm__(\".symver b,foo@@V2\");\n";
    let error = link_versioned(&t, "two.c", source, script, &[]).unwrap_err();
    assert!(error.contains("multiple definition of `foo'"), "{error}");
    // Plain bar is bar@@V2's own definition: it folds into bar@@V2 rather
    // than take a second default from the script (GNU ld 2.44 exports
    // bar@@V1 too; GNU ld PRs 33665 and 34550), as in LLD.
    let source = "int bar(void) { return 1; }\n__asm__(\".symver bar, bar@@V2\");\n\
        int callbar(void) { return bar(); }\n";
    assert_eq!(link_versioned(&t, "same.c", source, script, &[]).unwrap(), "GLOBAL bar@@V2\nGLOBAL callbar@@V1");
}

#[test]
fn extern_cpp_patterns_fall_back_to_names_that_do_not_demangle() {
    let Some(t) = versioning_fixture() else { return };
    let source = "int main_api(void) { return 1; }\nint other(void) { return 2; }\n";
    let script = "V { global: extern \"C++\" { main_api; }; local: *; };\n";
    assert_eq!(link_versioned(&t, "plain.c", source, script, &[]).unwrap(), "GLOBAL main_api@@V");
}

#[test]
fn extern_cpp_patterns_match_libiberty_special_names() {
    let Some(t) = versioning_fixture() else { return };
    let source = "namespace ns {\n\
        struct A { virtual ~A(); virtual int f(); };\n\
        struct B : virtual A { int f() override; };\n\
        struct C { virtual int g(); };\n\
        struct D : C, A { int f() override; };\n\
        A::~A() {}\n\
        int A::f() { return 1; }\n\
        int B::f() { return 2; }\n\
        int C::g() { return 3; }\n\
        int D::f() { return 4; }\n\
        }\n\
        int helper() { return 0; }\n";
    // Spelled as GNU ld's demangler spells them (`vtable for X`, not
    // `{vtable(X)}`), so GNU ld exports exactly these.
    let script = "V1 { global: extern \"C++\" {\n\
        \"vtable for ns::A\"; \"typeinfo for ns::A\"; \"typeinfo name for ns::A\";\n\
        \"VTT for ns::B\"; \"virtual thunk to ns::B::f()\";\n\
        \"non-virtual thunk to ns::D::f()\"; ns::A::*;\n\
        }; local: *; };\n";
    assert_eq!(
        link_versioned(&t, "special.cc", source, script, &[]).unwrap(),
        "GLOBAL _ZN2ns1A1fEv@@V1\nGLOBAL _ZN2ns1AD0Ev@@V1\nGLOBAL _ZN2ns1AD1Ev@@V1\n\
         GLOBAL _ZN2ns1AD2Ev@@V1\nGLOBAL _ZThn8_N2ns1D1fEv@@V1\nGLOBAL _ZTv0_n32_N2ns1B1fEv@@V1\n\
         WEAK _ZTIN2ns1AE@@V1\nWEAK _ZTSN2ns1AE@@V1\nWEAK _ZTTN2ns1BE@@V1\nWEAK _ZTVN2ns1AE@@V1"
    );
}

/// `.symtab` binding/visibility of `name` and the table's `sh_info`.
fn symtab_binding(path: &std::path::Path, name: &str) -> (String, String, usize, usize) {
    let symbols = readelf_stdout(&["-sW"], path);
    let symtab = symbols.split("Symbol table '.symtab'").nth(1).unwrap_or_else(|| panic!("no .symtab:\n{symbols}"));
    let line = symtab
        .lines()
        .find(|line| line.split_whitespace().nth(7) == Some(name))
        .unwrap_or_else(|| panic!("{name} missing:\n{symtab}"));
    let fields: Vec<&str> = line.split_whitespace().collect();
    let index: usize = fields[0].trim_end_matches(':').parse().unwrap();
    let sections = readelf_stdout(&["-SW"], path);
    let info = sections
        .lines()
        .find(|line| line.contains(" .symtab "))
        .and_then(|line| line.split_whitespace().rev().nth(1)?.parse().ok())
        .unwrap();
    (fields[4].to_owned(), fields[5].to_owned(), index, info)
}

#[test]
fn hidden_and_script_local_definitions_follow_driver_binding_policy() {
    let Some(t) = versioning_fixture() else { return };
    let source = "__attribute__((visibility(\"hidden\"))) int hid(void) { return 1; }\n\
        __attribute__((visibility(\"internal\"))) int intern(void) { return 2; }\n\
        __attribute__((visibility(\"protected\"))) int prot(void) { return 3; }\n\
        int loc1(void) { return 4; }\n\
        int pub(void) { return hid() + intern() + prot() + loc1(); }\n\
        int main(void) { return pub() - 10; }\n";
    let object = compile_with(&t, "cc", &["-fPIC", "-O0"], "local.c", source);
    let script = t.write("local.map", "V1 { global: pub; main; local: loc*; };\n");
    let script = format!("-Wl,--version-script={}", script.display());
    for lld in [false, true] {
        for (output, extra, local_hidden) in [
            ("pie.exe", &["-pie"][..], true),
            ("exec.exe", &["-no-pie"][..], lld),
            ("exported.exe", &["-no-pie", "-Wl,--export-dynamic"][..], true),
            ("liblocal.so", &["-shared"][..], true),
        ] {
            let path = t.path(output);
            personality_driver(&t, "cc", lld)
                .args(extra)
                .output_file(&path)
                .arg(&object)
                .arg(&script)
                .arg("-Wl,--emit-relocs")
                .checked_as("link");
            // GNU keeps these definitions global in plain ET_EXEC. This fixture's
            // PLT32-called targets localize in PIE/shared/exported outputs; unused
            // and address-only PIE definitions have separate strict GNU controls.
            for (name, binding) in [
                ("hid", if local_hidden { "LOCAL" } else { "GLOBAL" }),
                ("intern", if local_hidden { "LOCAL" } else { "GLOBAL" }),
                ("loc1", "LOCAL"),
                ("prot", "GLOBAL"),
                ("pub", "GLOBAL"),
                ("main", "GLOBAL"),
            ] {
                let (bound, visibility, index, info) = symtab_binding(&path, name);
                assert_eq!(bound, binding, "lld={lld} {output}: {name}");
                let expected_visibility = match name {
                    "hid" if lld || !local_hidden => "HIDDEN",
                    "intern" if lld || !local_hidden => "INTERNAL",
                    "prot" => "PROTECTED",
                    _ => "DEFAULT",
                };
                assert_eq!(visibility, expected_visibility, "lld={lld} {output}: {name}");
                assert_eq!(index < info, binding == "LOCAL", "{output}: {name} at {index}, sh_info {info}");
            }
            // --emit-relocs records still name the symbols they did.
            let relocations = readelf_stdout(&["-rW"], &path);
            for name in ["hid", "intern", "loc1", "prot"] {
                assert!(
                    relocations.lines().any(|line| line.contains(&format!(" {name} - 4"))),
                    "{output}: no relocation names {name}:\n{relocations}"
                );
            }
            if output.ends_with(".exe") {
                assert_eq!(run(&path).status.code(), Some(0));
            }
        }
    }
    // A relocatable output keeps them global for the next link.
    for lld in [false, true] {
        let relocatable = t.path("local.r.o");
        Command::new(personality_linker(&t, lld))
            .args(["-flavor", if lld { "ld.lld" } else { "ld.bfd" }, "-r", "-o"])
            .arg(&relocatable)
            .arg(&object)
            .checked_output();
        assert_eq!(symtab_binding(&relocatable, "hid").0, "GLOBAL");
    }
}

#[test]
fn relocatable_links_keep_unprovided_versioned_references() {
    let Some(t) = versioning_fixture() else { return };
    // glibc compat pinning: `ld -r` leaves memcpy@GLIBC_2.2.5 undefined for
    // the final link to bind, as GNU ld and lld do.
    let source = "#include <string.h>\n\
        __asm__(\".symver memcpy, memcpy@GLIBC_2.2.5\");\n\
        void *cp(void *d, const void *s, size_t n) { return memcpy(d, s, n); }\n\
        int main(void) { char b[3]; return cp(b, \"ok\", 3) == b ? 0 : 1; }\n";
    let object = cc_pic(&t, "pin.c", source);
    let relocated = t.path("pin-r.o");
    bald_ld().arg("-r").input_output(&object, &relocated).checked_output();
    let symbols = readelf_stdout(&["-sW"], &relocated);
    assert!(symbols.lines().any(|line| line.contains(" UND ") && line.ends_with(" memcpy@GLIBC_2.2.5")), "{symbols}");
    let exe = t.path("pin");
    with_bald("cc", &t).output_file(&exe).arg(&relocated).checked_output();
    assert!(run(&exe).status.success());
    // A shared library still cannot import it unversioned, even when told
    // to ignore unresolved symbols: ld and lld refuse it too.
    let error = link_versioned(
        &t,
        "ignored.c",
        "#include <string.h>\n\
         __asm__(\".symver memcpy, memcpy@GLIBC_NOPE\");\n\
         void *cp(void *d, const void *s, size_t n) { return memcpy(d, s, n); }\n",
        "",
        &["-nostdlib", "-Wl,--unresolved-symbols=ignore-all"],
    )
    .unwrap_err();
    assert!(error.contains("undefined reference to `memcpy@GLIBC_NOPE'"), "{error}");
}

#[test]
fn version_script_nodes_inherit_across_files() {
    let Some(t) = versioning_fixture() else { return };
    // The scripts merge before their nodes are checked, as in GNU ld and
    // lld: VER_2 in the second file may name VER_1 from the first.
    let second = t.write("second.map", "VER_2 { global: f2; } VER_1;\n");
    let flag = format!("-Wl,--version-script={}", second.display());
    let symbols = link_versioned(
        &t,
        "inherit.c",
        "int f1(void) { return 1; }\nint f2(void) { return 2; }\n",
        "VER_1 { global: f1; local: *; };\n",
        &[&flag],
    )
    .unwrap();
    assert!(symbols.contains("GLOBAL f1@@VER_1"), "{symbols}");
    assert!(symbols.contains("GLOBAL f2@@VER_2"), "{symbols}");
    let readelf = readelf_stdout(&["-VW"], &t.path("inherit.c.so"));
    assert!(readelf.contains("Parent 1: VER_1"), "{readelf}");
}

#[test]
fn compat_symver_replaces_the_plain_definition() {
    let Some(t) = versioning_fixture() else { return };
    // glibc's compat_symbol: `.symver foo,foo@V1` leaves foo beside foo@V1.
    // GNU ld makes foo foo@V1 whatever the script says (lld exports
    // foo@@V2 too when the script binds foo to V2).
    let source = "int foo(void) { return 1; }\n\
        __asm__(\".symver foo, foo@V1\");\n\
        int bar(void) { return 2; }\n";
    for (name, script, want) in [
        ("bound.c", "V1 { global: foo; bar; local: *; };", "GLOBAL bar@@V1\nGLOBAL foo@V1"),
        ("unbound.c", "V1 { global: bar; };", "GLOBAL bar@@V1\nGLOBAL foo@V1"),
        ("elsewhere.c", "V2 { global: foo; }; V1 { global: bar; };", "GLOBAL bar@@V1\nGLOBAL foo@V1"),
    ] {
        assert_eq!(link_versioned(&t, name, source, script, &[]).unwrap(), want, "{script}");
    }
}

#[test]
fn compat_symver_distinguishes_weak_and_strong_definitions_at_one_address() {
    let Some(t) = versioning_fixture() else { return };
    // The i386 glibc build exports weak open64 in the original node and a
    // strong compatibility alias in the next. sotruss needs the plain name.
    let map = t.write(
        "lib.map",
        "V1 { global: open64; inverse; both_weak; local: *; };\n\
         V2 { global: open64; inverse; both_weak; } V1;\n",
    );
    let source = ".text\n\
        .weak open64, inverse_compat, both_weak, weak_compat\n\
        .globl open_compat, inverse\n\
        .symver open_compat, open64@V2\n\
        .symver inverse_compat, inverse@V2\n\
        .symver weak_compat, both_weak@V2\n\
        open64: open_compat: ret\n\
        inverse: inverse_compat: ret\n\
        both_weak: weak_compat: ret\n";
    let library = t.path("libcompat.so");
    for (flag, emulation) in [("-m32", "elf_i386"), ("-m64", "elf_x86_64")] {
        let object = compile_with(&t, "cc", &[flag], "aliases.s", source);
        let user = compile_with(&t, "cc", &[flag], "user.s", ".text\ncall open64@PLT\ncall inverse@PLT\n");
        for lld in [false, true] {
            let linker = personality_linker(&t, lld);
            checked(
                Command::new(&linker)
                    .args(["-m", emulation, "-shared", "--gc-sections", "--version-script"])
                    .arg(&map)
                    .arg(&object)
                    .output_file(&library),
            );
            let weak = if lld { "WEAK both_weak@@V1\n" } else { "" };
            assert_eq!(
                dynsym_defined(&library),
                format!(
                    "GLOBAL inverse@@V1\nGLOBAL open64@V2\n{weak}WEAK both_weak@V2\nWEAK inverse@V2\nWEAK open64@@V1"
                ),
                "{emulation}, lld={lld}"
            );
            checked(
                Command::new(linker)
                    .args(["-m", emulation, "-shared", "-z", "defs"])
                    .args([&user, &library])
                    .output_file(t.path("user.so")),
            );
        }
    }
}

/// A foo that is not foo@V1's own definition stays itself: GNU ld only
/// hides it from the exports when the script lists foo under V1, and calls
/// to foo still reach it (lld rebinds them to foo@V1).
#[test]
fn compat_symver_keeps_a_different_plain_definition() {
    let Some(t) = versioning_fixture() else { return };
    let old = cc_pic(&t, "old.c", "int foo_old(void) { return 1; }\n__asm__(\".symver foo_old, foo@V1\");\n");
    let new = cc_pic(&t, "new.c", "int foo(void) { return 2; }\nint callfoo(void) { return foo(); }\n");
    let main = t.path("main.c");
    std::fs::write(&main, "int callfoo(void);\nint main(void) { return callfoo(); }\n").unwrap();
    for (script, want) in [
        ("V1 { global: foo; callfoo; local: *; };", "GLOBAL callfoo@@V1\nGLOBAL foo@V1"),
        ("V1 { global: *; };", "GLOBAL callfoo@@V1\nGLOBAL foo@@V1\nGLOBAL foo@V1\nGLOBAL foo_old@@V1"),
    ] {
        let map = t.write("v.map", script);
        let library = t.path("libv.so");
        checked(
            driver_output(&t, "cc", &["-shared"], &library)
                .args([&old, &new])
                .arg(format!("-Wl,--version-script={}", map.display())),
        );
        assert_eq!(dynsym_defined(&library), want, "{script}");
        let ran = run_against(&t, &main, "v");
        assert_eq!(ran.status.code(), Some(2), "{script}: callfoo reached foo@V1");
    }
}

/// `-r` leaves names as they came, as GNU ld does: a reference to foo stays
/// undefined beside foo@@V2, so GNU ld can link the output (a defined foo
/// there would be a second definition of foo).
#[test]
fn relocatable_link_keeps_a_reference_beside_its_default_version() {
    let Some(t) = versioning_fixture() else { return };
    let v2 = cc_pic(&t, "v2.c", "int foo_v2(void) { return 2; }\n__asm__(\".symver foo_v2, foo@@V2\");\n");
    let user = cc_pic(&t, "user.c", "int foo(void);\nint c2(void) { return foo(); }\n");
    let partial = t.path("partial.o");
    checked(bald_ld().args(["-r", "-o"]).arg(&partial).args([&v2, &user]));
    let symbols = readelf_stdout(&["-sW"], &partial);
    let foo: Vec<String> = symbols
        .lines()
        .filter_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            (fields.len() >= 8 && fields[7].starts_with("foo")).then(|| format!("{} {}", fields[6], fields[7]))
        })
        .collect();
    assert!(foo.iter().any(|s| s == "UND foo"), "{symbols}");
    assert!(!foo.iter().any(|s| s.ends_with(" foo") && !s.starts_with("UND")), "{symbols}");
    let map = t.write("v2.map", "V2 { global: *; };");
    // Each linker takes the partial link, GNU ld included when installed.
    let mut linkers = vec![bald_bfd_executable()];
    if Command::new("ld.bfd").arg("--version").output().is_ok() {
        linkers.push(PathBuf::from("ld.bfd"));
    }
    for linker in linkers {
        checked(
            Command::new(&linker)
                .args(["-shared", "-o"])
                .arg(t.path("final.so"))
                .arg(&partial)
                .arg(format!("--version-script={}", map.display())),
        );
    }
}

fn dynsym_defined(library: &Path) -> String {
    let symbols = readelf_stdout(&["--dyn-syms", "-W"], library);
    let mut defined: Vec<String> = symbols
        .lines()
        .filter_map(|line| {
            let fields: Vec<&str> = line.split_whitespace().collect();
            (fields.len() >= 8 && fields[6] != "UND" && fields[6] != "ABS" && fields[6] != "Ndx")
                .then(|| format!("{} {}", fields[4], fields[7]))
        })
        .collect();
    defined.sort();
    defined.join("\n")
}
