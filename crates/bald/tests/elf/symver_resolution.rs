#![cfg(not(windows))]

use bald_test_support_base::elf_core::{TestDir, elf_x86_64_host, run};
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_base::{bald_as, bald_bfd_executable};
use bald_test_support_drivers::{CheckedCommand, uncached};
use bald_test_support_host_tools::skip_unless;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn link(t: &TestDir, objects: &[&Path], flags: &[&str]) -> (PathBuf, Output) {
    link_with(t, &bald_bfd_executable(), objects, flags)
}

fn link_with(t: &TestDir, linker: &Path, objects: &[&Path], flags: &[&str]) -> (PathBuf, Output) {
    let output = t.path("linked");
    let result = uncached(linker).arg("--no-fork").args(flags).args(objects).arg("-o").arg(&output).output().unwrap();
    (output, result)
}

fn linked(t: &TestDir, objects: &[&Path], flags: &[&str]) -> PathBuf {
    let (path, result) = link(t, objects, flags);
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    path
}

fn entry(t: &mut TestDir, versioned: bool) -> PathBuf {
    t.object(
        "entry.s",
        &format!(
            ".text\n.globl _start\n_start: call requested; mov %eax,%edi; mov $60,%eax; syscall\n{}",
            if versioned { ".symver requested,foo@V1\n" } else { ".set requested,foo\n" },
        ),
    )
}

fn definition(t: &mut TestDir, name: &str, binding: &str, version: &str, value: u8) -> PathBuf {
    t.object(
        name,
        &format!(
            ".section .text.{name},\"ax\",@progbits\n.{binding} impl_{value}\n\
             .type impl_{value},@function\nimpl_{value}: mov ${value},%eax; ret\n\
             .symver impl_{value},foo{version}\n",
        ),
    )
}

#[test]
fn gc_follows_version_aliases_and_their_transitive_references() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let implementation = t.object(
        "implementation.s",
        ".section .text.impl,\"ax\",@progbits\n.globl impl\n.type impl,@function\n\
         impl: jmp helper\n.symver impl,foo@@V1\n\
         .section .text.helper,\"ax\",@progbits\nhelper: mov $42,%eax; ret\n\
         .section .text.unused,\"ax\",@progbits\n.globl unused\nunused: ret\n",
    );
    for versioned in [false, true] {
        let start = entry(&mut t, versioned);
        for threads in ["1", "4"] {
            let width = format!("--threads={threads}");
            let out = linked(&t, &[&start, &implementation], &["--gc-sections", &width]);
            assert_eq!(run(&out).status.code(), Some(42), "versioned={versioned}, threads={threads}");
            assert!(!readelf_stdout(&["-Ws"], &out).contains(" unused"));
        }
    }
}

#[test]
fn default_version_obeys_strong_weak_and_first_definition_precedence() {
    skip_unless!(elf_x86_64_host());
    for (version_binding, plain_binding, reverse, expected) in [
        ("globl", "weak", false, 42),
        ("globl", "weak", true, 42),
        ("weak", "globl", false, 7),
        ("weak", "globl", true, 7),
        ("weak", "weak", false, 42),
        ("weak", "weak", true, 7),
    ] {
        let mut t = TestDir::new();
        let start = entry(&mut t, false);
        let version = definition(&mut t, "version.s", version_binding, "@@V1", 42);
        let plain =
            t.object("plain.s", &format!(".text\n.{plain_binding} foo\n.type foo,@function\nfoo: mov $7,%eax; ret\n"));
        let objects = if reverse { [&start, &plain, &version] } else { [&start, &version, &plain] };
        for flags in [&[][..], &["--gc-sections"][..]] {
            let out = linked(&t, &objects.map(PathBuf::as_path), flags);
            assert_eq!(
                run(&out).status.code(),
                Some(expected),
                "{version_binding}, {plain_binding}, reverse={reverse}"
            );
        }
    }
}

#[test]
fn default_version_rejects_duplicate_strong_aliases() {
    skip_unless!(elf_x86_64_host());
    for explicit in [false, true] {
        let mut t = TestDir::new();
        let start = entry(&mut t, explicit);
        let version = definition(&mut t, "version.s", "globl", "@@V1", 42);
        let other = if explicit {
            definition(&mut t, "other.s", "globl", "@V1", 7)
        } else {
            t.object("other.s", ".text\n.globl foo\n.type foo,@function\nfoo: mov $7,%eax; ret\n")
        };
        for reverse in [false, true] {
            let objects = if reverse { [&start, &other, &version] } else { [&start, &version, &other] };
            let (_, result) = link(&t, &objects.map(PathBuf::as_path), &[]);
            assert!(!result.status.success(), "accepted duplicate strong foo definitions");
            let error = String::from_utf8_lossy(&result.stderr);
            assert!(error.contains("foo") && error.contains("version.o") && error.contains("other.o"), "{error}");
            let out = linked(&t, &objects.map(PathBuf::as_path), &["--allow-multiple-definition"]);
            assert_eq!(run(&out).status.code(), Some(if reverse { 7 } else { 42 }));
        }
    }
}

#[test]
fn hidden_version_alias_stays_local_under_interposition() {
    skip_unless!(elf_x86_64_host());
    for explicit in [false, true] {
        let mut t = TestDir::new();
        let version = definition(&mut t, "version.s", "globl", "@@V1", 42);
        let reference = t.object(
            "reference.s",
            &format!(
                ".text\n.globl probe\n.type probe,@function\nprobe: jmp requested@PLT\n.hidden requested\n{}",
                if explicit { ".symver requested,foo@V1\n" } else { ".set requested,foo\n.hidden foo\n" },
            ),
        );
        let map = t.write("versions.map", "V1 {};\n");
        let library = linked(&t, &[&version, &reference], &["-shared", "--version-script", map.to_str().unwrap()]);
        let symbols = readelf_stdout(&["--dyn-syms", "-W"], &library);
        assert!(!symbols.contains("foo"), "hidden alias escaped into .dynsym:\n{symbols}");
        let main = t.path("main.c");
        std::fs::write(&main, "extern int probe(void); int foo(void) {return 99;} int main(void) {return probe();}\n")
            .unwrap();
        let exe = t.path("main");
        Command::new("cc").arg("-Wl,-E").arg(&main).arg(&library).arg("-o").arg(&exe).checked_output();
        assert_eq!(run(&exe).status.code(), Some(42));
    }
}

#[test]
fn version_alias_cannot_hide_a_tls_type_mismatch() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let version = definition(&mut t, "version.s", "globl", "@@V1", 42);
    let reference = t.object("tls.s", ".text\n.globl _start\n_start: mov foo@tpoff,%eax\n.type foo,@tls_object\n");
    let (_, result) = link(&t, &[&reference, &version], &[]);
    assert!(!result.status.success(), "accepted TLS reference to a non-TLS version definition");
    let error = String::from_utf8_lossy(&result.stderr);
    assert!(error.contains("TLS") && error.contains("mismatch"), "{error}");
}

#[test]
fn competing_version_definitions_preserve_both_tls_constraints() {
    skip_unless!(elf_x86_64_host());
    for default_tls in [false, true] {
        let mut t = TestDir::new();
        let normal = definition(&mut t, "normal.s", "globl", if default_tls { "@V1" } else { "@@V1" }, 42);
        let tls = t.object(
            "tls.s",
            &format!(
                ".section .tdata,\"awT\",@progbits\n.weak storage\n\
                 .type storage,@tls_object\nstorage: .long 7\n.symver storage,foo{}V1\n",
                if default_tls { "@@" } else { "@" },
            ),
        );
        let map = t.write("versions.map", "V1 {};\n");
        for objects in [[normal.as_path(), tls.as_path()], [tls.as_path(), normal.as_path()]] {
            let (_, result) = link(&t, &objects, &["-shared", "--version-script", map.to_str().unwrap()]);
            assert!(!result.status.success(), "accepted incompatible versioned TLS definitions");
            let error = String::from_utf8_lossy(&result.stderr);
            assert!(
                error.contains("TLS")
                    && error.contains("mismatch")
                    && error.contains("tls.o")
                    && error.contains("normal.o"),
                "{error}"
            );
        }
    }
}

#[test]
fn explicit_and_default_definitions_of_one_version_obey_gnu_precedence() {
    skip_unless!(elf_x86_64_host());
    for (default_binding, explicit_binding, reverse, expected) in [
        ("globl", "weak", false, 42),
        ("globl", "weak", true, 42),
        ("weak", "globl", false, 7),
        ("weak", "globl", true, 7),
        ("weak", "weak", false, 42),
        ("weak", "weak", true, 7),
    ] {
        let mut t = TestDir::new();
        let default = definition(&mut t, "default.s", default_binding, "@@V1", 42);
        let explicit = definition(&mut t, "explicit.s", explicit_binding, "@V1", 7);
        let independent = default_binding == "weak" && explicit_binding == "weak" && reverse;
        for requested_version in [false, true] {
            let start = entry(&mut t, requested_version);
            let objects = if reverse { [&start, &explicit, &default] } else { [&start, &default, &explicit] };
            for flags in [&[][..], &["--gc-sections"][..]] {
                let out = linked(&t, &objects.map(PathBuf::as_path), flags);
                assert_eq!(
                    run(&out).status.code(),
                    Some(if independent && !requested_version { 42 } else { expected }),
                    "{default_binding}, {explicit_binding}, reverse={reverse}, versioned={requested_version}"
                );
            }
        }
        // The winning body must also be exported under its default version,
        // including when it came from the single-@ spelling.
        let map = t.write("versions.map", "V1 {};\n");
        let objects = if reverse { [&explicit, &default] } else { [&default, &explicit] };
        let library =
            linked(&t, &objects.map(PathBuf::as_path), &["-shared", "--version-script", map.to_str().unwrap()]);
        let symbols = readelf_stdout(&["--dyn-syms", "-W"], &library);
        assert_eq!(symbols.matches(" foo@@V1").count(), 1, "{symbols}");
        assert_eq!(symbols.matches(" foo@V1").count(), usize::from(independent), "{symbols}");
        let main = t.path("main.c");
        std::fs::write(&main, "extern int foo(void); int main(void) {return foo();}\n").unwrap();
        let exe = t.path("main");
        Command::new("cc").arg(&main).arg(&library).arg("-o").arg(&exe).checked_output();
        assert_eq!(run(&exe).status.code(), Some(if independent { 42 } else { expected }));
    }
}

#[test]
fn plain_definitions_before_and_after_a_weak_default_bind_in_order() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let default = definition(&mut t, "default.s", "weak", "@@V1", 42);
    for explicit_binding in ["globl", "weak"] {
        let explicit = definition(&mut t, "explicit.s", explicit_binding, "@V1", 7);
        let plain = t.object("plain.s", ".text\n.globl foo\n.type foo,@function\nfoo: mov $11,%eax; ret\n");
        for versioned in [false, true] {
            let start = entry(&mut t, versioned);
            let out = linked(&t, &[&start, &plain, &default, &explicit], &[]);
            assert_eq!(
                run(&out).status.code(),
                Some(if !versioned {
                    11
                } else if explicit_binding == "weak" {
                    42
                } else {
                    7
                })
            );
            // Installing the default before the other definitions makes all
            // its aliases compete, including a later plain winner.
            let objects: [&Path; 4] = [&start, &default, &explicit, &plain];
            if explicit_binding == "globl" {
                let (_, result) = link(&t, &objects, &[]);
                assert!(!result.status.success(), "accepted conflicting strong aliases");
                let out = linked(&t, &objects, &["--allow-multiple-definition"]);
                assert_eq!(run(&out).status.code(), Some(7));
            } else {
                let out = linked(&t, &objects, &["--gc-sections"]);
                assert_eq!(run(&out).status.code(), Some(11));
            }
        }
    }
}

#[test]
fn lld_keeps_explicit_and_default_definitions_independent() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let linker = bald_as(t.dir.path(), "ld.lld");
    let default = definition(&mut t, "default.s", "globl", "@@V1", 42);
    let explicit = definition(&mut t, "explicit.s", "globl", "@V1", 7);
    for versioned in [false, true] {
        let start = entry(&mut t, versioned);
        let (out, result) = link_with(&t, &linker, &[&start, &default, &explicit], &[]);
        assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
        assert_eq!(run(&out).status.code(), Some(if versioned { 7 } else { 42 }));
    }
}

#[test]
fn muldefs_allows_two_default_versions_and_keeps_input_order() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let first = definition(&mut t, "first.s", "globl", "@@V1", 42);
    let second = definition(&mut t, "second.s", "globl", "@@V2", 7);
    let start = entry(&mut t, false);
    for reverse in [false, true] {
        let objects = if reverse { [&start, &second, &first] } else { [&start, &first, &second] };
        let out = linked(&t, &objects.map(PathBuf::as_path), &["--allow-multiple-definition"]);
        assert_eq!(run(&out).status.code(), Some(if reverse { 7 } else { 42 }));
    }
}

#[test]
fn version_definition_orders_match_gnu_ld() {
    skip_unless!(elf_x86_64_host());
    let Ok(version) = Command::new("ld").arg("--version").output() else {
        eprintln!("skipping: GNU ld required for version-binding differential cases");
        return;
    };
    skip_unless!(
        String::from_utf8_lossy(&version.stdout).starts_with("GNU ld"),
        "skipping: GNU ld required for version-binding differential cases"
    );
    let mut t = TestDir::new();
    let start = t.object("checksum.s", ".text\n.globl _start\n_start: call foo\n mov %eax,%ebx\n shl $4,%ebx\n call version_ref\n add %eax,%ebx\n mov %ebx,%edi\n mov $60,%eax\n syscall\n.symver version_ref,foo@V1\n");
    let defaults = [
        definition(&mut t, "default-strong.s", "globl", "@@V1", 2),
        definition(&mut t, "default-weak.s", "weak", "@@V1", 2),
    ];
    let explicit = [
        definition(&mut t, "explicit-strong.s", "globl", "@V1", 3),
        definition(&mut t, "explicit-weak.s", "weak", "@V1", 3),
    ];
    let plain = [
        t.object("plain-strong.s", ".text\n.globl foo\nfoo: mov $5,%eax; ret\n"),
        t.object("plain-weak.s", ".text\n.weak foo\nfoo: mov $5,%eax; ret\n"),
    ];
    let reference = t.path("reference");
    for default in &defaults {
        for explicit in &explicit {
            for plain in [None, Some(&plain[0]), Some(&plain[1])] {
                let permutations: &[&[usize]] = if plain.is_some() {
                    &[&[0, 1, 2], &[0, 2, 1], &[1, 0, 2], &[1, 2, 0], &[2, 0, 1], &[2, 1, 0]]
                } else {
                    &[&[0, 1], &[1, 0]]
                };
                let mut definitions = vec![default.as_path(), explicit.as_path()];
                definitions.extend(plain.map(PathBuf::as_path));
                for order in permutations {
                    let objects: Vec<&Path> =
                        std::iter::once(start.as_path()).chain(order.iter().map(|&index| definitions[index])).collect();
                    for flags in [&[][..], &["--allow-multiple-definition"][..]] {
                        let expected =
                            Command::new("ld").args(flags).args(&objects).arg("-o").arg(&reference).output().unwrap();
                        let (actual, result) = link(&t, &objects, flags);
                        assert_eq!(
                            result.status.success(),
                            expected.status.success(),
                            "{objects:?} {flags:?}: {}",
                            String::from_utf8_lossy(&result.stderr)
                        );
                        if expected.status.success() {
                            assert_eq!(
                                run(&actual).status.code(),
                                run(&reference).status.code(),
                                "{objects:?} {flags:?}"
                            );
                        }
                    }
                }
            }
        }
    }
}

/// A wrapper that keeps its own `foo` to itself reaches the library's with `.symver requested, foo@V1`. Bald took that
/// for the wrapper's `foo` in GNU mode where the version is the library's default, so that the wrapper called itself
/// forever. An executable's `foo` that other modules see still stands in for it: at link time in GNU ld, and in LLD's
/// output when the loader looks `foo@V1` up.
#[test]
fn a_private_definition_does_not_take_a_versioned_reference_from_its_library() {
    skip_unless!(elf_x86_64_host());
    let mut t = TestDir::new();
    let real = definition(&mut t, "real.s", "globl", "@@V1", 42);
    let node = t.write("versions.map", "V1 {};\n");
    let built = linked(&t, &[&real], &["-shared", "-soname", "libreal.so", "--version-script", node.to_str().unwrap()]);
    let provider = t.path("libreal.so");
    std::fs::rename(built, &provider).unwrap();
    let local = t.write("local.map", "{ global: _star*; prob*; local: *; };\n");
    let named = t.write("named.map", "W1 { global: *; local: f*; };\n");
    let (local, named) = (local.to_str().unwrap(), named.to_str().unwrap());
    let plain = |t: &mut TestDir, name: &str, visibility: &str| {
        t.object(name, &format!(".text\n.globl foo\n{visibility}\n.type foo,@function\nfoo: mov $7,%eax; ret\n"))
    };
    let public = plain(&mut t, "public.s", "");
    let protected = plain(&mut t, "protected.s", ".protected foo");
    let hidden = plain(&mut t, "hidden.s", ".hidden foo");
    let archive = t.path("libwrap.a");
    Command::new("ar").arg("rcs").arg(&archive).arg(&public).checked_output();
    let start = entry(&mut t, true);
    let plain_use = t.object("plain-use.s", ".data\n.quad foo\n");
    let probe = t.object("probe.s", ".text\n.globl probe\nprobe: jmp requested@PLT\n.symver requested,foo@V1\n");
    let loader =
        ["--dynamic-linker", "/lib64/ld-linux-x86-64.so.2", "-rpath", provider.parent().unwrap().to_str().unwrap()];
    for (own, flags, expected) in [
        (&public, &[][..], 7),
        (&public, &["--version-script", local], 42),
        (&public, &["--version-script", named], 42),
        // Exported, so the loader takes it for `foo@V1`.
        (&protected, &[], 7),
        (&protected, &["--version-script", local], 42),
        (&hidden, &[], 42),
        (&archive, &["--exclude-libs", "ALL"], 42),
        (&archive, &["--exclude-libs", "libwrap.a"], 42),
        (&archive, &["--version-script", local], 42),
    ] {
        for (lld, linker) in [(false, bald_bfd_executable()), (true, bald_as(provider.parent().unwrap(), "ld.lld"))] {
            let mut inputs = vec![start.as_path()];
            // Loads the archive's member.
            inputs.extend((own == &archive).then_some(plain_use.as_path()));
            inputs.extend([own.as_path(), provider.as_path()]);
            let mut arguments = loader.to_vec();
            arguments.extend(["-pie", "-z", "notext"]);
            arguments.extend(flags);
            let (exe, result) = link_with(&t, &linker, &inputs, &arguments);
            assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
            assert_eq!(run(&exe).status.code(), Some(expected), "{own:?} {flags:?} lld={lld}");
            let imported = readelf_stdout(&["-rW"], &exe).contains("foo@V1");
            assert_eq!(imported, lld || own != &public || !flags.is_empty(), "{own:?} {flags:?} lld={lld}");
            // The same in a library, where even an exported `foo` has no such version.
            inputs[0] = &probe;
            let (library, result) = link_with(&t, &linker, &inputs, &[&["-shared", "-z", "notext"], flags].concat());
            assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
            let relocations = readelf_stdout(&["-rW"], &library);
            assert!(relocations.contains("foo@V1"), "{own:?} {flags:?} lld={lld}\n{relocations}");
        }
    }
    // GNU ld also takes an archive's name without `.a`.
    let inputs = [start.as_path(), &plain_use, &archive, &provider];
    let exe = linked(&t, &inputs, &[&loader[..], &["-pie", "-z", "notext", "--exclude-libs", "libwrap"]].concat());
    assert_eq!(run(&exe).status.code(), Some(42));
}

/// A program's variable `foo` does not stand in for a library's function `foo@V1`, as in GNU ld. Bald made the call go to
/// the variable.
#[test]
fn a_variable_does_not_take_a_versioned_reference_from_a_library_function() {
    skip_unless!(elf_x86_64_host());
    let mut t = TestDir::new();
    let real = definition(&mut t, "real.s", "globl", "@@V1", 42);
    let node = t.write("versions.map", "V1 {};\n");
    let built = linked(&t, &[&real], &["-shared", "-soname", "libreal.so", "--version-script", node.to_str().unwrap()]);
    let provider = t.path("libreal.so");
    std::fs::rename(built, &provider).unwrap();
    let start = entry(&mut t, true);
    let common = t.object("common.s", ".comm foo,8,8\n");
    let data = t.object("data.s", ".data\n.globl foo\n.type foo,@object\n.size foo,8\nfoo: .quad 0\n");
    // A definition without a type does, as in GNU ld.
    let bare = t.object("bare.s", ".text\n.globl foo\nfoo: mov $7,%eax; ret\n");
    let loader =
        ["--dynamic-linker", "/lib64/ld-linux-x86-64.so.2", "-rpath", provider.parent().unwrap().to_str().unwrap()];
    for (own, expected) in [(&common, 42), (&data, 42), (&bare, 7)] {
        for flags in [&[][..], &["-pie"]] {
            for inputs in [[start.as_path(), own, &provider], [&provider, own, &start]] {
                let exe = linked(&t, &inputs, &[&loader[..], flags].concat());
                assert_eq!(run(&exe).status.code(), Some(expected), "{own:?} {flags:?}");
                assert_eq!(readelf_stdout(&["-rW"], &exe).contains("foo@V1"), expected == 42, "{own:?} {flags:?}");
            }
        }
    }
}
