#![cfg(not(windows))]
use crate::support::script;
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::readelf_stdout;
use bald_test_support_drivers::{CheckedCommand, uncached};
use std::path::Path;
use std::process::Command;

fn link(t: &TestDir, name: &str, objects: &[&Path], flags: &[&str]) -> std::path::PathBuf {
    let path = t.path(name);
    uncached(bald_bfd_executable())
        .args(["--no-fork", "--threads=2"])
        .args(flags)
        .args(objects)
        .output_file(&path)
        .checked_output();
    path
}
#[test]
fn forced_dso_roots_follow_gc_and_as_needed_selection() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let a = t.object("a.s", ".globl foo\n.type foo,@function\nfoo: ret\n");
    let v = script(&t, "a.map", "VA { global: foo; local: *; };");
    let lib = link(&t, "libA.so", &[&a], &["-shared", "-soname", "libA.so", &v]);
    let main = t.object("main.s", ".globl _start\n_start: ret\n");
    for kind in ["-shared", "-pie", "-no-pie"] {
        for gc in [false, true] {
            for root in ["--undefined=foo", "--require-defined=foo"] {
                let mut flags = vec![kind, root];
                if gc {
                    flags.push("--gc-sections");
                }
                let out = link(&t, "out", &[&main, &lib], &flags);
                let syms = readelf_stdout(&["--dyn-syms", "-W"], &out);
                assert!(syms.contains("foo@VA"), "{syms}");
            }
        }
    }
    // `-u foo` is a reference of its own: the --as-needed library defining
    // it is needed (GNU ld PR 32816).
    for gc in [false, true] {
        let mut flags = vec!["-shared", "--as-needed", "-u", "foo"];
        if gc {
            flags.push("--gc-sections");
        }
        let out = link(&t, "kept", &[&main, &lib], &flags);
        let dynamic = readelf_stdout(&["-dW"], &out);
        assert!(dynamic.contains("[libA.so]"), "{dynamic}");
    }
}

#[test]
fn an_earlier_object_answers_a_request_before_an_as_needed_library() {
    // Bald kept the library though the program had its own `foo`, so the
    // program needed a library it had no use for (GNU ld 2.44 drops it).
    // An object after the library is too late, as for any reference.
    let Some(mut t) = TestDir::x86_64() else { return };
    let source = ".globl foo\n.type foo,@function\nfoo: ret\n";
    let a = t.object("a.s", source);
    let lib = link(&t, "libA.so", &[&a], &["-shared", "-soname", "libA.so"]);
    let main = t.object("main.s", ".globl _start\n_start: ret\n");
    for definition in [source.to_owned(), source.replace(".globl", ".weak"), ".comm foo,8,8\n".to_owned()] {
        let own = t.object("own.s", &definition);
        for (inputs, needed) in [([&main, &own, &lib], false), ([&main, &lib, &own], true)] {
            for kind in ["-pie", "-shared"] {
                let out = link(&t, "out", &inputs.map(|input| input.as_path()), &[kind, "--as-needed", "-u", "foo"]);
                let dynamic = readelf_stdout(&["-dW"], &out);
                assert_eq!(dynamic.contains("[libA.so]"), needed, "{definition} {inputs:?} {kind}: {dynamic}");
            }
        }
    }
}

#[test]
fn a_request_acts_as_an_object_before_all_other_inputs_would() {
    // Bald passed over the libraries in front of the first object, and
    // extracted members as if the library that the request keeps were dropped.
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.object("main.s", ".globl _start\n_start: ret\n");
    let reference = t.object("reference.s", ".text\ncall foo@PLT\n");
    let foo = t.object("foo.s", ".globl foo\n.type foo,@function\nfoo: jmp bar@PLT\n");
    let bar = t.object("bar.s", ".globl bar\n.type bar,@function\nbar: ret\n");
    let own = t.object("own.s", ".globl foo,own\n.type foo,@function\nfoo: ret\nown: ret\n");
    let first = link(&t, "first.so", &[&foo], &["-shared", "-soname", "first.so"]);
    let second = link(&t, "second.so", &[&foo], &["-shared", "-soname", "second.so"]);
    let archive = t.path("members.a");
    Command::new("ar").arg("rc").arg(&archive).args([&own, &bar]).checked_output();
    for (inputs, needed, member) in [
        (vec![&first, &second, &archive, &main], "[first.so]", "bar"),
        (vec![&main, &first, &archive, &second], "[first.so]", "bar"),
        (vec![&archive, &main, &first, &second], "", "own"),
    ] {
        let inputs: Vec<_> = inputs.into_iter().map(|input| input.as_path()).collect();
        for kind in ["-pie", "-shared"] {
            for request in [true, false] {
                let (flags, inputs) = if request {
                    (vec![kind, "--as-needed", "-u", "foo"], inputs.clone())
                } else {
                    (vec![kind, "--as-needed"], [&[reference.as_path()], &inputs[..]].concat())
                };
                let out = link(&t, "out", &inputs, &flags);
                let dynamic = readelf_stdout(&["-dW"], &out);
                let libraries: Vec<_> = dynamic.lines().filter(|line| line.contains("NEEDED")).collect();
                assert_eq!(libraries.len(), usize::from(!needed.is_empty()), "{inputs:?} {flags:?}: {dynamic}");
                assert!(dynamic.contains(needed), "{inputs:?} {flags:?}: {dynamic}");
                let symbols = readelf_stdout(&["-sW"], &out);
                for name in ["bar", "own"] {
                    let extracted = symbols.lines().any(|line| line.ends_with(&format!(" {name}")));
                    assert_eq!(extracted, name == member, "{inputs:?} {flags:?}: {symbols}");
                }
            }
        }
    }
}

#[test]
fn a_weak_hidden_reference_leaves_an_archives_definition_to_other_references() {
    // GNU ld ignores a library's `foo` once an input refers to it with
    // non-default visibility, so the other object's plain reference
    // extracts the archive's. Bald took the library to answer it, then
    // failed with "hidden symbol `foo' isn't defined".
    let Some(mut t) = TestDir::x86_64() else { return };
    let a = t.object("a.s", ".globl foo\n.type foo,@function\nfoo: mov $9,%eax\nret\n");
    let lib = link(&t, "libA.so", &[&a], &["-shared", "-soname", "libA.so"]);
    let member = t.object("member.s", ".globl foo\n.hidden foo\nfoo: mov $7,%eax\nret\n");
    let archive = t.path("libfoo.a");
    Command::new("ar").arg("rc").arg(&archive).arg(&member).checked_output();
    let plain = t.object("plain.s", ".globl call_foo\ncall_foo: jmp foo\n");
    for visibility in ["hidden", "protected"] {
        let main = t.object(
            "main.s",
            &format!(
                ".weak foo\n.{visibility} foo\n.globl _start\n_start: call foo\nmov %eax,%edi\nmov $60,%eax\nsyscall\n"
            ),
        );
        for inputs in [[&main, &plain, &lib, &archive], [&plain, &lib, &main, &archive]] {
            for as_needed in ["--no-as-needed", "--as-needed"] {
                let flags = [as_needed, "-rpath", "$ORIGIN", "-dynamic-linker", "/lib64/ld-linux-x86-64.so.2"];
                let out = link(&t, "out", &inputs.map(|input| input.as_path()), &flags);
                let status = uncached(&out).status().unwrap();
                assert_eq!(status.code(), Some(7), "{visibility} {as_needed} {inputs:?}");
            }
        }
    }
}

#[test]
fn earlier_script_scoped_plain_definition_stays_separate() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let v = script(&t, "v.map", "VE { global: get; local: *; }; V {};");
    for weak in [false, true] {
        let plain =
            t.object("plain.s", &format!(".data\n.{} foo\nfoo: .long 10\n", if weak { "weak" } else { "globl" }));
        let versioned = t.object("versioned.s", ".data\n.globl impl\nimpl: .long 12\n.symver impl,foo@@V\n");
        let out = link(&t, "out", &[&plain, &versioned], &["-shared", &v]);
        let syms = readelf_stdout(&["--dyn-syms", "-W"], &out);
        assert!(syms.contains("foo@@V"), "{syms}");
        let entry = t.object("entry.s", ".globl _start\n_start: mov foo(%rip),%edi\nmov $60,%eax\nsyscall\n.section .note.GNU-stack,\"\",@progbits\n");
        let executable = link(&t, "exe", &[&entry, &plain, &versioned], &["-static", &v]);
        assert_eq!(Command::new(executable).status().unwrap().code(), Some(10));
    }
}

#[test]
fn dso_references_override_export_dynamic_symver_local_filter() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let a = t.object("a.s", ".globl call_foo\ncall_foo: jmp foo@PLT\n");
    let lib = link(&t, "libA.so", &[&a], &["-shared"]);
    let main = t.object("main.s", ".globl _start,impl\n_start: ret\nimpl: ret\n.symver impl,foo@@V\n");
    let v = script(&t, "v.map", "VE { global: _start; local: *; }; V {};");
    let out = link(&t, "out", &[&main, &lib], &["-pie", "-E", &v]);
    let syms = readelf_stdout(&["--dyn-syms", "-W"], &out);
    assert!(syms.contains("foo@@V"), "{syms}");
}

#[test]
fn script_override_preserves_positional_as_needed_demand() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let a = t.object("a.s", ".data\n.globl foo\nfoo: .quad 5\n");
    let lib = link(&t, "libA.so", &[&a], &["-shared", "-soname", "libA.so"]);
    let main = t.object("main.s", ".globl _start\n_start: mov foo(%rip),%eax\nret\n");
    for assignment in ["foo = 2;", "PROVIDE(foo = 2);"] {
        t.write("override.ld", assignment);
        let script = t.path("override.ld");
        let out = link(&t, "out", &[&main, &lib, &script], &["--as-needed"]);
        let tags = readelf_stdout(&["-dW"], &out);
        assert!(tags.contains("libA.so"), "{tags}");
    }
    let out = link(&t, "out", &[&main, &lib], &["--as-needed", "--defsym=foo=2"]);
    // link puts options before input files: this assignment settles foo before libA.so is read.
    assert!(!readelf_stdout(&["-dW"], &out).contains("libA.so"));
}

#[test]
fn empty_bss_location_symbols_keep_section_identity() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.object("main.s", ".globl _start\n_start: ret\n.section .rodata,\"a\"\n.long 1\n");
    let out = link(&t, "out", &[&main], &["-pie", "-E"]);
    for table in ["--dyn-syms", "--syms"] {
        let syms = readelf_stdout(&[table, "-W"], &out);
        let line = syms.lines().find(|line| line.ends_with(" __bss_start")).unwrap();
        assert!(!line.contains(" ABS "), "{line}");
    }
}

#[test]
fn indirect_providers_do_not_impose_version_requirements() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let c = t.object("c.s", ".globl opt,cfun\n.type opt,@function\nopt: ret\ncfun: ret\n");
    let v = script(&t, "c.map", "VC { global: opt; cfun; local: *; };");
    let c = link(&t, "libC.so", &[&c], &["-shared", "-soname", "libC.so", &v]);
    let b = t.object("b.s", ".globl bfun\nbfun: jmp cfun@PLT\n");
    let b = link(&t, "libB.so", &[&b, &c], &["-shared", "-soname", "libB.so"]);
    let main = t.object("main.s", ".weak opt\n.globl _start\n_start: call bfun@PLT\ncall opt@PLT\nret\n");
    let search = format!("-rpath-link={}", c.parent().unwrap().display());
    let out = link(&t, "out", &[&main, &b], &["-pie", &search]);
    let syms = readelf_stdout(&["--dyn-syms", "-W"], &out);
    assert!(syms.lines().any(|line| line.ends_with(" opt")), "{syms}");
    assert!(!readelf_stdout(&["-V"], &out).contains("File: libC.so"));
}

#[test]
fn undefined_tls_export_is_below_gnu_hash_symoffset() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.object("main.s", ".weak optional_tls\n.type optional_tls,@tls_object\n.globl _start\n_start: mov optional_tls@gottpoff(%rip),%rax\nret\n");
    for export in ["-E", "--export-dynamic-symbol=optional_tls"] {
        let out = link(&t, "out", &[&main], &["-pie", export, "--dynamic-linker=/lib64/ld-linux-x86-64.so.2"]);
        let syms = readelf_stdout(&["--dyn-syms", "-W"], &out);
        let line = syms.lines().find(|line| line.ends_with(" optional_tls")).unwrap();
        let index: u32 = line.split_whitespace().next().unwrap().trim_end_matches(':').parse().unwrap();
        let hash = readelf_stdout(&["-x", ".gnu.hash"], &out);
        let words: Vec<_> =
            hash.lines().find(|line| line.trim_start().starts_with("0x")).unwrap().split_whitespace().collect();
        let symoffset = u32::from_str_radix(words[2], 16).unwrap().swap_bytes();
        assert!(index < symoffset, "{syms}\n{hash}");
    }
}

#[test]
fn target_default_end_aliases_keep_section_identity_without_bss() {
    if Command::new("llvm-mc").arg("--version").output().is_err() {
        eprintln!("skipping: llvm-mc is not available");
        return;
    }
    let t = TestDir::new();
    for (arch, names) in [("aarch64", &["__bss_end__", "_bss_end__", "__end__"][..]), ("riscv64", &["__BSS_END__"][..])]
    {
        t.write("a.s", ".globl _start\n_start: nop\n.data\n.long 3\n");
        let object = t.path("a.o");
        let status = Command::new("llvm-mc")
            .args(["-triple", arch, "-filetype=obj"])
            .input_output(t.path("a.s"), &object)
            .status()
            .unwrap();
        assert!(status.success());
        let out = link(&t, "out", &[&object], &["-pie", "-E"]);
        for table in ["--dyn-syms", "--syms"] {
            let syms = readelf_stdout(&[table, "-W"], &out);
            for name in names {
                let line = syms.lines().find(|line| line.split_whitespace().last() == Some(name)).unwrap();
                assert!(!line.contains(" ABS "), "{arch}: {line}");
            }
        }
    }
}

/// A versioned definition can contribute two keys. Its key position is
/// neither its symbol index nor the index of the next matching record.
#[test]
fn weak_imports_use_their_own_records_from_an_indirect_library() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let main = t.object(
        "weak.s",
        ".weak opt,data,absent\n.globl _start\n_start: call entry@PLT\n call opt@PLT\n \
         mov data@GOTPCREL(%rip),%rax\n mov absent@GOTPCREL(%rip),%rdx\n ret\n",
    );
    let root = t.object("root.s", ".globl entry\nentry: jmp owned@PLT\n");
    let mut body = String::from(".globl opt,owned,data\n.type opt,@function\nopt: ret\nowned: ret\n");
    for i in 0..4097 {
        body.push_str(&format!(".globl item{i}\nitem{i}: ret\n"));
    }
    body.push_str(".data\n.type data,@object\n.size data,8\ndata: .quad 5\n");
    let child = t.object("child.s", &body);
    let version = script(&t, "child.map", "V { global: *; };");
    for hash in ["--hash-style=gnu", "--hash-style=sysv"] {
        let library = link(&t, "child.so", &[&child], &["-shared", "-soname", "child.so", hash, &version]);
        let parent = link(&t, "root.so", &[&root, &library], &["-shared", "-soname", "root.so"]);
        let search = format!("-rpath-link={}", library.parent().unwrap().display());
        let out = link(&t, "out", &[&main, &parent], &["-pie", &search, "-z", "nodynamic-undefined-weak"]);
        let symbols = readelf_stdout(&["--dyn-syms", "-W"], &out);
        for (name, kind) in [(" opt", "FUNC"), (" data", "OBJECT")] {
            let line = symbols.lines().find(|line| line.ends_with(name)).unwrap();
            assert!(line.contains(kind) && line.contains("WEAK"), "{hash}: {line}");
        }
        assert!(!symbols.contains("absent"), "{symbols}");
        let deps = readelf_stdout(&["-d"], &out);
        assert!(deps.contains("[root.so]") && !deps.contains("[child.so]"), "{deps}");
    }
}
