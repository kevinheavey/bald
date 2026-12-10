//! Reproducers from open Wild linker issues (github.com/wild-linker/wild),
//! run against Bald to check that it does not share the bug. Each test names
//! the issue it comes from.

use super::*;
use bald_test_support_dynamic::driver::with_bald_in_dir;

fn tool_available(tool: &str) -> bool {
    Command::new(tool).arg("--version").output().is_ok_and(|out| out.status.success())
}

/// A compiler driver that links with Bald under its LLD personality.
fn clang_with_bald(t: &TestDir, clang: &str) -> Command {
    let mut command = Command::new(clang);
    command.arg(format!("--ld-path={}", bald_as(t.dir.path(), "ld.lld").display()));
    command
}

fn symtab_has(image: &Path, name: &str) -> bool {
    readelf_ok(&["-sW"], image).lines().any(|line| line.split_whitespace().nth(7) == Some(name))
}

/// Wild #3176: a dependency's section address cannot be the executable's entry.
#[test]
fn wild_3176_gnu_entry_from_a_dependency() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let fallback = compile_with(
        &t,
        "gcc",
        &[],
        "fallback.s",
        ".text\n.globl fallback\nfallback: mov $60,%eax; mov $42,%edi; syscall\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    for (entry, expected_entry) in [(".text\n_start: ret", None), (".set _start, 0x1234", Some("0x1234"))] {
        let dep = compile_with(
            &t,
            "gcc",
            &[],
            "dep.s",
            &format!(".globl _start\n.type _start,@function\n{entry}\n.section .note.GNU-stack,\"\",@progbits\n"),
        );
        let library = t.path("libdep.so");
        checked(
            Command::new(bald_bfd_executable())
                .args(["-shared", "-soname", "libdep.so"])
                .arg(dep)
                .arg("-o")
                .arg(&library),
        );
        let executable = t.path("entry");
        let output = checked(
            personality_driver(&t, "gcc", false)
                .args(["-nostdlib", "-pie", "-Wl,--no-as-needed,-e,_start", "-Wl,-rpath,$ORIGIN"])
                .arg(&fallback)
                .arg(&library)
                .arg("-o")
                .arg(&executable),
        );
        let stderr = String::from_utf8_lossy(&output.stderr);
        if let Some(expected) = expected_entry {
            let header = readelf_ok(&["-hW"], &executable);
            assert!(header.lines().any(|line| line.contains("Entry point") && line.ends_with(expected)), "{header}");
            assert!(!stderr.contains("cannot find entry symbol"), "{stderr}");
        } else {
            assert!(stderr.contains("cannot find entry symbol _start; defaulting to"), "{stderr}");
            assert_eq!(run(&executable).status.code(), Some(42));
        }
    }
}

/// Wild #3182: a GNU x86-64 dynamic link needs the reserved GOT words even
/// when its only GOT reference is to data and it has no PLT calls.
#[test]
fn wild_3182_x86_64_data_got_reserves_loader_words() {
    use bald_test_support_base::elf_tools::read_at_va;
    use bald_test_support_elf::elf_script::section_table;

    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let data = compile_with(&t, "gcc", &["-fPIC"], "data.c", "int imported_data = 42;");
    let dep = t.path("libdata.so");
    let gnu = bald_bfd_executable();
    checked(Command::new(&gnu).args(["-shared", "-soname", "libdata.so"]).arg(data).arg("-o").arg(&dep));
    assert!(section_table(&dep).iter().all(|(name, ..)| name != ".got.plt"));

    let user = compile_with(
        &t,
        "gcc",
        &[],
        "user.s",
        ".text\n.globl read_data\n.type read_data,@function\nread_data:\n\
         mov 0(%rip), %rax\n.reloc .-4, R_X86_64_REX_GOTPCRELX, imported_data-4\n\
         mov (%rax), %eax\nret\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    for (linker, reserved) in [(gnu, true), (personality_linker(&t, true), false)] {
        let out = t.path("libuser.so");
        checked(Command::new(linker).arg("-shared").arg(&user).arg(&dep).arg("-o").arg(&out));
        let sections = section_table(&out);
        let section = |name| sections.iter().find(|(section, ..)| section == name);
        assert_eq!(section(".got").unwrap().2, 8);
        assert!(section(".plt").is_none());
        assert!(section(".rela.plt").is_none());
        assert!(!readelf_ok(&["-dW"], &out).contains("(PLTGOT)"));
        assert!(readelf_ok(&["-rW"], &out).contains("R_X86_64_GLOB_DAT"));
        if reserved {
            let (_, address, size) = section(".got.plt").expect("reserved loader words");
            assert_eq!(*size, 24);
            let mut expected = [0; 24];
            expected[..8].copy_from_slice(&section(".dynamic").unwrap().1.to_le_bytes());
            assert_eq!(read_at_va(&out, *address, expected.len()), expected);
        } else {
            assert!(section(".got.plt").is_none());
        }
    }
}

/// Wild #3148: compiler-generated .ctf and .BTF sections were dropped.
#[test]
fn wild_3148_ctf_and_btf_sections_are_kept() {
    if !elf_x86_64_host() {
        return;
    }
    let source = "struct record { int value; };\nint main(void) { struct record item = { 42 }; return item.value == 42 ? 0 : 1; }\n";
    for (flag, section) in [("-gctf", ".ctf"), ("-gbtf", ".BTF")] {
        let t = TestDir::new();
        write(&t, "main.c", source);
        let probe =
            Command::new("gcc").args(["-O1", flag, "-c", "main.c", "-o", "main.o"]).current_dir(t.dir.path()).output();
        if !probe.is_ok_and(|out| out.status.success()) {
            eprintln!("skipping {flag}: gcc does not support it");
            continue;
        }
        let object = t.path("main.o");
        assert!(readelf_ok(&["-SW"], &object).contains(section), "gcc {flag} emitted no {section}");
        with_bald_in_dir(&t, "gcc", &["main.o", "-o", "program"]);
        let program = t.path("program");
        assert!(readelf_ok(&["-SW"], &program).contains(section), "{section} was dropped from the executable");
        assert_eq!(run(&program).status.code(), Some(0));
    }
}

/// Wild #3147: `-r --gc-sections -u` kept a root but dropped the section its
/// relocation targeted, and the relocation with it.
#[test]
fn wild_3147_relocatable_gc_keeps_targets_of_live_relocations() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let flags = ["-O2", "-ffunction-sections", "-fdata-sections"];
    let main = compile_with(
        &t,
        "gcc",
        &flags,
        "main.c",
        "int feature_value(void);\nint main(void) { return feature_value() == 42 ? 0 : 1; }\n",
    );
    let left = compile_with(
        &t,
        "gcc",
        &flags,
        "left.c",
        "int feature_leaf(void);\nint feature_value(void) { return feature_leaf(); }\nint dead_feature(void) { return 99; }\n",
    );
    let right = compile_with(&t, "gcc", &flags, "right.c", "int feature_leaf(void) { return 42; }\n");
    let partial = t.path("partial.o");
    checked(
        Command::new(bald_bfd_executable())
            .args(["-r", "--gc-sections", "-u", "feature_value"])
            .arg(&left)
            .arg(&right)
            .arg("-o")
            .arg(&partial),
    );
    assert!(symtab_has(&partial, "feature_leaf"), "{}", readelf_ok(&["-sW"], &partial));
    let program = t.path("program");
    output_ok(with_bald("gcc", &t).arg(&main).arg(&partial).arg("-o").arg(&program), "gcc");
    assert_eq!(run(&program).status.code(), Some(0));
}

/// Wild #3146: a one-object GCC LTO `-r` link made GCC 12's plugin abort
/// (`resolution != LDPR_UNKNOWN`). GCC 13 and later do not assert, but the
/// route must still keep the function. Like GNU ld, the result may be slim
/// LTO IR, so check it through a final link.
#[test]
fn wild_3146_gcc_lto_relocatable_link_of_one_object() {
    if !elf_x86_64_host() {
        return;
    }
    let gcc = if tool_available("gcc-12") { "gcc-12" } else { "gcc" };
    let t = TestDir::new();
    let source = compile_with(
        &t,
        gcc,
        &["-O2", "-flto", "-ffat-lto-objects"],
        "source.c",
        "int retained_value(void) { return 42; }\n",
    );
    let combined = t.path("combined.o");
    output_ok(with_bald(gcc, &t).args(["-nostdlib", "-r"]).arg(&source).arg("-o").arg(&combined), gcc);
    let main = compile_with(
        &t,
        gcc,
        &["-O2"],
        "main.c",
        "int retained_value(void);\nint main(void) { return retained_value(); }\n",
    );
    let program = t.path("program");
    output_ok(with_bald(gcc, &t).args(["-O2", "-flto"]).arg(&main).arg(&combined).arg("-o").arg(&program), gcc);
    assert_eq!(run(&program).status.code(), Some(42));
}

/// Wild #3143: GCC SFrame for a duplicate COMDAT made Wild report a
/// reference to a discarded COMDAT section from `.sframe`.
#[test]
fn wild_3143_sframe_for_discarded_duplicate_comdat() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let template = "template <typename T> __attribute__((noinline)) int twice(T value) { return int(value) * 2; }\n";
    let flags = ["-O2", "-ffunction-sections", "-Wa,--gsframe"];
    let probe =
        Command::new("g++").args(flags).args(["-c", "-x", "c++", "/dev/null", "-o"]).arg(t.path("probe.o")).output();
    if !probe.is_ok_and(|out| out.status.success()) {
        eprintln!("skipping: the assembler does not support --gsframe");
        return;
    }
    let first =
        compile_with(&t, "g++", &flags, "first.cc", &format!("{template}int first() {{ return twice(20); }}\n"));
    let second =
        compile_with(&t, "g++", &flags, "second.cc", &format!("{template}int second() {{ return twice(1); }}\n"));
    let main = compile_with(
        &t,
        "g++",
        &flags,
        "main.cc",
        "int first();\nint second();\nint main() { return first() + second() == 42 ? 0 : 1; }\n",
    );
    let program = t.path("program");
    output_ok(with_bald("g++", &t).arg(&main).arg(&first).arg(&second).arg("-o").arg(&program), "g++");
    assert_eq!(run(&program).status.code(), Some(0));
}

/// Wild #3142: `--retain-symbols-file` dropped a listed function that Clang
/// had inlined into its caller but kept in its own section.
#[test]
fn wild_3142_retain_symbols_file_keeps_inlined_function() {
    if !elf_x86_64_host() || !tool_available("clang") {
        return;
    }
    let t = TestDir::new();
    let main = compile_with(
        &t,
        "clang",
        &["-std=c11", "-O2", "-ffunction-sections"],
        "main.c",
        "int retained_api(void) { return 42; }\nint main(void) { return retained_api() == 42 ? 0 : 1; }\n",
    );
    write(&t, "retain.txt", "main\nretained_api\n");
    let program = t.path("program");
    output_ok(
        clang_with_bald(&t, "clang")
            .arg(&main)
            .arg(format!("-Wl,--retain-symbols-file={}", t.path("retain.txt").display()))
            .arg("-o")
            .arg(&program),
        "clang",
    );
    assert!(symtab_has(&program, "retained_api"), "{}", readelf_ok(&["-sW"], &program));
    assert_eq!(run(&program).status.code(), Some(0));
}

/// Wild #3130: `--exclude-libs,ALL` did not stop `--export-dynamic` from
/// exporting an archive member's symbol.
#[test]
fn wild_3130_exclude_libs_all_hides_archive_symbol_from_export_dynamic() {
    if !elf_x86_64_host() {
        return;
    }
    let mut t = TestDir::new();
    let flags = ["-std=c11", "-O2", "-fPIC"];
    let main = compile_with(
        &t,
        "cc",
        &flags,
        "main.c",
        "#define _GNU_SOURCE\n#include <dlfcn.h>\nint hidden_gap(void);\nint main(void) { void *found = dlsym(RTLD_DEFAULT, \"hidden_gap\"); return hidden_gap() == 42 && found == 0 ? 0 : 1; }\n",
    );
    let hidden = compile_with(&t, "cc", &flags, "hidden.c", "int hidden_gap(void) { return 42; }\n");
    let archive = t.archive("libhidden.a", &[&hidden], "crs");
    let program = t.path("program");
    output_ok(
        with_bald("cc", &t)
            .arg(&main)
            .arg(&archive)
            .args(["-Wl,--exclude-libs,ALL", "-Wl,--export-dynamic", "-ldl", "-o"])
            .arg(&program),
        "cc",
    );
    let dynsyms = readelf_ok(&["--dyn-syms", "-W"], &program);
    assert!(!dynsym_defines(&dynsyms, "hidden_gap"), "{dynsyms}");
    assert_eq!(run(&program).status.code(), Some(0));
}

/// Wild #3129: `-r` dropped a live hidden undefined `__dso_handle`, leaving a
/// relocation against symbol zero that Wild then rejected.
#[test]
fn wild_3129_relocatable_link_keeps_hidden_undefined_dso_handle() {
    if !elf_x86_64_host() {
        return;
    }
    for cxx in ["clang++", "g++"] {
        if !tool_available(cxx) {
            continue;
        }
        let t = TestDir::new();
        let flags = ["-std=c++17", "-O0", "-fPIC"];
        let main = compile_with(&t, cxx, &flags, "main.cc", "int main() { return 0; }\n");
        let lifetime = compile_with(
            &t,
            cxx,
            &flags,
            "lifetime.cc",
            "struct Lifetime { ~Lifetime(); };\nLifetime::~Lifetime() {}\nLifetime lifetime;\n",
        );
        let partial = t.path("partial.o");
        output_ok(with_bald(cxx, &t).args(["-nostdlib", "-r"]).arg(&lifetime).arg("-o").arg(&partial), cxx);
        let symbols = readelf_ok(&["-sW"], &partial);
        assert!(
            symbols.lines().any(|line| line.ends_with(" __dso_handle") && line.contains("UND")),
            "{cxx}: {symbols}"
        );
        let program = t.path("final");
        output_ok(with_bald(cxx, &t).arg(&main).arg(&partial).arg("-o").arg(&program), cxx);
        assert_eq!(run(&program).status.code(), Some(0), "{cxx}");
    }
}

/// Wild #3127: Wild rejected its own `-r` output: an FDE for a discarded
/// duplicate COMDAT kept a pc-begin relocation against symbol zero.
#[test]
fn wild_3127_relocatable_output_with_duplicate_comdat_unwind_is_linkable() {
    if !elf_x86_64_host() {
        return;
    }
    for cxx in ["clang++", "g++"] {
        if !tool_available(cxx) {
            continue;
        }
        let t = TestDir::new();
        let flags = ["-std=c++17", "-O0", "-fPIC"];
        let comdat = "inline __attribute__((noinline)) int comdat_value() { return 42; }\n";
        let left = compile_with(
            &t,
            cxx,
            &flags,
            "left.cc",
            &format!("{comdat}extern \"C\" void *left_address() {{ return (void *)&comdat_value; }}\n"),
        );
        let right = compile_with(
            &t,
            cxx,
            &flags,
            "right.cc",
            &format!("{comdat}extern \"C\" void *right_address() {{ return (void *)&comdat_value; }}\n"),
        );
        let partial = t.path("partial.o");
        output_ok(with_bald(cxx, &t).args(["-nostdlib", "-r"]).arg(&left).arg(&right).arg("-o").arg(&partial), cxx);
        let shared = t.path("final.so");
        output_ok(with_bald(cxx, &t).args(["-nostdlib", "-shared"]).arg(&partial).arg("-o").arg(&shared), cxx);
    }
}

/// Wild #3126: with LTO, a weak reference that an unextracted archive member
/// could define was treated as resolved, and the PIE crashed.
#[test]
fn wild_3126_lto_weak_reference_does_not_bind_to_unextracted_archive_member() {
    if !elf_x86_64_host() || !tool_available("clang") {
        return;
    }
    let mut t = TestDir::new();
    let weak = compile_with(
        &t,
        "clang",
        &["-O1", "-flto", "-fPIC"],
        "weak.c",
        "extern __attribute__((weak)) int target(void);\nint weak_path(void) { return target ? target() : 7; }\n",
    );
    let main = compile_with(
        &t,
        "clang",
        &["-O1", "-fPIC"],
        "main.c",
        "int weak_path(void);\nint main(void) { int value = weak_path(); return value == 7 ? 0 : value == 42 ? 3 : 4; }\n",
    );
    let definition = compile_with(&t, "clang", &["-O1", "-fPIC"], "definition.c", "int target(void) { return 42; }\n");
    let archive = t.archive("libdefinition.a", &[&definition], "rcs");
    let program = t.path("out");
    output_ok(
        clang_with_bald(&t, "clang").arg("-flto").arg(&main).arg(&weak).arg(&archive).arg("-o").arg(&program),
        "clang",
    );
    assert_eq!(run(&program).status.code(), Some(0));
}

/// Wild #3123: a TLS definition and a non-TLS COMMON definition of the same
/// name were silently accepted, in either order.
#[test]
fn wild_3123_tls_and_non_tls_definitions_are_not_silently_merged() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let tls = compile_with(
        &t,
        "cc",
        &["-std=c11", "-O0", "-fPIE", "-fcommon"],
        "tls.c",
        "_Thread_local int sig = 7;\nint tls_set_and_read(void) { sig = 11; return sig; }\n",
    );
    let common = compile_with(
        &t,
        "cc",
        &["-std=c11", "-O0", "-fPIE", "-fcommon"],
        "common.c",
        "int sig;\nint regular_read(void) { return sig; }\n",
    );
    let main = compile_with(
        &t,
        "cc",
        &["-std=c11", "-O0", "-fPIE"],
        "main.c",
        "#include <stdio.h>\nint tls_set_and_read(void);\nint regular_read(void);\nint main(void) { int a = tls_set_and_read(); printf(\"tls=%d regular=%d\\n\", a, regular_read()); return 0; }\n",
    );
    for (first, second) in [(&tls, &common), (&common, &tls)] {
        let out =
            with_bald("cc", &t).arg(&main).arg(first).arg(second).arg("-o").arg(t.path("program")).output().unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() || stderr.contains("TLS") || stderr.contains("mismatch"),
            "TLS/non-TLS mismatch for `sig` accepted silently: {stderr}"
        );
        assert!(!stderr.contains("panicked"), "{stderr}");
    }
}

/// Wild #3014: COMMON symbols whose total size passes 2^64 wrapped the .bss
/// size and gave overlapping symbols in a too-small section (a panic in
/// checked builds). GNU ld 2.44, LLD 23 and mold wrap the same way, though
/// GNU ld and LLD reject one COMMON too large to fit; Bald rejects both.
#[test]
fn wild_3014_common_allocation_does_not_wrap() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let objects = |name: &str, source: &str| compile_with(&t, "cc", &[], name, source);
    let huge = objects("huge.s", ".comm huge, 0xfffffffffffffff0, 8\n");
    let small = objects("small.s", ".comm small, 32, 8\n");
    let half = objects("half.s", ".comm half, 0x8000000000000000, 8\n");
    let other_half = objects("other_half.s", ".comm other_half, 0x8000000000000000, 8\n");
    let tls_half = objects("tls_half.s", ".tls_common tls_half, 0x8000000000000000, 8\n");
    let tls_other_half = objects("tls_other_half.s", ".tls_common tls_other_half, 0x8000000000000000, 8\n");
    let start = objects("start.s", ".globl _start\n.text\n_start: ret\n.section .bss\n.quad 0\n");
    write(&t, "order.txt", "small\nhuge\n");
    write(&t, "common.ld", "SECTIONS { .text : { *(.text) } .bss : { *(.bss) *(COMMON) } }\n");
    let order = format!("--symbol-ordering-file={}", t.path("order.txt").display());
    let script = format!("-T{}", t.path("common.ld").display());
    let pairs = [(&huge, &small), (&small, &huge), (&half, &other_half), (&tls_half, &tls_other_half)];
    let modes: [(&str, &[&str]); 7] = [
        ("ld", &["-shared"]),
        ("ld", &["-static", "-e", "_start"]),
        ("ld", &["-static", "-e", "_start", "--sort-common"]),
        ("ld", &["-static", "-e", "_start", &script]),
        ("ld.lld", &["-shared"]),
        ("ld.lld", &["-static", "-e", "_start", &order]),
        ("ld.lld", &["-static", "-e", "_start", &script]),
    ];
    for (driver, args) in modes {
        for (first, second) in pairs {
            let out = Command::new(bald_as(t.dir.path(), driver))
                .args(args)
                .arg(&start)
                .arg(first)
                .arg(second)
                .arg("-o")
                .arg(t.path("out"))
                .output()
                .unwrap();
            let stderr = String::from_utf8_lossy(&out.stderr);
            let what = format!("{driver} {args:?} {} {}", first.display(), second.display());
            assert_eq!(out.status.code(), Some(1), "{what} linked: {stderr}");
            assert!(stderr.contains("overflow") && !stderr.contains("panicked"), "{what}: {stderr}");
        }
        // Commons that fit still link.
        let fits = Command::new(bald_as(t.dir.path(), driver))
            .args(args)
            .arg(&start)
            .arg(&small)
            .arg(&half)
            .arg("-o")
            .arg(t.path("out"))
            .output()
            .unwrap();
        assert_success(&fits);
    }
}

/// Wild #3005: a copy relocation for one of several aliases took the size of
/// whichever alias was requested last, so the copied object was truncated.
#[test]
fn wild_3005_copy_relocation_for_aliases_copies_the_largest_object() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let alias = compile_with(
        &t,
        "cc",
        &[],
        "alias.s",
        ".data\n.globl foo, bar\n.type foo,@object\n.type bar,@object\n.size foo, 16\n.size bar, 8\nfoo:\nbar:\n.quad 1, 2\n",
    );
    let library = t.path("libalias.so");
    checked(
        Command::new(bald_bfd_executable())
            .args(["-shared", "-soname", "libalias.so"])
            .arg(&alias)
            .arg("-o")
            .arg(&library),
    );
    let units = 40;
    let mut objects = Vec::new();
    for i in 0..units {
        let name = if i % 2 == 0 { "foo" } else { "bar" };
        objects.push(compile_with(
            &t,
            "cc",
            &["-O1", "-fno-pic"],
            &format!("u{i}.c"),
            &format!("extern long {name}[];\nlong f{i}(void) {{ return {name}[1]; }}\n"),
        ));
    }
    let calls: String = (0..units).rev().map(|i| format!("call f{i}\n")).collect();
    let start = compile_with(
        &t,
        "cc",
        &[],
        "start.s",
        &format!(".text\n.globl _start\n_start:\n{calls}mov %eax, %edi\nmov $60, %eax\nsyscall\n"),
    );
    for threads in ["--threads=1", "--threads=4"] {
        let program = t.path("out");
        checked(
            Command::new(bald_bfd_executable())
                .args([threads, "-no-pie", "-nostdlib", "--dynamic-linker", "/lib64/ld-linux-x86-64.so.2", "-rpath"])
                .arg(t.dir.path())
                .arg("-o")
                .arg(&program)
                .arg(&start)
                .args(&objects)
                .arg(&library),
        );
        let relocations = readelf_ok(&["-rW"], &program);
        assert!(relocations.contains("R_X86_64_COPY"), "{relocations}");
        let dynsyms = readelf_ok(&["--dyn-syms", "-W"], &program);
        let copied_size = dynsyms
            .lines()
            .filter_map(|line| {
                let fields: Vec<&str> = line.split_whitespace().collect();
                (fields.len() >= 8 && fields[6] != "UND" && (fields[7] == "foo" || fields[7] == "bar"))
                    .then(|| fields[2].to_owned())
            })
            .max_by_key(|size| size.parse::<u64>().unwrap_or(0));
        assert_eq!(copied_size.as_deref(), Some("16"), "{threads}: {dynsyms}");
        assert_eq!(run(&program).status.code(), Some(2), "{threads}");
    }
}

/// Wild #3000: `--sort-section=name` over-allocated `.rela.dyn` for a PIE with
/// an `.init_array` entry and a live `.data.rel.local` word, and the link failed.
#[test]
fn wild_3000_sort_section_name_with_relative_relocations() {
    if !elf_x86_64_host() {
        return;
    }
    let mut t = TestDir::new();
    t.compile("start.s", ".text\n.globl _start\n_start: mov $60, %eax; xor %edi, %edi; syscall\n", &[]);
    t.compile(
        "t.s",
        ".text\n.globl fn\nfn: leaq self(%rip), %rax\nret\n.section .data.rel.local,\"aw\",@progbits\n.p2align 3\nself: .quad self\n.section .init_array,\"aw\",@init_array\n.p2align 3\n.quad fn\n",
        &[],
    );
    for sort in [None, Some("--sort-section=name")] {
        let mut args = vec!["-pie", "--no-dynamic-linker"];
        args.extend(sort);
        let program = t.link_ok(&args);
        let relocations = readelf_ok(&["-rW"], &program);
        assert_eq!(relocations.matches("R_X86_64_RELATIVE").count(), 2, "{sort:?}: {relocations}");
    }
    // The same through a compiler driver, for a PIE and a shared library.
    write(&t, "hello.c", "#include <stdio.h>\nint main(void) { puts(\"hello\"); return 0; }\n");
    write(&t, "library.c", "int library_value(void) { return 42; }\n");
    with_bald_in_dir(&t, "cc", &["-fPIE", "-pie", "-Wl,--sort-section=name", "hello.c", "-o", "hello"]);
    assert_eq!(String::from_utf8_lossy(&run(&t.path("hello")).stdout), "hello\n");
    with_bald_in_dir(&t, "cc", &["-fPIC", "-shared", "-Wl,--sort-section=name", "library.c", "-o", "library.so"]);
}

/// Wild #2996: a COMMON symbol took the alignment of the largest declaration
/// rather than the strictest one, and aligned AVX stores faulted.
#[test]
fn wild_2996_common_symbol_takes_strictest_alignment() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let a = compile_with(
        &t,
        "cc",
        &["-O2", "-fcommon"],
        "a.c",
        "__attribute__((aligned(64))) float arr[8];\nvoid zero_a(void) { __builtin_memset(arr, 0, sizeof arr); }\n",
    );
    let b = compile_with(&t, "cc", &["-O1", "-fcommon"], "b.c", "float arr[40];\nfloat *pb(void) { return arr; }\n");
    let m = compile_with(
        &t,
        "cc",
        &["-O1", "-fno-common"],
        "m.c",
        "extern float arr[];\nextern void zero_a(void);\nstatic char pad[33] __attribute__((used));\nint main(void) { zero_a(); return pad[0] + (int)((unsigned long)arr % 64); }\n",
    );
    for order in [[&m, &a, &b], [&m, &b, &a]] {
        let program = t.path("out");
        output_ok(with_bald("cc", &t).args(order).arg("-o").arg(&program), "cc");
        let symbols = readelf_ok(&["-sW"], &program);
        let address = symbols
            .lines()
            .find_map(|line| {
                let fields: Vec<&str> = line.split_whitespace().collect();
                (fields.len() >= 8 && fields[7] == "arr").then(|| u64::from_str_radix(fields[1], 16).unwrap())
            })
            .expect("arr in .symtab");
        assert_eq!(address % 64, 0, "arr at {address:#x}");
        assert_eq!(run(&program).status.code(), Some(0));
    }
}

/// Wild #2995 and #3001: x86-64 relaxation rewrites read instruction bytes
/// outside a section that ends early (panics, or overflow in checked builds).
/// Truncated spans must give a clean result, never a crash.
#[test]
fn wild_2995_3001_truncated_x86_64_relaxation_spans_do_not_crash() {
    if !elf_x86_64_host() || !tool_available("clang") {
        return;
    }
    let tdata = ".section .tdata,\"awT\",@progbits\n.globl target\n.type target,@tls_object\ntarget: .quad 1\n.size target, 8\n";
    let data = ".data\n.globl dtarget\ndtarget: .quad 1\n";
    let cases = [
        // TLSLD direct call, missing most of the call.
        format!(
            ".text\n.globl _start\n_start: .byte 0x48,0x8d,0x3d,0,0,0,0,0xe8,0\n.reloc _start + 3, R_X86_64_TLSLD, target - 4\n{tdata}"
        ),
        // TLSLD with an indirect (no-PLT) call cut short.
        format!(
            ".text\n.globl _start\n_start: .byte 0x48,0x8d,0x3d,0,0,0,0,0xff,0x15\n.reloc _start + 3, R_X86_64_TLSLD, target - 4\n{tdata}"
        ),
        // TLSLD large-model form cut short.
        format!(
            ".text\n.globl _start\n_start: .byte 0x48,0x8d,0x3d,0,0,0,0,0x48,0xb8\n.reloc _start + 3, R_X86_64_TLSLD, target - 4\n{tdata}"
        ),
        // TLSLD too close to the start of the section.
        format!(
            ".text\n.globl _start\n_start: .fill 16, 1, 0x90\nret\n.reloc _start + 2, R_X86_64_TLSLD, target - 4\n{tdata}"
        ),
        // TLSDESC_CALL marker at the very end of the section.
        format!(".text\n.globl _start\n_start: .byte 0xc3\n.reloc _start + 1, R_X86_64_TLSDESC_CALL, target\n{tdata}"),
        // GOTPCRELX at offset 1: no room for an opcode before it.
        format!(
            ".text\n.globl _start\n_start: .byte 0\n.reloc _start + 1, R_X86_64_GOTPCRELX, dtarget - 4\nret\n{data}"
        ),
        // GOTPCRELX indirect jump at the start of the section.
        format!(".text\n.globl _start\n_start: .long 0\n.reloc _start, R_X86_64_GOTPCRELX, dtarget - 4\n{data}"),
        format!(
            ".text\n.globl _start\n_start: .byte 0xff, 0x25, 0, 0\n.reloc _start + 2, R_X86_64_REX_GOTPCRELX, dtarget - 4\n{data}"
        ),
    ];
    for (i, source) in cases.iter().enumerate() {
        let t = TestDir::new();
        // Clang's assembler accepts a .reloc at any offset, as in the issues.
        let object = compile_with(&t, "clang", &[], &format!("case{i}.s"), source);
        for mode in ["-static", "-pie"] {
            let out = Command::new(bald_bfd_executable())
                .args([mode, "-e", "_start"])
                .arg(&object)
                .arg("-o")
                .arg(t.path("out"))
                .output()
                .unwrap();
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(
                matches!(out.status.code(), Some(0 | 1)) && !stderr.contains("panicked"),
                "case {i} {mode}: {:?}\n{source}\n{stderr}",
                out.status
            );
        }
    }
}

/// Wild #2987: a relocatable link of LTO objects dropped their code and
/// symbols.
#[test]
fn wild_2987_relocatable_link_keeps_lto_code() {
    if !elf_x86_64_host() || !tool_available("clang") {
        return;
    }
    let t = TestDir::new();
    let function = compile_with(
        &t,
        "clang",
        &["-O2", "-flto", "-ffat-lto-objects"],
        "function.c",
        "int retained_function(void) { return 42; }\n",
    );
    let main = compile_with(
        &t,
        "clang",
        &["-O2"],
        "main.c",
        "int retained_function(void);\nint main(void) { return retained_function(); }\n",
    );
    let merged = t.path("merged.o");
    output_ok(
        clang_with_bald(&t, "clang")
            .args(["-flto", "-Wl,--build-id=none", "-nostdlib", "-r"])
            .arg(&function)
            .arg("-o")
            .arg(&merged),
        "clang -r",
    );
    assert!(symtab_has(&merged, "retained_function"), "{}", readelf_ok(&["-sW"], &merged));
    let program = t.path("final");
    output_ok(clang_with_bald(&t, "clang").arg(&main).arg(&merged).arg("-o").arg(&program), "clang");
    assert_eq!(run(&program).status.code(), Some(42));
}

/// Wild #1302: an input defining one object under both a plain name and a
/// versioned alias (as libgcc does with `__cpu_model@GCC_4.8.0`) made Wild
/// under-allocate .symtab and emit copy relocations for the non-canonical
/// alias.
#[test]
fn wild_1302_versioned_and_unversioned_alias_of_one_definition() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let model = compile_with(
        &t,
        "cc",
        &[],
        "model.s",
        ".data\n.p2align 4\n.globl cpu_model\n.type cpu_model,@object\n.size cpu_model, 16\ncpu_model: .long 7, 0, 0, 0\n.symver cpu_model, cpu_model@V0\n",
    );
    write(&t, "model.map", "V0 { };\nV1 { cpu_model; } V0;\n");
    let library = t.path("libmodel.so");
    checked(
        Command::new(bald_as(t.dir.path(), "ld.lld"))
            .args(["-shared", "-soname", "libmodel.so", "--version-script"])
            .arg(t.path("model.map"))
            .arg(&model)
            .arg("-o")
            .arg(&library),
    );
    let dynsyms = readelf_ok(&["--dyn-syms", "-W"], &library);
    for name in ["cpu_model@@V1", "cpu_model@V0"] {
        assert!(dynsyms.lines().any(|line| line.ends_with(&format!(" {name}"))), "{name}: {dynsyms}");
    }
    // A non-PIC executable reading it needs one copy relocation.
    let main = compile_with(
        &t,
        "cc",
        &["-O1", "-fno-pic"],
        "main.c",
        "extern struct { unsigned v[4]; } cpu_model;\nint main(void) { return cpu_model.v[0] == 7 ? 0 : 1; }\n",
    );
    let program = t.path("program");
    output_ok(
        with_bald("cc", &t)
            .arg("-no-pie")
            .arg(&main)
            .arg(&library)
            .arg("-Wl,-rpath")
            .arg(t.dir.path())
            .arg("-o")
            .arg(&program),
        "cc",
    );
    let relocations = readelf_ok(&["-rW"], &program);
    assert_eq!(relocations.matches("R_X86_64_COPY").count(), 1, "{relocations}");
    assert_eq!(run(&program).status.code(), Some(0));
}

/// Wild #819: in a shared library, undefined symbols appeared only in
/// .dynsym; GNU ld and LLD also list them in .symtab, and `nm` without `-D`
/// relies on that.
#[test]
fn wild_819_shared_library_symtab_lists_undefined_symbols() {
    if !elf_x86_64_host() {
        return;
    }
    let mut t = TestDir::new();
    t.compile(
        "lib.c",
        "int undefined_strong(void);\n__attribute__((weak)) int undefined_weak(void);\nint call_both(void) { return undefined_strong() + (undefined_weak ? undefined_weak() : 0); }\n",
        &["-fPIC"],
    );
    let library = t.link_ok(&["--shared", "-z", "now"]);
    let symbols = readelf_ok(&["-sW"], &library);
    let symtab = symbols.split("Symbol table '.symtab'").nth(1).unwrap_or_else(|| panic!("no .symtab: {symbols}"));
    for (name, binding) in [("undefined_strong", "GLOBAL"), ("undefined_weak", "WEAK")] {
        assert!(
            symtab
                .lines()
                .any(|line| line.ends_with(&format!(" {name}")) && line.contains("UND") && line.contains(binding)),
            "{name} missing from .symtab: {symtab}"
        );
    }
}

/// Wild #800: once a data symbol is copy-relocated, a data word that refers to
/// it needs no dynamic relocation; GNU ld resolves it to the copy.
#[test]
fn wild_800_no_dynamic_relocation_for_references_to_a_copy_relocated_symbol() {
    if !elf_x86_64_host() {
        return;
    }
    let t = TestDir::new();
    let lib = compile_with(&t, "cc", &["-fPIC"], "lib.c", "long shared_value = 5;\n");
    let library = t.path("liblib.so");
    checked(
        Command::new(bald_bfd_executable()).args(["-shared", "-soname", "liblib.so"]).arg(&lib).arg("-o").arg(&library),
    );
    let main = compile_with(
        &t,
        "cc",
        &["-O1", "-fno-pic"],
        "main.c",
        "extern long shared_value;\nlong *pointer = &shared_value;\nint main(void) { return shared_value == 5 && pointer == &shared_value ? 0 : 1; }\n",
    );
    let program = t.path("program");
    output_ok(
        with_bald("cc", &t)
            .arg("-no-pie")
            .arg(&main)
            .arg(&library)
            .arg("-Wl,-rpath")
            .arg(t.dir.path())
            .arg("-o")
            .arg(&program),
        "cc",
    );
    let relocations = readelf_ok(&["-rW"], &program);
    let mentions: Vec<&str> = relocations.lines().filter(|line| line.contains("shared_value")).collect();
    assert_eq!(mentions.len(), 1, "{relocations}");
    assert!(mentions[0].contains("R_X86_64_COPY"), "{relocations}");
    assert_eq!(run(&program).status.code(), Some(0));
}
