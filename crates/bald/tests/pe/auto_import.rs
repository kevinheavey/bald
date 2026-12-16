use super::link_log;
use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_pe::pe::{
    P, PeCommand, assert_runs_42, bald, header_field, hex, lld_link, pe_command, pe_section, read_at_rva, readobj, run,
    run_err,
};
use std::{
    path::{Path, PathBuf},
    process::Command,
};

fn provider(exports: &[&str]) -> Option<(P, PathBuf)> {
    let t = P::with_tools_quiet()?;
    let library = t.import_lib("provider", exports)?;
    Some((t, library))
}

/// A MinGW auto-import link of `inputs` to auto.exe, ready to run.
fn link(t: &P, inputs: &[&Path], extra: &[&str]) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_bald"));
    command
        .args([
            "--no-fork",
            "/machine:x64",
            "/entry:entry",
            "/subsystem:console",
            "/nodefaultlib",
            "--enable-auto-import",
        ])
        .path_arg("/out", &t.path("auto.exe"))
        .args(extra)
        .args(inputs)
        .env_remove("BALD_CACHE");
    command
}
fn u64le(bytes: &[u8]) -> u64 {
    u64::from_le_bytes(bytes[..8].try_into().unwrap())
}

#[test]
fn gnu_data_import_does_not_satisfy_a_later_static_function() {
    let Some(t) = P::with_extra_tools(&["llvm-ar"]) else { return };
    let Some(short_import) = t.import_lib("provider", &["crt_function DATA"]) else { return };
    let provider = t.cc("provider.c", "int crt_function = 7;");
    let native_import = t.path("libprovider.a");
    run(Command::new(env!("CARGO_BIN_EXE_bald"))
        .args(["--no-fork", "-m", "i386pep", "--shared", "--entry", "0", "-o"])
        .arg(t.path("provider.dll"))
        .arg("--out-implib")
        .arg(&native_import)
        .arg(provider));
    let entry = t.assemble(
        "entry",
        "x86_64-pc-windows-msvc",
        ".text\n.globl entry\n.def crt_function; .scl 2; .type 32; .endef\nentry: jmp crt_function\n",
    );
    let def =
        t.assemble("crt", "x86_64-pc-windows-msvc", ".text\n.globl crt_function\ncrt_function: movl $42, %eax\nretq\n");
    let explicit = t.assemble("iat", "x86_64-pc-windows-msvc", ".data\n.quad __imp_crt_function\n");
    let archive = t.llvm_ar("libcrt.a", &[&def]);
    for import in [native_import, short_import] {
        for (first, second, imports_iat, explicit_iat) in [
            (&import, &archive, true, false),
            (&archive, &import, false, false),
            (&import, &def, true, false),
            (&import, &archive, true, true),
        ] {
            let output = t.path("linked.exe");
            let mut command = bald("entry", &output);
            command.args(["-m", "i386pep"]).args(explicit_iat.then_some(&explicit)).args([&entry, first, second]);
            run(&mut command);
            let (_, text) = pe_section(&output, b".text");
            assert_eq!(text[0], 0xe9);
            let target = (5 + Le::get_at::<i32>(&text, 1)) as usize;
            assert_eq!(&text[target..target + 6], b"\xb8\x2a\0\0\0\xc3");
            let imports = readobj(&["--coff-imports"], &output);
            assert_eq!(imports.contains("Name: provider.dll"), imports_iat, "{imports}");
        }
    }
}

#[test]
fn gnu_relink_keeps_the_iat_when_a_late_definition_takes_over() {
    let Some((t, import)) = provider(&["value DATA"]) else { return };
    let triple = "x86_64-w64-windows-gnu";
    let entry = t.assemble(
        "entry",
        triple,
        ".text\n.globl entry, _pei386_runtime_relocator\nentry: retq\n_pei386_runtime_relocator: retq\n.data\n.quad value+4\n",
    );
    for definitions in [["", ".globl value\nvalue: .long 42\n", ""], ["", ".comm value, 8, 2\n", ""]] {
        for (step, definition) in definitions.into_iter().enumerate() {
            let late = t.assemble("late", triple, &format!(".data\n.long {step}\n{definition}"));
            for fresh in [false, true] {
                let output = t.path(if fresh { "fresh.exe" } else { "warm.exe" });
                let mut command = bald("entry", &output);
                command
                    .args(["--incremental", "-m", "i386pep"])
                    .args([&entry, &import, &late])
                    .env("BALD_CACHE", if fresh { "0".into() } else { t.path("cache").into_os_string() });
                run(&mut command);
                let imports = readobj(&["--coff-imports"], &output);
                assert!(imports.contains("Name: provider.dll"), "step {step}, fresh {fresh}: {imports}");
            }
        }
    }
}

/// The image base and the (RVA of symbol, RVA of site, bit width) entries of
/// the v2 runtime pseudo-relocation list, whose bounds lead .data.
fn table(exe: &Path) -> (u64, Vec<[u32; 3]>) {
    let base = hex(&header_field(exe, "ImageBase"));
    let (_, data) = pe_section(exe, b".data");
    let start = u64le(&data) - base;
    let end = u64le(&data[8..]) - base;
    let bytes = read_at_rva(exe, start, (end - start) as usize);
    assert_eq!(&bytes[..12], &[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]);
    (
        base,
        bytes[12..]
            .as_chunks::<12>()
            .0
            .iter()
            .map(|b| [Le::get_at::<u32>(b, 0), Le::get_at::<u32>(b, 4), Le::get_at::<u32>(b, 8)])
            .collect(),
    )
}

#[test]
fn auto_import_table_preserves_addends_and_relative_bias() {
    let Some((t, lib)) = provider(&["values DATA"]) else { return };
    let obj = t.cc(
        "auto.s",
        r"
        .text
        .globl entry, _pei386_runtime_relocator
    entry:
    _pei386_runtime_relocator:
        ret
        .data
        .quad __RUNTIME_PSEUDO_RELOC_LIST__
        .quad __RUNTIME_PSEUDO_RELOC_LIST_END__
        .quad values+12
        .long values-.-4
        .long 0
        .quad __imp_values
    ",
    );
    run(&mut link(&t, &[&obj, &lib], &[]));
    let exe = t.path("auto.exe");
    let (base, entries) = table(&exe);
    assert_eq!(entries.len(), 2);
    let (data_rva, data) = pe_section(&exe, b".data");
    let slot = u64le(&data[32..]) - base;
    assert_eq!(entries, vec![[slot as u32, data_rva as u32 + 16, 64], [slot as u32, data_rva as u32 + 24, 32],]);
    // Independently apply the MinGW runtime's adjustment using a mock DLL address.
    let imported = base + 0x100000;
    let correction = imported - (base + slot);
    assert_eq!(u64le(&data[16..]) + correction, imported + 12);
    assert_eq!(
        i64::from(Le::get_at::<u32>(&data, 24) as i32) + correction as i64,
        imported as i64 - (base + data_rva + 28) as i64
    );
    let reference = t.path("reference.exe");
    run(lld_link("entry", &reference).args(["/lldmingw", "/opt:noref"]).args([&obj, &lib]));
    let (_, expected) = table(&reference);
    assert_eq!(entries.iter().map(|e| e[2]).collect::<Vec<_>>(), expected.iter().map(|e| e[2]).collect::<Vec<_>>());
    let (rva, _) = pe_section(&reference, b".data");
    assert_eq!(expected.iter().map(|e| u64::from(e[1]) - rva).collect::<Vec<_>>(), vec![16, 24]);
    let disabled = run_err(&mut link(&t, &[&obj, &lib], &["--disable-runtime-pseudo-reloc"]));
    assert!(disabled.contains("requires runtime pseudo-relocations"));
    run(&mut link(&t, &[&obj, &lib], &["--disable-runtime-pseudo-reloc", "--enable-runtime-pseudo-reloc"]));
    // Version 2, in either spelling, is the format written; version 1 is
    // refused.
    for v2 in ["--enable-runtime-pseudo-reloc-v2", "-enable-runtime-pseudo-reloc-v2"] {
        run(&mut link(&t, &[&obj, &lib], &["--disable-runtime-pseudo-reloc", v2]));
    }
    let v1 = run_err(&mut link(&t, &[&obj, &lib], &["--enable-runtime-pseudo-reloc-v1"]));
    assert!(v1.contains("-v1 is not supported"), "{v1}");
    let v1_last = run_err(&mut link(
        &t,
        &[&obj, &lib],
        &["--enable-runtime-pseudo-reloc-v2", "--enable-runtime-pseudo-reloc-v1"],
    ));
    assert!(v1_last.contains("-v1 is not supported"), "{v1_last}");
    // As in GNU ld, a later pseudo-relocation choice overrides version 1.
    run(&mut link(&t, &[&obj, &lib], &["--enable-runtime-pseudo-reloc-v1", "--enable-runtime-pseudo-reloc-v2"]));
    run(&mut link(&t, &[&obj, &lib], &["--enable-runtime-pseudo-reloc-v1", "--enable-runtime-pseudo-reloc"]));
    let disabled_last =
        run_err(&mut link(&t, &[&obj, &lib], &["--enable-runtime-pseudo-reloc-v1", "--disable-runtime-pseudo-reloc"]));
    assert!(disabled_last.contains("requires runtime pseudo-relocations"), "{disabled_last}");
    run_err(&mut link(&t, &[&obj, &lib], &["--disable-auto-import"]));
}

#[test]
fn auto_import_requires_runtime_only_for_live_fixups() {
    let Some((t, lib)) = provider(&["values DATA"]) else { return };
    let obj = t.cc(
        "missing.s",
        r"
        .text
        .globl entry
    entry:
        ret
        .data
        .quad values
    ",
    );
    let missing = run_err(&mut link(&t, &[&obj, &lib], &[]));
    assert!(missing.contains("_pei386_runtime_relocator"), "{missing}");
    let dead = t.cc(
        "dead.s",
        r#"
        .text
        .globl entry
    entry:
        ret
        .section .data$dead,"dw",discard,dead
        .globl dead
    dead:
        .quad values
    "#,
    );
    run(&mut link(&t, &[&dead, &lib], &["/opt:ref", "--disable-runtime-pseudo-reloc"]));
    // A real definition wins even when the import library appears first.
    let native = t.cc("native.c", "int values = 42;");
    run(&mut link(&t, &[&lib, &obj, &native], &["--disable-runtime-pseudo-reloc"]));
}

#[test]
fn mingw_compiler_refptr_and_folded_sites_are_fixed_once() {
    let Some((t, lib)) = provider(&["values DATA"]) else { return };
    let a = t.cc_flags("x86_64-w64-windows-gnu", "a.c", "extern int values; int a(void) { return values; }", &[]);
    let b = t.cc_flags("x86_64-w64-windows-gnu", "b.c", "extern int values; int b(void) { return values; }", &[]);
    let root = t.cc(
        "root.c",
        r"
        extern int a(void), b(void);
        extern char __RUNTIME_PSEUDO_RELOC_LIST__[], __RUNTIME_PSEUDO_RELOC_LIST_END__[];
        void *bounds[] = {__RUNTIME_PSEUDO_RELOC_LIST__, __RUNTIME_PSEUDO_RELOC_LIST_END__};
        void _pei386_runtime_relocator(void) {}
        int entry(void) { _pei386_runtime_relocator(); return a() + b(); }
    ",
    );
    run(&mut link(&t, &[&root, &a, &b, &lib], &["/opt:icf", "/include:_pei386_runtime_relocator", "/include:bounds"]));
    let (_, entries) = table(&t.path("auto.exe"));
    assert_eq!(entries.len(), 1, "shared .refptr must only be adjusted once");
    assert_eq!(entries[0][2], 64);
}

#[test]
fn lazy_iat_provider_and_alias_chain_receive_runtime_fixups() {
    let Some(t) = P::with_tools_quiet() else { return };
    let provider = t.cc(
        "iat.s",
        r"
        .data
        .globl __imp_values
    __imp_values:
        .quad 0
    ",
    );
    let archive = t.llvm_ar("iat.a", &[&provider]);
    let root = t.cc(
        "alias.s",
        r"
        .text
        .globl entry, _pei386_runtime_relocator
    entry:
    _pei386_runtime_relocator:
        lea table(%rip), %rax
        ret
        .data
    table:
        .quad __RUNTIME_PSEUDO_RELOC_LIST__
        .quad __RUNTIME_PSEUDO_RELOC_LIST_END__
        .quad alias+8
    ",
    );
    run(&mut link(
        &t,
        &[&root, &archive],
        &["/alternatename:alias=middle", "/alternatename:middle=values", "/opt:ref"],
    ));
    let exe = t.path("auto.exe");
    let (base, entries) = table(&exe);
    assert_eq!(entries.len(), 1);
    let (data_rva, data) = pe_section(&exe, b".data");
    assert_eq!(entries[0], [(u64le(&data[16..]) - base - 8) as u32, data_rva as u32 + 16, 64]);
}

#[test]
fn auto_imported_data_runs_after_v2_runtime_fixup() {
    let Some((t, lib)) = provider(&["values DATA"]) else { return };
    let kernel32 = t.import_lib("kernel32", &["ExitProcess"]).expect("kernel32 import library");
    let dll = t.cc("provider.c", "__declspec(dllexport) int values[2] = {7, 42};");
    run(Command::new(env!("CARGO_BIN_EXE_bald"))
        .args(["--no-fork", "/machine:x64", "/dll", "/noentry", "/nodefaultlib"])
        .path_arg("/out", &t.path("provider.dll"))
        .arg(&dll));
    // A minimal ABI-compatible runtime for writable ADDR64 fields. Production
    // MinGW CRTs call their own implementation, which also handles protection.
    let root = t.cc(
        "runtime.c",
        r"
        typedef unsigned long long uintptr;
        extern char __ImageBase;
        extern unsigned __RUNTIME_PSEUDO_RELOC_LIST__[], __RUNTIME_PSEUDO_RELOC_LIST_END__[];
        extern int values[];
        __declspec(dllimport) __declspec(noreturn) void ExitProcess(unsigned);
        int *volatile pointer = values + 1;
        __declspec(noinline) void _pei386_runtime_relocator(void) {
            char *base = &__ImageBase;
            unsigned *p = __RUNTIME_PSEUDO_RELOC_LIST__;
            if (p[0] || p[1] || p[2] != 1) return;
            for (p += 3; p < __RUNTIME_PSEUDO_RELOC_LIST_END__; p += 3) {
                if (p[2] != 64) return;
                uintptr *site = (uintptr *)(base + p[1]);
                *site += *(uintptr *)(base + p[0]) - (uintptr)(base + p[0]);
            }
        }
        void entry(void) { _pei386_runtime_relocator(); ExitProcess(*pointer); }
    ",
    );
    let incremental = || link(&t, &[&root, &lib, &kernel32], &["/incremental", "--stats"]);
    let exe = t.path("auto.exe");
    run(&mut incremental());
    let cached = link_log(&mut incremental());
    assert!(cached.contains("null-link"), "{cached}");
    assert_runs_42(&exe);
    let source = std::fs::read_to_string(t.path("runtime.c")).unwrap().replace("values + 1", "values + 0");
    t.cc("runtime.c", &source);
    let log = link_log(&mut incremental());
    // The pseudo-relocation proof can patch this edit. Its result must be
    // exactly a fresh link's, whichever supported update path handled it.
    assert!(!log.contains("null-link"), "{log}");
    let rebuilt = std::fs::read(&exe).unwrap();
    std::fs::remove_file(t.path(".auto.exe.bald-cache.d/auto.exe.bald-cache")).unwrap();
    run(&mut incremental());
    assert_eq!(std::fs::read(&exe).unwrap(), rebuilt);
    if let Some(mut command) = pe_command(&exe) {
        assert_eq!(command.output().unwrap().status.code(), Some(7));
    }
}

#[test]
fn arm64_auto_import_supports_pointer_fields_and_rejects_split_instructions() {
    let Some(t) = P::with_tools_quiet() else { return };
    // An ordinary COFF definition also models a traditional import library IAT.
    let root = t.cc_arm64(
        "arm.s",
        r"
        .text
        .globl entry, _pei386_runtime_relocator
    entry:
    _pei386_runtime_relocator:
        ret
        .data
        .quad __RUNTIME_PSEUDO_RELOC_LIST__
        .quad __RUNTIME_PSEUDO_RELOC_LIST_END__
        .quad values+12
        .globl __imp_values
    __imp_values:
        .quad 0
    ",
    );
    run(&mut link(&t, &[&root], &["/machine:arm64"]));
    let (_, entries) = table(&t.path("auto.exe"));
    assert_eq!(entries.len(), 1);
    assert_eq!(entries[0][2], 64);
    let split = t.cc_arm64(
        "split.s",
        r"
        .text
        .globl use
    use:
        adrp x0, values
        add x0, x0, :lo12:values
        ret
    ",
    );
    let rejected = run_err(&mut link(&t, &[&root, &split], &["/machine:arm64"]));
    assert!(rejected.contains("unsupported runtime pseudo-relocation"), "{rejected}");
}

#[test]
fn explicit_imports_need_no_runtime_and_image_relative_auto_imports_are_rejected() {
    let Some((t, lib)) = provider(&["values DATA", "function"]) else { return };
    let direct = t.cc(
        "explicit.c",
        r"
        __declspec(dllimport) extern int values;
        int function(void);
        int entry(void) { return values + function(); }
    ",
    );
    run(&mut link(&t, &[&direct, &lib], &["--disable-runtime-pseudo-reloc"]));
    let bounds = t.cc(
        "bounds.s",
        r"
        .data
        .quad __RUNTIME_PSEUDO_RELOC_LIST__
        .quad __RUNTIME_PSEUDO_RELOC_LIST_END__
    ",
    );
    run(&mut link(&t, &[&direct, &bounds, &lib], &["--disable-auto-import", "--disable-runtime-pseudo-reloc"]));
    let (_, data) = pe_section(&t.path("auto.exe"), b".data");
    assert_eq!(u64le(&data), u64le(&data[8..]), "disabled auto-import still supplies empty CRT bounds");
    let relative = t.cc(
        "relative.s",
        r"
        .text
        .globl entry
    entry:
        ret
        .data
        .long values@IMGREL
    ",
    );
    let rejected = run_err(&mut link(&t, &[&relative, &lib], &[]));
    assert!(rejected.contains("unsupported runtime pseudo-relocation"), "{rejected}");
}

#[test]
fn icf_does_not_adjust_the_same_instruction_twice() {
    let Some((t, lib)) = provider(&["values DATA"]) else { return };
    let root = t.cc(
        "fold.s",
        r#"
        .text
        .globl entry, _pei386_runtime_relocator
    entry:
    _pei386_runtime_relocator:
        ret
        .data
        .quad __RUNTIME_PSEUDO_RELOC_LIST__
        .quad __RUNTIME_PSEUDO_RELOC_LIST_END__
        .quad a, b
        .section .text,"xr",discard,a
        .globl a
    a:
        movl values(%rip), %eax
        ret
        .section .text,"xr",discard,b
        .globl b
    b:
        movl values(%rip), %eax
        ret
    "#,
    );
    run(&mut link(&t, &[&root, &lib], &["/opt:icf"]));
    let exe = t.path("auto.exe");
    let (_, entries) = table(&exe);
    let (_, data) = pe_section(&exe, b".data");
    assert_eq!(u64le(&data[16..]), u64le(&data[24..]));
    assert_eq!(entries.len(), 1);
    assert_eq!(entries[0][2], 32);
}

#[test]
fn loader_auto_import_zeroes_descriptors_and_ilt_in_executable_rdata() {
    let Some((t, lib)) = provider(&["values DATA"]) else { return };
    let object = t.cc(
        "trap-rdata.s",
        ".text\n.globl entry\nentry: ret\n.data\n.quad values\n.section .rdata,\"xr\"\n.byte 0x90\n",
    );
    let exe = t.path("loader.exe");
    run(Command::new(env!("CARGO_BIN_EXE_bald"))
        .args(["--no-fork", "-m", "i386pep", "-e", "entry", "--disable-runtime-pseudo-reloc", "-o"])
        .arg(&exe)
        .args([&object, &lib])
        .env("BALD_CACHE", "0"));
    let bytes = std::fs::read(&exe).unwrap();
    let optional = Le::get_at::<u32>(&bytes, 60) as usize + 24;
    let import_rva = u64::from(Le::get_at::<u32>(&bytes, optional + 120));
    let import_size = Le::get_at::<u32>(&bytes, optional + 124) as usize;
    let descriptors = read_at_rva(&exe, import_rva, import_size);
    assert_eq!(descriptors.len(), 60, "provider, loader fixup, and null descriptor");
    assert_eq!(&descriptors[40..], &[0; 20], "the loader stops at a null descriptor");
    for descriptor in descriptors[..40].as_chunks::<20>().0 {
        assert_eq!(&descriptor[4..12], &[0; 8], "timestamp and forwarder chain stay zero");
        let lookup = u64::from(Le::get_at::<u32>(descriptor, 0));
        let entries = read_at_rva(&exe, lookup, 16);
        assert_ne!(u64le(&entries), 0, "the singleton lookup names the import");
        assert_eq!(&entries[8..], &[0; 8], "the lookup ends before trap-filled padding");
    }
}
