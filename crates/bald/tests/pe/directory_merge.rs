use bald_binary_read::endian::{ByteOrder, Le};
use bald_test_support_base::bald_executable;
use bald_test_support_lld::{Flavor, reference_lld_path};
use bald_test_support_pe::pe::{
    P, PeCommand, assert_runs_42, has, pe_command, pe_has_section, pe_section, read_at_rva, readobj, run,
};
use std::path::Path;
use std::process::Command;

fn directory(image: &Path, index: usize) -> (u32, u32) {
    let file = std::fs::read(image).unwrap();
    let optional = Le::get_at::<u32>(&file, 0x3c) as usize + 24;
    let base = match u16::from_le_bytes(file[optional..optional + 2].try_into().unwrap()) {
        0x10b => 96,
        0x20b => 112,
        magic => panic!("bad PE magic {magic:x}"),
    };
    (Le::get_at::<u32>(&file, optional + base + index * 8), Le::get_at::<u32>(&file, optional + base + index * 8 + 4))
}

#[test]
fn merged_unwind_ranges_exclude_neighboring_data_on_all_pe_targets() {
    let Some(t) = P::with_tools() else { return };
    for (target, machine) in [("x86_64-pc-windows-msvc", "x64"), ("aarch64-pc-windows-msvc", "arm64")] {
        let object = t.cc_target(
            target,
            "unwind.c",
            r#"
const volatile int values[4] = {1,2,3,4};
__declspec(noinline) int entry(void) { volatile int x=38; return x+values[3]; }
"#,
        );
        for rule in [".pdata=.rdata", ".rdata=.pdata", ".pdata=.text", ".pdata=middle", ".pdata=.bss"] {
            let mut sizes = Vec::new();
            for linker in [bald_executable(), reference_lld_path(Flavor::LldLink)] {
                let image = t.path("unwind.exe");
                run(Command::new(&linker)
                    .args(["/nodefaultlib", "/entry:entry", "/subsystem:console"])
                    .arg(format!("/machine:{machine}"))
                    .arg("/safeseh:no")
                    .arg(format!("/merge:{rule}"))
                    .arg("/merge:middle=.rdata")
                    .path_arg("/out", &image)
                    .arg(&object));
                let (rva, size) = directory(&image, 3);
                assert!(rva != 0 && size != 0, "{target} {rule}");
                sizes.push(size);
                let record = read_at_rva(&image, rva as u64, size as usize);
                let start = Le::get_at::<u32>(&record, 0);
                assert_ne!(start, 0);
                let source = rule.split_once('=').unwrap().0;
                assert!(!pe_has_section(&image, source.as_bytes()), "{rule}");
                if machine == "x64" {
                    assert_runs_42(&image);
                }
            }
            assert_eq!(sizes[0], sizes[1], "{target} {rule}");
        }
    }
}

#[test]
fn import_export_tls_and_zero_storage_survive_directory_merges() {
    let Some(t) = P::with_tools() else { return };
    let Some(imports) = t.import_lib("kernel32", &["GetCurrentProcessId"]) else {
        return;
    };
    let object = t.cc_flags("x86_64-pc-windows-msvc", "directories.c", r#"
__declspec(dllimport) unsigned GetCurrentProcessId(void);
#pragma section(".tls$A",read,write)
#pragma section(".tls$Z",read,write)
__declspec(allocate(".tls$A")) __declspec(align(64)) char tls_start[4]={1,2,3,4};
__declspec(allocate(".tls$Z")) char tls_end=0;
unsigned _tls_index;
struct dir { void *start,*end,*index,*callbacks; unsigned zero,flags; };
const struct dir _tls_used={tls_start,&tls_end,&_tls_index,0,0,0};
volatile int zeros[64];
int common;
__declspec(dllexport) int exported(void) { return 42; }
int entry(void) { if (!GetCurrentProcessId()) return 1; for (int i=0;i<64;i++) if(zeros[i]) return 2; return common+exported(); }
"#, &["-g", "-gcodeview", "-fcommon"]);
    for rules in [
        vec![".idata=.data", ".edata=.data", ".pdata=.rdata", ".tls=.data"],
        vec![".idata=.text", ".edata=.text", ".tls=.text", ".bss=.text", ".pdata=.text"],
        vec![".idata=middle", "middle=.data", ".edata=.rdata", ".data=.tls"],
    ] {
        for (i, linker) in [bald_executable(), reference_lld_path(Flavor::LldLink)].iter().enumerate() {
            let image = t.path("directories.exe");
            let pdb = t.path("directories.pdb");
            let mut command = Command::new(linker);
            command
                .args(["/entry:entry", "/subsystem:console", "/nodefaultlib", "/debug", "/section:.text,ERW"])
                .path_arg("/out", &image)
                .path_arg("/pdb", &pdb);
            for rule in &rules {
                command.arg(format!("/merge:{rule}"));
            }
            run(command.arg(&object).arg(&imports));
            for index in [0, 1, 3, 9, 12] {
                let (rva, size) = directory(&image, index);
                assert!(rva != 0 && size != 0, "directory {index} {rules:?}");
            }
            let imports_dump = readobj(&["--coff-imports", "--coff-exports", "--coff-tls-directory"], &image);
            assert!(
                imports_dump.contains("GetCurrentProcessId")
                    && imports_dump.contains("exported")
                    && imports_dump.contains("IMAGE_SCN_ALIGN_64BYTES"),
                "{imports_dump}"
            );
            // CodeView's raw-file pointer must still point at the RSDS record.
            let (rva, _) = directory(&image, 6);
            let entry = read_at_rva(&image, rva as u64, 28);
            let raw = Le::get_at::<u32>(&entry, 24) as usize;
            let bytes = std::fs::read(&image).unwrap();
            assert_eq!(&bytes[raw..raw + 4], b"RSDS");
            if i == 0 {
                for source in [".idata", ".edata"] {
                    assert!(!pe_has_section(&image, source.as_bytes()));
                }
            }
            if let Some(mut command) = pe_command(&image) {
                let output = command.output().unwrap();
                assert_eq!(output.status.code(), Some(42), "linker={linker:?} rules={rules:?} output={output:?}");
            }
            if has("llvm-pdbutil") {
                run(Command::new("llvm-pdbutil").args(["dump", "-summary", "-publics"]).arg(pdb));
            }
        }
    }
}

#[test]
fn merged_directory_section_relocations_use_physical_numbers_and_offsets() {
    let Some(t) = P::with_tools() else { return };
    for (target, machine, prefix) in [
        ("x86_64-pc-windows-msvc", "x64", ""),
        ("i686-pc-windows-msvc", "x86", "_"),
        ("aarch64-pc-windows-msvc", "arm64", ""),
    ] {
        let asm = format!(
            r#"
.section .tls,"dw"
.long 17
.section .data,"dw"
.globl {prefix}payload
{prefix}payload: .long 42
.section .rdata,"dr"
.globl {prefix}metadata
{prefix}metadata: .secrel32 {prefix}payload
.secidx {prefix}payload
.text
.globl {prefix}entry
{prefix}entry: ret
"#
        );
        std::fs::write(t.path("section.s"), asm).unwrap();
        run(Command::new("clang")
            .arg(format!("--target={target}"))
            .args(["-c"])
            .arg(t.path("section.s"))
            .arg("-o")
            .arg(t.path("section.obj")));
        for linker in [bald_executable(), reference_lld_path(Flavor::LldLink)] {
            let image = t.path("section.exe");
            run(Command::new(linker)
                .args(["/entry:entry", "/subsystem:console", "/nodefaultlib"])
                .arg(format!("/machine:{machine}"))
                .arg("/safeseh:no")
                .args(["/merge:.data=.tls", "/merge:.rdata=.tls"])
                .path_arg("/out", &image)
                .arg(t.path("section.obj")));
            let (_, bytes) = pe_section(&image, b".tls");
            assert_eq!(Le::get_at::<u32>(&bytes, 0), 17);
            assert_eq!(Le::get_at::<u32>(&bytes, 4), 42);
            assert_eq!(Le::get_at::<u32>(&bytes, 8), 4);
            assert_ne!(u16::from_le_bytes(bytes[12..14].try_into().unwrap()), 0);
        }
    }
}

#[test]
fn merged_delay_imports_keep_their_tables_and_helper_thunks() {
    let Some(t) = P::with_tools() else { return };
    for (target, machine) in
        [("x86_64-pc-windows-msvc", "x64"), ("i686-pc-windows-msvc", "x86"), ("aarch64-pc-windows-msvc", "arm64")]
    {
        let payload = t.cc_target(target, "payload.c", "__declspec(dllexport) int answer(void) { return 1; }");
        run(Command::new(bald_executable())
            .args(["/dll", "/noentry", "/nodefaultlib", "/safeseh:no"])
            .arg(format!("/machine:{machine}"))
            .path_arg("/out", &t.path("payload.dll"))
            .path_arg("/implib", &t.path("payload.lib"))
            .arg(payload));
        let entry=t.cc_target(target,"delay.c",r#"
int replacement(void) { return 42; }
#ifdef __i386__
#define CALL __stdcall
#else
#define CALL
#endif
void *CALL __delayLoadHelper2(void *descriptor, void **slot) { (void)descriptor; *slot=(void*)&replacement; return *slot; }
__declspec(dllimport) int answer(void);
int entry(void) { return answer(); }
"#);
        for linker in [bald_executable(), reference_lld_path(Flavor::LldLink)] {
            let image = t.path("delay.exe");
            run(Command::new(&linker)
                .args([
                    "/entry:entry",
                    "/subsystem:console",
                    "/nodefaultlib",
                    "/safeseh:no",
                    "/delayload:payload.dll",
                    "/merge:.didat=.data",
                    "/merge:.pdata=.rdata",
                ])
                .arg(format!("/machine:{machine}"))
                .path_arg("/out", &image)
                .arg(&entry)
                .arg(t.path("payload.lib")));
            let (rva, size) = directory(&image, 13);
            assert_ne!(rva, 0);
            assert_eq!(size, 64);
            let dump = readobj(&["--coff-imports"], &image);
            assert!(dump.contains("DelayImport {") && dump.contains("payload.dll"), "{dump}");
            if machine == "x64" {
                assert_runs_42(&image);
            }
            if linker == bald_executable() {
                assert!(!pe_has_section(&image, b".didat"));
            }
        }
    }
}

#[test]
fn merged_constructor_lists_preserve_sentinels_and_terminators() {
    let Some(t) = P::with_tools() else { return };
    let object = t.cc(
        "lists.c",
        r#"
extern void *__CTOR_LIST__[], *__DTOR_LIST__[];
#pragma section(".ctors",read)
#pragma section(".dtors",read)
int value;
void one(void) { value+=20; }
void two(void) { value+=22; }
__declspec(allocate(".ctors")) void (*ctor)(void)=one;
__declspec(allocate(".dtors")) void (*dtor)(void)=two;
const volatile int neighbor=17;
int entry(void) {
 if (__CTOR_LIST__[0]!=(void*)-1 || __CTOR_LIST__[2]!=0) return 1;
 if (__DTOR_LIST__[0]!=(void*)-1 || __DTOR_LIST__[2]!=0) return 2;
 ((void(*)(void))__CTOR_LIST__[1])(); ((void(*)(void))__DTOR_LIST__[1])();
 return value+neighbor-17;
}
"#,
    );
    for merge in [false, true] {
        let image = t.path("lists.exe");
        let mut command = bald_test_support_pe::pe::bald("entry", &image);
        command.arg(&object);
        if merge {
            command.args(["/merge:.ctors=.rdata", "/merge:.dtors=.rdata"]);
        }
        run(&mut command);
        assert_runs_42(&image);
        if merge {
            assert!(!pe_has_section(&image, b".ctors") && !pe_has_section(&image, b".dtors"));
        }
    }
}

/// Code finds a thread-local at its thread's copy of the TLS template plus the
/// variable's section offset, which must therefore count from the template and
/// not from the section `.tls` was merged into (lld-link's does the latter).
#[test]
fn thread_locals_work_after_merging_tls() {
    let Some(t) = P::with_tools() else { return };
    let source = r#"
#pragma section(".tls",read,write)
#pragma section(".tls$ZZZ",read,write)
__declspec(allocate(".tls")) char tls_start=0;
__declspec(allocate(".tls$ZZZ")) char tls_end=0;
unsigned long _tls_index;
char pad[101]={7,8,9};
__declspec(thread) int a=1234;
__declspec(thread) __declspec(align(64)) int b=77;
struct { void *start,*end; unsigned long *index; void *callbacks; unsigned zero,flags; }
const _tls_used={&tls_start,&tls_end,&_tls_index,0,0,0};
#ifdef __i386__
__asm__(".globl __tls_array\n__tls_array = 44");
#endif
int entry(void) { return a==1234 && b==77 && pad[1]==8 ? 42 : 1; }
"#;
    for target in ["x86_64-pc-windows-msvc", "i686-pc-windows-msvc", "aarch64-pc-windows-msvc"] {
        let object = t.cc_flags(target, "tls.c", source, &["-O1"]);
        for rules in [&[".tls=.data"][..], &[".tls=.rdata"], &[".tls=middle", "middle=.data"], &[".data=.tls"]] {
            let image = t.path("tls.exe");
            run(t
                .as_lld_link()
                .args(["/entry:entry", "/subsystem:console", "/nodefaultlib", "/safeseh:no"])
                .args(rules.iter().map(|rule| format!("/merge:{rule}")))
                .path_arg("/out", &image)
                .arg(&object));
            let (rva, _) = directory(&image, 9);
            let start = Le::get_at::<u32>(&read_at_rva(&image, rva as u64, 4), 0);
            assert_eq!(start % 64, 0, "{target} {rules:?}: the template keeps its alignment");
            if !target.starts_with("aarch64")
                && let Some(mut command) = pe_command(&image)
            {
                let output = command.output().unwrap();
                assert_eq!(output.status.code(), Some(42), "{target} {rules:?}: {output:?}");
            }
        }
    }
}

/// The start of a list that its symbol marks, from a later object than the
/// list's only entry, where a late merge gives every section a new offset.
#[test]
fn an_empty_marker_stays_ahead_of_a_merged_list() {
    let Some(t) = P::with_tools() else { return };
    let object = |name, source| t.assemble(name, "x86_64-pc-windows-msvc", source);
    let inputs = [
        object(
            "entry.s",
            ".globl entry\nentry: lea first(%rip), %rax\nlea last(%rip), %rcx\nret\n.section .rdata,\"dr\"\n.long 1\n\
             .section .CRT$XCU,\"dr\"\n.p2align 3\n.quad 0x1111\n",
        ),
        object(
            "marks.s",
            ".section .CRT$XCA,\"dr\"\n.globl first\nfirst:\n.section .CRT$XCZ,\"dr\"\n.globl last\nlast:\n",
        ),
        // Less aligned than the list, so that the merge places each section again.
        object("other.s", ".section .CRT$XAA,\"dr\"\n.p2align 2\n.long 5\n.long 6\n"),
    ];
    for linker in [bald_executable(), reference_lld_path(Flavor::LldLink)] {
        let image = t.path("marks.exe");
        run(Command::new(linker)
            .args(["/entry:entry", "/subsystem:console", "/nodefaultlib", "/merge:.CRT=.rdata"])
            .path_arg("/out", &image)
            .args(&inputs));
        let (text, code) = pe_section(&image, b".text");
        let lea = |at: usize| text + at as u64 + 7 + u64::from(Le::get_at::<u32>(&code, at + 3));
        let (rdata, bytes) = pe_section(&image, b".rdata");
        let entry = rdata + bytes.windows(2).position(|pair| pair == [0x11, 0x11]).unwrap() as u64;
        assert!(lea(0) <= entry && entry + 8 <= lea(7), "{:x} {entry:x} {:x}", lea(0), lea(7));
    }
}

/// A symbol in an empty output section keeps the alignment of its section,
/// also past a page. LLD refuses the reference (#65855).
#[test]
fn an_empty_section_keeps_its_alignment() {
    let Some(t) = P::with_tools() else { return };
    let source =
        ".globl entry\nentry: lea empty(%rip), %rax\nret\n.section .odd,\"dr\"\n.p2align 13\n.globl empty\nempty:\n";
    let image = t.path("empty.exe");
    run(Command::new(bald_executable())
        .args(["/entry:entry", "/subsystem:console", "/nodefaultlib"])
        .path_arg("/out", &image)
        .arg(t.assemble("empty.s", "x86_64-pc-windows-msvc", source)));
    let (text, code) = pe_section(&image, b".text");
    assert_eq!((text + 7 + u64::from(Le::get_at::<u32>(&code, 3))) % 8192, 0);
}

/// MinGW's startup code takes the word right ahead of the first constructor
/// for the start of the list, also where a constructor's section asks for more
/// than the alignment of a pointer. LLD does the same. GNU `ld` fills the gap
/// behind that word with NOPs, which the startup code would call.
#[test]
fn an_aligned_constructor_list_starts_right_ahead_of_its_entries() {
    let Some(t) = P::with_tools() else { return };
    let source =
        ".globl entry\nentry: lea __CTOR_LIST__(%rip), %rax\nret\n.section .ctors,\"dw\"\n.p2align 5\n.quad 0x1111\n";
    let image = t.path("ctors.exe");
    run(Command::new(bald_executable()).args(["-m", "i386pep", "-e", "entry", "-o"]).arg(&image).arg(t.assemble(
        "ctors.s",
        "x86_64-w64-windows-gnu",
        source,
    )));
    let (text, code) = pe_section(&image, b".text");
    let list = text + 7 + u64::from(Le::get_at::<u32>(&code, 3));
    let (rdata, bytes) = pe_section(&image, b".rdata");
    let words: Vec<u64> = (0..3).map(|at| Le::get_at::<u64>(&bytes, (list - rdata) as usize + 8 * at)).collect();
    assert_eq!(words, [u64::MAX, 0x1111, 0]);
    assert_eq!((list + 8) % 32, 0);
}
