use super::*;

/// Compile C++ `source` with clang++ and `flags` into `<name>.o`.
fn clangxx(t: &TestDir, name: &str, source: &str, flags: &[&str]) -> String {
    let src = format!("{name}.cc");
    write(t, &src, source);
    let object = format!("{name}.o");
    let mut args = flags.to_vec();
    args.extend_from_slice(&["-c", &src]);
    args.extend_from_slice(&["-o", &object]);
    tool(t, "clang++", &args);
    object
}

/// A clang++ driver that links with Bald as `ld.lld`.
fn clangxx_link(t: &TestDir) -> Command {
    let mut command = Command::new("clang++");
    command.arg(format!("--ld-path={}", lld(t).display())).current_dir(t.dir.path());
    command
}

fn eh_source(index: u32, exception: &str) -> String {
    format!(
        "#include <stdexcept>\n#include <iostream>\nint foo{index}(int x) {{\n  try {{\n    if (x < {index})\n      \
         throw std::{exception}(\"e\");\n    return 0;\n  }} catch (const std::{exception} &e) {{\n    \
         std::cerr << e.what() << std::endl;\n    return -1;\n  }}\n}}\n"
    )
}

/// LLD #158011: linking `-fPIC -mcmodel=large` C++ objects `-shared
/// --emit-relocs`, ld.lld kept the personality relocation of a deduplicated
/// CIE, which then pointed into the next record's length field.
#[test]
fn lld_158011_emit_relocs_eh_frame_relocations_avoid_record_headers() {
    if !host_has(&["clang++"]) {
        return;
    }
    let t = TestDir::new();
    let flags = ["-O2", "-fPIC", "-mcmodel=large"];
    let first = clangxx(&t, "test1", &eh_source(1, "invalid_argument"), &flags);
    let second = clangxx(&t, "test2", &eh_source(2, "runtime_error"), &flags);
    output_ok(
        clangxx_link(&t).args(["-rdynamic", "-Wl,--emit-relocs", "-shared", "-o", "test.so", &first, &second]),
        "clang++ -shared",
    );
    let (bytes, list) = sections(&t.path("test.so"));
    let eh = list.iter().find(|s| s.name == ".eh_frame").expect(".eh_frame");
    let data = &bytes[eh.offset as usize..(eh.offset + eh.size) as usize];
    let mut headers = Vec::new();
    let mut at = 0;
    while at + 4 <= data.len() {
        let length = u32_at(data, at) as usize;
        if length == 0 {
            break;
        }
        headers.push(at);
        at += 4 + length;
    }
    let relocations = list.iter().find(|s| s.kind == 4 && s.name == ".rela.eh_frame").expect(".rela.eh_frame");
    let records = &bytes[relocations.offset as usize..(relocations.offset + relocations.size) as usize];
    let mut checked = 0;
    for record in records.chunks_exact(24) {
        let kind = u64_at(record, 8) as u32;
        if kind == 0 {
            continue; // R_X86_64_NONE
        }
        let width = if kind == 24 { 8 } else { 4 }; // R_X86_64_PC64 or a 32-bit field
        let offset = u64_at(record, 0).wrapping_sub(eh.addr) as usize;
        assert!(offset + width <= data.len(), "relocation at {offset:#x} is outside .eh_frame");
        for &header in &headers {
            assert!(
                offset + width <= header || offset >= header + 8,
                "relocation type {kind} at .eh_frame+{offset:#x} overlaps the header of the record at {header:#x}"
            );
        }
        checked += 1;
    }
    assert!(checked > 0, "no .eh_frame relocations were emitted");
}

/// LLD #162610: with `--emit-relocs`, ld.lld relaxes `movq foo@GOTPCREL`
/// to `lea` but still emits R_X86_64_REX_GOTPCRELX for it; GNU ld rewrites
/// the relocation (R_X86_64_PC32) to match the relaxed instruction.
#[test]
#[ignore = "Bald shares LLD #162610: --emit-relocs keeps R_X86_64_REX_GOTPCRELX on an instruction relaxed to lea"]
fn lld_162610_emit_relocs_rewrites_relaxed_gotpcrel() {
    if !host_has(&["llvm-mc", "readelf"]) {
        return;
    }
    let t = TestDir::new();
    let object = mc(
        &t,
        "relcheck",
        ".hidden foo\n.comm foo,8,8\n.text\n.globl bar\n.type bar,@function\nbar:\n  movq foo@GOTPCREL(%rip), %rax\n  ret\n",
    );
    link_ok(&t, &["-shared", "--emit-relocs", &object, "-o", "relax.so"]);
    let (bytes, list) = sections(&t.path("relax.so"));
    let text = list.iter().find(|s| s.name == ".text").expect(".text");
    let opcode = bytes[text.offset as usize + 1];
    assert_eq!(opcode, 0x8d, "the load was not relaxed to lea");
    let relocations = readelf(&t, &["-rW"], "relax.so");
    let line = relocations
        .split("'.rela.text'")
        .nth(1)
        .and_then(|rows| rows.lines().find(|line| line.contains("foo")))
        .unwrap_or_else(|| panic!("no emitted relocation against foo:\n{relocations}"));
    assert!(!line.contains("GOTPCREL"), "relaxed lea still carries a GOT relocation: {line}");
}

/// LLD #165097: with `--gc-sections`, a CIE left without FDEs (its only
/// function was collected) still kept its personality routine alive; GNU ld
/// drops the CIE and the personality.
#[test]
#[ignore = "Bald shares LLD #165097: --gc-sections keeps the personality routine of a dead function's CIE"]
fn lld_165097_gc_drops_the_personality_of_a_dead_cie() {
    if !host_has(&["llvm-mc", "readelf"]) {
        return;
    }
    let t = TestDir::new();
    let object = mc(
        &t,
        "main",
        ".section .text.dead,\"ax\"\ndead:\n  .cfi_startproc\n  .cfi_personality 3, mypersonality\n  ret\n  \
         .cfi_endproc\n.section .text.mypersonality,\"ax\"\nmypersonality:\n  ret\n.section .text\n\
         .globl _start\n_start:\n  ret\n",
    );
    link_ok(&t, &["--gc-sections", &object, "-o", "a.out"]);
    let symbols = readelf(&t, &["-sW"], "a.out");
    assert!(!symbols.contains("mypersonality"), "the personality of the dead CIE survived:\n{symbols}");
}

/// LLD #165139: with `-mfs-split-ehcode`, `.gcc_except_table.foo` refers to
/// foo's split cold part, which refers back to foo. ld.lld treats
/// `.gcc_except_table` as a GC root, so `--gc-sections` never removes the
/// unused foo.
#[test]
#[ignore = "Bald shares LLD #165139: --gc-sections drops foo but keeps its split cold part foo.cold and its .gcc_except_table"]
fn lld_165139_gc_collects_a_dead_function_with_split_eh_code() {
    if !host_has(&["clang++", "readelf"]) {
        return;
    }
    let t = TestDir::new();
    let flags = [
        "-O1",
        "-ffunction-sections",
        "-fdata-sections",
        "-mllvm",
        "-enable-split-machine-functions",
        "-mllvm",
        "-mfs-split-ehcode",
    ];
    let probe = Command::new("clang++")
        .args(flags)
        .args(["-x", "c++", "-c", "/dev/null", "-o"])
        .arg(t.path("probe.o"))
        .output()
        .unwrap();
    if !probe.status.success() {
        eprintln!("skipping: clang++ does not support -mfs-split-ehcode");
        return;
    }
    let main = clangxx(
        &t,
        "main",
        "extern void bar();\nvoid foo() {\n  try {\n    bar();\n  } catch (...) {\n    bar();\n  }\n  bar();\n}\n\
         int main() { return 0; }\n",
        &flags,
    );
    assert!(readelf(&t, &["-SW"], &main).contains(".gcc_except_table._Z3foov"));
    let bar = clangxx(&t, "bar", "void bar() {}\n", &["-ffunction-sections"]);
    output_ok(clangxx_link(&t).args(["-Wl,--gc-sections", &main, &bar, "-o", "a.out"]), "clang++");
    let symbols = readelf(&t, &["-sW"], "a.out");
    // Neither foo nor its cold part `_Z3foov.cold` may survive.
    assert!(!symbols.contains("_Z3foov"), "dead foo (or its cold part) survived --gc-sections:\n{symbols}");
}

/// LLD #156667: GCC objects assembled with `--gsframe` have `.sframe`
/// relocations against COMDAT text; when a duplicate group is discarded,
/// ld.lld errored "relocation refers to a discarded section" for `.sframe`.
#[test]
fn lld_156667_sframe_reference_to_discarded_comdat_links() {
    if !host_has(&["g++", "clang++"]) {
        return;
    }
    let t = TestDir::new();
    let flags = ["-O2", "-ffunction-sections", "-Wa,--gsframe"];
    let probe =
        Command::new("g++").args(flags).args(["-c", "-x", "c++", "/dev/null", "-o"]).arg(t.path("probe.o")).output();
    if !probe.is_ok_and(|out| out.status.success()) {
        eprintln!("skipping: the assembler does not support --gsframe");
        return;
    }
    let template = "template <typename T> __attribute__((noinline)) int twice(T value) { return int(value) * 2; }\n";
    let sources = [
        ("first", format!("{template}int first() {{ return twice(20); }}\n")),
        ("second", format!("{template}int second() {{ return twice(1); }}\n")),
        ("main", "int first();\nint second();\nint main() { return first() + second() == 42 ? 0 : 1; }\n".into()),
    ];
    let mut objects = Vec::new();
    for (name, source) in &sources {
        let src = format!("{name}.cc");
        write(&t, &src, source);
        let object = format!("{name}.o");
        let mut args = flags.to_vec();
        args.extend_from_slice(&["-c", &src]);
        args.extend_from_slice(&["-o", &object]);
        tool(&t, "g++", &args);
        objects.push(object);
    }
    assert!(readelf(&t, &["-SW"], "second.o").contains(".sframe"));
    output_ok(clangxx_link(&t).args(&objects).args(["-o", "program"]), "clang++");
    let status = Command::new(t.path("program")).status().unwrap();
    assert_eq!(status.code(), Some(0));
}
