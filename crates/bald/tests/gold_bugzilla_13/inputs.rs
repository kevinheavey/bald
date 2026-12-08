//! Reading inputs: DWARF line tables for diagnostics, mixed `.eh_frame`
//! section types in `-r` links, corrupt ELF files and `--emit-relocs`
//! with the LTO plugin.

use super::*;

const START: &str = ".globl _start\n_start: ret\n.globl flag\n.data\nflag: .long 0\n";

/// Gold PR 22776: gold did not know the DWARF 4 line-table header field
/// `maximum_operations_per_instruction`, so it read the rest of a Clang
/// `-gdwarf-4` header one byte off and hit an internal error in
/// `format_file_lineno` when reporting a diagnostic's source location.
/// The undefined-reference error must name the right file and line.
#[test]
fn pr_22776_dwarf4_line_table_location() {
    let Some(f) = Fixture::native(&["clang", "as"]) else { return };
    f.asm("start", START);
    f.cc(
        "clang",
        "ud.c",
        "extern int flag;\nvoid missing(int);\nint f(int x) {\n  if (x)\n    return 1;\n\
         for (int i = 0; i < x; i++)\n    flag++;\n  missing(x);\n  return 0;\n}\n",
        &["-g", "-gdwarf-4", "-O0"],
    );
    let header = f.readelf(&["--debug-dump=rawline"], "ud.o");
    assert!(header.contains("Maximum Ops per Instruction"), "not a DWARF 4 line table:\n{header}");
    let text = rejected(&f.gold(&["start.o", "ud.o", "-o", "ud"]), "undefined reference");
    assert!(text.contains("missing") && text.contains("ud.c:8"), "{text}");
}

/// Gold PR 23321: gold's line-table reader mishandled the standard opcodes
/// `DW_LNS_set_epilogue_begin`, `DW_LNS_set_prologue_end` and
/// `DW_LNS_set_isa` (which takes an operand) and crashed while decoding
/// Clang's line programs. Diagnostics after those opcodes must carry the
/// right lines.
#[test]
fn pr_23321_line_program_isa_and_epilogue_opcodes() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("start", START);
    f.asm(
        "lns",
        "\t.file 1 \"lns.c\"\n\t.text\n\t.globl f\n\t.type f,@function\nf:\n\t.loc 1 3 0\n\tpushq %rbp\n\
         \t.loc 1 4 0 prologue_end\n\tnop\n\t.loc 1 5 0 isa 3\n\tnop\n\t.loc 1 6 0 epilogue_begin\n\tnop\n\
         \t.loc 1 7 0 isa 1\n\tcall missing_one\n\t.loc 1 9 0\n\tcall missing_two\n\tpopq %rbp\n\tret\n\
         \t.size f, .-f\n\t.section .note.GNU-stack,\"\",@progbits\n",
    );
    let program = f.readelf(&["--debug-dump=rawline"], "lns.o");
    assert!(program.contains("Set ISA to 3") && program.contains("Set epilogue_begin"), "{program}");
    let text = rejected(&f.gold(&["start.o", "lns.o", "-o", "lns"]), "undefined references");
    for (name, line) in [("missing_one", "lns.c:7"), ("missing_two", "lns.c:9")] {
        let at = text.find(name).unwrap_or_else(|| panic!("no {name}:\n{text}"));
        let near = &text[at.saturating_sub(60)..(at + 80).min(text.len())];
        assert!(near.contains(line), "{name} not reported at {line}:\n{text}");
    }
}

/// Gold PR 23016 (and its duplicate PR 23155): a `-r` link mixing GCC
/// objects (`.eh_frame` as `SHT_PROGBITS`) and Clang objects (as
/// `SHT_X86_64_UNWIND`) hit an internal error in `set_info_section`. In
/// either order the output must have one `.eh_frame` with one
/// `.rela.eh_frame` carrying both relocations (gold's `pr23016_1` test).
#[test]
fn pr_23016_relocatable_mixed_eh_frame_types() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm("a", "\t.section .eh_frame,\"aw\",@progbits\n\t.globl x\n\t.quad x\n");
    f.asm("b", "\t.section .eh_frame,\"aw\",@unwind\n\t.globl y\n\t.quad y\n");
    for (out, order) in [("ab.o", ["a.o", "b.o"]), ("ba.o", ["b.o", "a.o"])] {
        f.gold_ok(&["-r", "-o", out, order[0], order[1]]);
        let dump = f.readelf(&["-r", "-S"], out);
        let eh_frames = dump.lines().filter(|line| line.contains("] .eh_frame ")).count();
        assert_eq!(eh_frames, 1, "{out}:\n{dump}");
        assert_eq!(dump.matches("Relocation section '.rela.eh_frame'").count(), 1, "{out}:\n{dump}");
        for sym in ["x + 0", "y + 0"] {
            let count = dump.lines().filter(|line| line.contains("R_X86_64_64") && line.contains(sym)).count();
            assert_eq!(count, 1, "{out}: relocations for {sym}:\n{dump}");
        }
    }
}

/// The 809-byte fuzzed file from gold PR 23338: an ELF64 x86-64 header
/// with garbage (`A` bytes) in most fields.
fn fuzzed_elf() -> Vec<u8> {
    let mut data = vec![0x41u8; 809];
    let mut put = |at: usize, bytes: &[u8]| data[at..at + bytes.len()].copy_from_slice(bytes);
    put(0, &[0x7f, b'E', b'L', b'F', 2, 1, 1, 0]);
    put(16, &[1, 0, 0x3e, 0]);
    put(40, &[0; 8]);
    put(52, &[0x40, 0, 0, 0, 0, 0x41, 0x40, 0, 2, 0, 0x0c, 0, 0, 0, 0, 0]);
    put(101, &[0xff; 3]);
    put(793, &[0; 7]);
    put(801, &[0; 7]);
    put(808, &[0x0a]);
    data
}

/// Gold PR 23338: a fuzzed ELF file (bad section-name section type, absurd
/// alignment, out-of-range section headers) made gold segfault in
/// `Output_data::write` (or die with "internal error in find_view") under
/// `-i`. It must be rejected with a diagnostic, also once its `e_version`
/// is made valid so parsing goes further.
#[test]
fn pr_23338_fuzzed_elf_rejected() {
    let Some(f) = Fixture::new(&[]) else { return };
    let original = fuzzed_elf();
    let mut fixed_version = original.clone();
    fixed_version[20..24].copy_from_slice(&1u32.to_le_bytes());
    std::fs::write(f.path("crash.o"), &original).unwrap();
    std::fs::write(f.path("crash2.o"), &fixed_version).unwrap();
    for input in ["crash.o", "crash2.o"] {
        rejected(&f.gold(&["-i", input, "-o", "out.o"]), input);
        rejected(&f.gold(&[input, "-o", "out"]), input);
    }
}

/// Gold PR 23397: with the LTO plugin, `--emit-relocs` (`-Wl,-q`) hit
/// "internal error in emit_relocs_scan" because the deferred layout of a
/// non-IR object's `.eh_frame` left its relocation section unmarked. A
/// `-flto -Wl,-q` link mixing IR and regular objects must work, keep
/// `.rela.eh_frame` and run.
#[test]
fn pr_23397_emit_relocs_with_lto_plugin() {
    let Some(f) = Fixture::native(&["g++"]) else { return };
    f.cc(
        "g++",
        "main.cc",
        "#include <cstdio>\nint thrower(int);\nint main(int argc, char **) {\n\
         try { return thrower(argc); } catch (int v) { std::printf(\"caught %d\\n\", v); }\n  return 0;\n}\n",
        &["-O2", "-flto"],
    );
    f.cc("g++", "thrower.cc", "int thrower(int v) { if (v > 0) throw v + 41; return 0; }\n", &["-O2"]);
    f.driver_link_ok("g++", &["-O2", "-flto", "-Wl,-q", "main.o", "thrower.o", "-o", "q"]);
    let sections = f.readelf(&["-S"], "q");
    assert!(sections.contains(".rela.eh_frame") && sections.contains(".rela.text"), "{sections}");
    assert_eq!(stdout(&f.exec("q")), "caught 42\n");
}
