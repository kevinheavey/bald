//! Output metadata: `--emit-relocs` offsets, `.shstrtab` merging and stabs.

use super::*;

/// Gold PR 6407: with `--emit-relocs` gold added the input section's offset
/// in its output section twice to `r_offset`, so relocations from any
/// input section not at the start of its output section pointed at the
/// wrong place (the relocatable kernel failed to boot). Each emitted
/// `r_offset` must be the address of the relocated field.
#[test]
fn pr_6407_emit_relocs_offsets_in_later_input_sections() {
    let Some(f) = Fixture::native(&["as"]) else { return };
    f.asm(
        "er1",
        ".text\n.globl _start\n_start:\n  nop\n  nop\n  nop\n  ret\n.data\n.quad 0\n.quad target\n\
         .section .note.GNU-stack,\"\",@progbits\n",
    );
    f.asm(
        "er2",
        ".text\n.globl second\nsecond:\n  call target\n  ret\n.globl target\ntarget: ret\n\
         .data\n.quad 7\n.globl after\nafter:\n.quad target\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    f.gold_ok(&["--emit-relocs", "-o", "out", "er1.o", "er2.o"]);
    let second = f.symbol("out", "second").unwrap();
    let after = f.symbol("out", "after").unwrap();
    let (data, _, _) = f.section("out", ".data").unwrap();
    let relocs = f.readelf(&["-r"], "out");
    let offsets: Vec<(u64, &str)> = relocs
        .lines()
        .filter(|line| line.contains("R_X86_64_"))
        .map(|line| {
            let mut fields = line.split_whitespace();
            let offset = u64::from_str_radix(fields.next().unwrap(), 16).unwrap();
            (offset, fields.nth(1).unwrap())
        })
        .collect();
    let mut expected = vec![(second + 1, "R_X86_64_PLT32"), (data + 8, "R_X86_64_64"), (after, "R_X86_64_64")];
    let mut got: Vec<(u64, &str)> = offsets
        .into_iter()
        .map(|(offset, ty)| (offset, if ty == "R_X86_64_PC32" { "R_X86_64_PLT32" } else { ty }))
        .collect();
    expected.sort();
    got.sort();
    assert_eq!(got, expected, "{relocs}");
}

/// Gold PR 10133: gold did not tail-merge names in `.shstrtab` (it stored
/// both ".rela.eh_frame" and ".eh_frame"), unlike GNU ld. A name that is a
/// suffix of another must share its bytes.
#[test]
#[ignore = "Bald follows LLD here (gold PR 10133): .shstrtab stores \".eh_frame\" separately from \".rela.eh_frame\""]
fn pr_10133_shstrtab_tail_merges_names() {
    let Some(f) = Fixture::native(&["gcc"]) else { return };
    f.cc("gcc", "hw.c", "int answer(void) { return 42; }\n", &["-fasynchronous-unwind-tables"]);
    f.gold_ok(&["-r", "-o", "r.o", "hw.o"]);
    let names = f.section_bytes("r.o", ".shstrtab");
    let names: Vec<&[u8]> = names.split(|&b| b == 0).collect();
    for (long, short) in [(&b".rela.eh_frame"[..], &b".eh_frame"[..]), (b".rela.text", b".text")] {
        assert!(names.contains(&long), "{} missing", String::from_utf8_lossy(long));
        assert!(
            !names.contains(&short),
            "{} not merged into {}",
            String::from_utf8_lossy(short),
            String::from_utf8_lossy(long)
        );
    }
}

/// Gold PR 10219: gold did not link `.stab` to `.stabstr` (sh_link), so
/// stabs readers found no names (no FILE lines, unnamed functions). The
/// output must keep `.stabstr` and point `.stab`'s sh_link at it.
#[test]
#[ignore = "Bald follows LLD here (gold PR 10219): .stabstr is dropped from the output, so stab entries lose their names"]
fn pr_10219_stab_links_to_stabstr() {
    let Some(f) = Fixture::new(&["as", "objdump"]) else { return };
    f.gas(
        "as",
        "stab",
        ".text\n.stabs \"hello.c\",100,0,0,.Ltext0\n.Ltext0:\n.globl main\n.stabs \"main:F1\",36,0,0,main\n\
         main:\n.stabn 68,0,4,.LM1-main\n.LM1:\n  xor %eax, %eax\n  ret\n",
        &["--32"],
    );
    f.gold_ok(&["-m", "elf_i386", "-e", "main", "-o", "stab", "stab.o"]);
    let sections = f.readelf(&["-S"], "stab");
    let index_of = |name: &str| {
        sections.lines().find_map(|line| {
            let (index, rest) = line.split_once(']')?;
            (rest.split_whitespace().next() == Some(name))
                .then(|| index.trim_start_matches([' ', '[']).trim().to_string())
        })
    };
    let stabstr = index_of(".stabstr").unwrap_or_else(|| panic!("no .stabstr:\n{sections}"));
    let stab =
        sections.lines().find(|line| line.contains("] .stab ")).unwrap_or_else(|| panic!("no .stab:\n{sections}"));
    let fields: Vec<&str> = stab.split_whitespace().collect();
    let link = fields[fields.len() - 3];
    assert_eq!(link, stabstr, ".stab sh_link:\n{sections}");
    let stabs = f.objdump(&["-G"], "stab");
    assert!(stabs.contains("hello.c") && stabs.contains("main:F1"), "{stabs}");
}
