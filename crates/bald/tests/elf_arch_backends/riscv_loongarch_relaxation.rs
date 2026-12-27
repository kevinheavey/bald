#![cfg(target_os = "linux")]
use crate::support::linked;
use bald_test_support_base::elf_tools::{read_at_va, readelf_stdout};
use bald_test_support_drivers::{CheckedCommand, llvm_mc_file, scratch_dir};
use bald_test_support_lld::{Flavor, reference_lld};
use std::path::{Path, PathBuf};
use std::process::Command;

fn assemble(dir: &Path, triple: &str, attrs: &str, name: &str, source: &str) -> PathBuf {
    llvm_mc_file(dir, triple, &[&format!("-mattr={attrs}")], name, source)
}

/// `name`'s value in `image`'s symbol table.
fn symbol(image: &Path, name: &str) -> u64 {
    let out = Command::new("llvm-nm").arg(image).checked_output();
    String::from_utf8(out.stdout)
        .unwrap()
        .lines()
        .find_map(|line| {
            let mut fields = line.split_whitespace();
            let value = fields.next()?;
            let _kind = fields.next()?;
            (fields.next()? == name).then(|| u64::from_str_radix(value, 16).unwrap())
        })
        .unwrap_or_else(|| panic!("{name} not in {}", image.display()))
}

/// Compare ALIGN padding and symbol placement with LLD, including a script
/// whose SUBALIGN lowers the alignment of a separate input section.
#[test]
fn a34_relax_01_align_padding_under_subalign() {
    let dir = &scratch_dir();
    for (arch, triple, attrs, call, low) in [
        ("rv", "riscv64", "+c,+relax", " call f\n ret\n", 2),
        ("la", "loongarch64", "+relax", " la.local $a0, g\n ret\n", 4),
    ] {
        for split in [false, true] {
            let name = format!("{arch}-{split}");
            let second = if split { ".section .text.b,\"ax\",@progbits\n" } else { "" };
            let object = assemble(
                dir,
                triple,
                attrs,
                &name,
                &format!(
                    ".section .text.a,\"ax\",@progbits\n.globl _start\n_start:\n{call}\
                     {second}f:\n nop\n .p2align 4\n.globl g\ng: ret\n"
                ),
            );
            for subalign in [None, Some(low), Some(16)] {
                let script = dir.join(format!("{name}-{subalign:?}.ld"));
                let policy = subalign.map_or_else(String::new, |value| format!("SUBALIGN({value})"));
                std::fs::write(
                    &script,
                    format!("SECTIONS {{ . = 0x10000; .text : {policy} {{ *(.text.a) *(.text.b) }} }}\n"),
                )
                .unwrap();
                for no_relax in [false, true] {
                    let case = format!("{name}-{subalign:?}-{no_relax}");
                    let mut args = vec!["-T".to_owned(), script.display().to_string(), object.display().to_string()];
                    if no_relax {
                        args.push("--no-relax".to_owned());
                    }
                    let reference = dir.join(format!("{case}-reference"));
                    let result = reference_lld(Flavor::LdLld).args(&args).arg("-o").arg(&reference).output().unwrap();
                    assert!(result.status.success(), "{case}: {}", String::from_utf8_lossy(&result.stderr));
                    let expected = (symbol(&reference, "f"), symbol(&reference, "g"));
                    if !split || subalign != Some(low) {
                        assert_eq!(expected.1 % 16, 0, "{case}: align absolute address");
                    }
                    for personality in ["ld", "ld.lld"] {
                        let output = dir.join(format!("{case}-{personality}"));
                        let mut args = args.clone();
                        args.extend(["-o".to_owned(), output.display().to_string()]);
                        linked(dir, personality, &args.iter().map(String::as_str).collect::<Vec<_>>());
                        assert_eq!(
                            (symbol(&output, "f"), symbol(&output, "g")),
                            expected,
                            "{case} as {personality}: match reference LLD"
                        );
                    }
                }
            }
        }
    }
}

/// A SUBALIGN of a word or more still places code at less than its own
/// alignment, so what an `ALIGN` keeps depends on the final address.
#[test]
fn align_padding_under_a_wide_subalign_below_the_input_alignment() {
    let dir = &scratch_dir();
    for (arch, triple, reloc) in [("rv", "riscv64", "R_RISCV_ALIGN"), ("la", "loongarch64", "R_LARCH_ALIGN")] {
        // LLVM 23 can omit ALIGN in NOP-only code. Emit it ourselves and disable
        // automatic records so LLVM 19 doesn't duplicate them. Each NOP leaves 124 bytes to pad.
        let pad = format!(".reloc ., {reloc}, 124\n.p2align 7");
        let source = format!(
            ".section .text.a,\"ax\",@progbits\n.globl _start\n_start: nop\n{pad}\n.globl f\nf: nop\n{pad}\n\
             .section .text.b,\"ax\",@progbits\nnop\n{pad}\n.globl g\ng: ret\n"
        );
        let object = assemble(dir, triple, "-relax", arch, &source);
        for (start, subalign) in [(0x10140, "64"), (0x101c0, "64"), (0x10010, "16"), (0x10008, "8"), (0x10040, "wide")]
        {
            let case = format!("{arch}-{start:x}-{subalign}");
            let script = dir.join(format!("{case}.ld"));
            std::fs::write(
                &script,
                format!("wide = 64;\nSECTIONS {{ . = {start:#x}; .text : SUBALIGN({subalign}) {{ *(.text.*) }} }}\n"),
            )
            .unwrap();
            for no_relax in [false, true] {
                let mut args = vec!["-T".to_owned(), script.display().to_string(), object.display().to_string()];
                args.extend(no_relax.then(|| "--no-relax".to_owned()));
                let output = dir.join(format!("{case}-{no_relax}"));
                args.extend(["-o".to_owned(), output.display().to_string()]);
                linked(dir, "ld.lld", &args.iter().map(String::as_str).collect::<Vec<_>>());
                let got = (symbol(&output, "f"), symbol(&output, "g"));
                assert_eq!((got.0 % 128, got.1 % 128), (0, 0), "{case}-{no_relax}: {got:x?}");
                let result = reference_lld(Flavor::LdLld).args(&args).output().unwrap();
                assert!(result.status.success(), "{case}: {}", String::from_utf8_lossy(&result.stderr));
                assert_eq!(got, (symbol(&output, "f"), symbol(&output, "g")), "{case}-{no_relax}: match reference LLD");
            }
        }
    }
}

/// Every section's padding depends on the size of all the sections before
/// it: laying out once per section would pass the limit on layouts.
#[test]
fn align_padding_under_subalign_settles_for_thousands_of_sections() {
    let dir = &scratch_dir();
    const SECTIONS: usize = 3000;
    for (arch, triple, attrs, code, low) in
        [("rv", "riscv64", "+c,+relax", "call _start", 2), ("la", "loongarch64", "+relax", "la.local $a0, _start", 4)]
    {
        let mut source = ".globl _start\n_start: nop\n".to_owned();
        for i in 0..SECTIONS {
            let nops = " nop\n".repeat(i * 7 % 5 + 1);
            source += &format!(
                ".section .text.f{i},\"ax\",@progbits\nf{i}: {code}\n{nops} .p2align 4\n.globl g{i}\ng{i}: nop\n"
            );
        }
        let object = assemble(dir, triple, attrs, arch, &source);
        let script = dir.join(format!("{arch}.ld"));
        std::fs::write(
            &script,
            format!("SECTIONS {{ . = 0x10000; .text : SUBALIGN({low}) {{ *(.text .text.*) }} }}\n"),
        )
        .unwrap();
        let output = dir.join(format!("{arch}.out"));
        let args = ["-T", script.to_str().unwrap(), object.to_str().unwrap(), "-o", output.to_str().unwrap()];
        linked(dir, "ld", &args);
        for i in (0..SECTIONS).step_by(97) {
            assert_eq!(symbol(&output, &format!("g{i}")) % 16, 0, "{arch}: g{i}");
        }
    }
}

/// An `--incremental` slot can keep its place while the code in it shrinks,
/// so an earlier call target moves away from a later call: the tail call
/// is short only where it still reaches.
#[test]
fn riscv_incremental_slots_hold_back_an_earlier_target_that_moves() {
    let dir = &scratch_dir();
    let caller = assemble(
        dir,
        "riscv64",
        "+c,+relax",
        "caller",
        ".globl last, back\nlast: tail f\nback: li a7, 93\n li a0, 7\n ecall\n",
    );
    for (calls, fill) in [(162, 1370), (163, 1360), (163, 1366), (164, 1350), (10, 1000)] {
        let callee = assemble(
            dir,
            "riscv64",
            "+c,+relax",
            &format!("callee-{calls}-{fill}"),
            &format!(
                ".globl _start, f\n_start:\n.rept {calls}\n call g\n.endr\n tail last\n.zero {fill}\n\
                 g: ret\nf: tail back\n"
            ),
        );
        for personality in ["ld", "ld.lld"] {
            let output = dir.join(format!("{calls}-{fill}-{personality}"));
            let paths = [&callee, &caller, &output].map(|path| path.to_str().unwrap());
            linked(dir, personality, &["--incremental", paths[0], paths[1], "-o", paths[2]]);
            let code = disassemble(&output);
            let call = code.split("<last>:").nth(1).unwrap().lines().nth(1).unwrap().to_owned();
            let target = format!("{:#x} <f>", symbol(&output, "f"));
            assert!(call.contains(&target), "{calls}-{fill} {personality}: {call} is not to {target}");
        }
    }
}

/// The same for a LoongArch `pcaddi`, whose place or target moves back
/// within a slot that stays.
#[test]
fn loongarch_incremental_slots_hold_back_the_end_that_moves() {
    let dir = &scratch_dir();
    // Pairs before the far end, that input's size, and code before the
    // other end in the next input.
    for (forward, pairs, size, gap) in [(true, 135_000, 2_000_000, 64), (false, 170_000, 2_790_000, 100_000)] {
        let (first, second) = if forward { (" la.pcrel $a0, far", "") } else { ("", " la.pcrel $a0, near") };
        let object = |name: &str, source: &str| {
            assemble(dir, "loongarch64", "+relax", &format!("{name}-{forward}"), source).to_str().unwrap().to_owned()
        };
        let fill = size - 8 * pairs;
        let a = object(
            "a",
            &format!(
                ".globl _start, near\n_start:\n.rept {pairs}\n la.pcrel $t0, _start\n.endr\n{first}\n\
                 .space {fill}\nnear: ret\n"
            ),
        );
        let b = object("b", &format!(".globl far\n.space {gap}\nfar:\n{second}\n ret\n"));
        for personality in ["ld", "ld.lld"] {
            let output = dir.join(format!("{forward}-{personality}"));
            linked(dir, personality, &["--incremental", &a, &b, "-o", output.to_str().unwrap()]);
            // The references to `_start` still relax, inside a slot that stays.
            let near = symbol(&output, "near") - symbol(&output, "_start");
            assert!(near < size - 3 * pairs, "{personality}: {near:#x}");
            assert!(symbol(&output, "far") - near > 1 << 20);
        }
    }
}

/// GNU ld adds a `%pcrel_lo`'s own addend, so gp must reach that too before
/// the pair's `auipc` goes. `x` lies at either end of what gp reaches.
#[test]
fn riscv_gp_pairs_hold_back_a_low_addend_out_of_reach() {
    let dir = &scratch_dir();
    for (at, addend, relaxed) in [(4088, "+4", true), (4088, "+8", false), (4092, "+4", false), (0, "-4", false)] {
        // Few and many relocations are paired differently.
        for more in [0, 8] {
            let source = format!(
                ".globl _start, x\n_start:\n.option push\n.option norelax\n la gp, __global_pointer$\n.option pop\n\
                 .L1: auipc a2, %pcrel_hi(x)\n lw a0, %pcrel_lo(.L1)(a2)\n lw a1, %pcrel_lo(.L1{addend})(a2)\n\
                 .rept {more}\n call _start\n.endr\n ret\n\
                 .section .sdata,\"aw\"\n.p2align 4\n.zero {at}\nx: .word 1, 2, 3, 4\n.zero 8096\n"
            );
            let object = assemble(dir, "riscv64", "+relax", &format!("low{at}{addend}{more}"), &source);
            linked(dir, "ld", &[object.to_str().unwrap(), "-o", "low"]);
            let code = disassemble(&dir.join("low"));
            let loads: Vec<_> = code.lines().filter(|line| line.contains("lw\t")).collect();
            assert_eq!(loads.len(), 2, "{code}");
            assert!(loads.iter().all(|line| line.contains("(gp)") == relaxed), "{at}{addend}: {code}");
        }
    }
}

/// `end` closes `.data` where, before relaxation, the 64-aligned `.sdata`
/// starts at gp's very reach. Shrinking the text moves `.data` down and not
/// `.sdata`, which crtbegin's `__TMC_LIST__` met in ordinary static links.
#[test]
fn riscv_gp_leaves_the_end_of_the_section_before_its_anchor_alone() {
    let dir = &scratch_dir();
    // One of these sizes ends `.data` on `.sdata`'s alignment.
    for size in (0..64).step_by(4) {
        for (kind, load) in [("pcrel", "lla a0, end"), ("abs", "lui a0, %hi(end)\n addi a0, a0, %lo(end)")] {
            let source = format!(
                ".globl _start, f\n_start: {load}\n lla a1, d\n call f\n ret\n\
                 .section .text.f,\"ax\"\nf: ret\n.data\n.space {size} + 4\nend:\n\
                 .section .sdata,\"aw\"\n.p2align 6\nd: .space 64\n.bss\n.space 8192\n"
            );
            let object = assemble(dir, "riscv64", "+relax", &format!("end{size}{kind}"), &source);
            linked(dir, "ld", &[object.to_str().unwrap(), "-o", "end"]);
            // The anchor's own first byte, which moves with gp, still relaxes.
            let code = disassemble(&dir.join("end"));
            assert!(code.contains("a1, gp, -0x800"), "{size} {kind}: {code}");
        }
    }
}

/// The same for `alone`, in an empty `.data` that starts where `.sdata`
/// does before relaxation, on an alignment of its own.
#[test]
fn riscv_gp_leaves_a_label_in_an_empty_section_before_its_anchor_alone() {
    let dir = &scratch_dir();
    for calls in 0..32 {
        for (kind, load) in [("pcrel", "lla a0, alone"), ("abs", "lui a0, %hi(alone)\n addi a0, a0, %lo(alone)")] {
            let source = format!(
                ".globl _start\n_start: {load}\n lla a1, d\n.rept {calls}\n call f\n.endr\n ret\nf: ret\n\
                 .section .data.rel.ro,\"aw\"\n.p2align 5\n.space 1000\n\
                 .data\n.p2align 6\nalone:\n\
                 .section .sdata,\"aw\"\n.p2align 7\nd: .space 2032\n.bss\n.space 8192\n"
            );
            let object = assemble(dir, "riscv64", "+relax", &format!("alone{calls}{kind}"), &source);
            linked(dir, "ld", &["-z", "norelro", object.to_str().unwrap(), "-o", "alone"]);
            let code = disassemble(&dir.join("alone"));
            assert!(code.contains("a1, gp, -0x800"), "{calls} {kind}: {code}");
        }
    }
}

/// crtbegin's `__TMC_END__` labels an empty `.tm_clone_table`, aligned as
/// `.sdata` after it is: the two cannot part, so gp reaches the label. That
/// it is dropped does not keep gp from the other data either.
#[test]
fn riscv_gp_reaches_a_label_in_an_empty_section_that_stays_at_its_anchor() {
    let dir = &scratch_dir();
    let source = ".globl _start\n_start: lla a0, end\n lla a1, zero\n lla a2, word\n.rept 9\n call f\n.endr\n ret\nf: ret\n.data\n.space 1000\n\
                  .section .tm_clone_table,\"aw\"\n.p2align 3\nend:\n\
                  .section .sdata,\"aw\"\n.p2align 3\nword: .space 8\n.bss\nzero: .space 8192\n";
    let object = assemble(dir, "riscv64", "+relax", "stays", source);
    linked(dir, "ld", &[object.to_str().unwrap(), "-o", "stays"]);
    let code = disassemble(&dir.join("stays"));
    for access in ["a0, gp, -0x800", "a1, gp, -0x7f8", "a2, gp, -0x800"] {
        assert!(code.contains(access), "{access}: {code}");
    }
}

/// The same with no `.data` and the lazily bound `.got.plt` before both,
/// whose reserved words are the last of RELRO, or with `.got`, all of which is.
#[test]
fn riscv_gp_reaches_a_label_in_an_empty_section_after_relro() {
    let dir = &scratch_dir();
    let source = ".globl _start\n_start: lla a0, end\n call imported\n ret\n\
                  .section .tm_clone_table,\"aw\"\n.p2align 3\nend:\n\
                  .section .sdata,\"aw\"\n.p2align 3\n.space 8\n.bss\n.space 8192\n";
    let library = assemble(dir, "riscv64", "", "library", ".globl imported\nimported: ret\n");
    linked(dir, "ld", &["-shared", library.to_str().unwrap(), "-o", "library.so"]);
    let object = assemble(dir, "riscv64", "+relax", "after", source);
    for binding in ["lazy", "now"] {
        linked(dir, "ld", &["-z", binding, object.to_str().unwrap(), "library.so", "-o", "after"]);
        let code = disassemble(&dir.join("after"));
        assert!(code.contains("a0, gp, -0x800"), "{binding}: {code}");
    }
}

/// Two of the places GNU ld may put gp at agree before relaxation, 2 KiB past
/// `.sdata` and 2 KiB before the end of `.sbss`, or nearly so. Here `.sdata`
/// is read-only, so a page boundary between them lets either one win.
#[test]
fn riscv_gp_holds_back_where_its_anchor_can_change() {
    let dir = &scratch_dir();
    for small in (1920..=2176).step_by(64) {
        // One of these sizes ends `.sdata` on a page.
        for data in (0..4096).step_by(128) {
            let source = format!(
                ".globl _start\n_start: lla a0, first\n lla a1, last\n lla a2, zero\n lla a3, zeroes\n\
                 .rept 40\n call f\n.endr\n ret\nf: ret\n.data\n.space {data}\n\
                 .section .srodata,\"a\"\n.p2align 7\nfirst: .space 2040\nlast: .space 8\n\
                 .section .sbss,\"aw\",@nobits\n.p2align 7\nzero: .space {small} - 8\nzeroes: .space 8\n"
            );
            let object = assemble(dir, "riscv64", "+relax", &format!("either{small}-{data}"), &source);
            linked(dir, "ld", &["-z", "norelro", object.to_str().unwrap(), "-o", "either"]);
        }
    }
}

/// An empty `.sbss` is not in the image, but the image ends at its alignment:
/// 2 KiB before that end takes over from 2 KiB past `.data` as gp's place.
#[test]
fn riscv_gp_counts_the_alignment_of_an_empty_section() {
    let dir = &scratch_dir();
    for calls in 0..64 {
        let source = format!(
            ".attribute arch, \"rv64i2p1\"\n.globl _start\n_start: lla a0, first\n\
             .rept {calls}\n call f\n.endr\n ret\nf: ret\n.space 200\n.data\n.p2align 2\nfirst: .space 2032\n.bss\n\
             .section .sbss,\"aw\",@nobits\n.p2align 7\nempty:\n\
             .section .tm_clone_table,\"aw\"\n.p2align 2\n.space 2040\n"
        );
        let object = assemble(dir, "riscv64", "+relax", &format!("empty{calls}"), &source);
        linked(dir, "ld", &[object.to_str().unwrap(), "-o", "empty"]);
    }
}

/// `. = ALIGN(64)` between the small data's parts pads by where the section
/// starts, which moves as code shrinks: `last` can end up out of gp's reach.
#[test]
fn riscv_gp_holds_back_for_a_script_that_aligns_inside_its_anchor() {
    let dir = &scratch_dir();
    std::fs::write(
        dir.join("inner.ld"),
        "SECTIONS { . = 0x10000; .text : { *(.text) } . += 0x1000;\n\
         .data : { __global_pointer$ = . + 0x800; *(.a) . = ALIGN(64); *(.b) } }\n",
    )
    .unwrap();
    for calls in 0..16 {
        for (kind, load) in [("pcrel", "lla a0, "), ("abs", "lui a0, %hi(X)\n addi a0, a0, %lo(X)")] {
            let load = |name: &str| if kind == "abs" { load.replace('X', name) } else { format!("{load}{name}") };
            let source = format!(
                ".globl _start\n_start:\n.rept {calls}\n call f\n.endr\n {}\n {}\n ret\nf: ret\n\
                 .section .a,\"aw\"\n.p2align 2\nfirst: .word 1\n\
                 .section .b,\"aw\"\n.p2align 2\n.space 4060\nlast: .word 2\n",
                load("first"),
                load("last"),
            );
            let object = assemble(dir, "riscv64", "+c,+relax", &format!("inner{calls}{kind}"), &source);
            linked(dir, "ld", &["-T", "inner.ld", object.to_str().unwrap(), "-o", "inner"]);
            // No padding is between gp's place and `first`.
            let code = disassemble(&dir.join("inner"));
            assert!(code.contains("a0, gp, -0x800"), "{calls} {kind}: {code}");
        }
    }
}

/// Firmware puts `.bss` right after `.data` in one region, whatever it puts in
/// another between them, so both keep their distance to gp but for alignments between them. `last` is at the end of
/// gp's reach, and the text's size moves the two where they follow it.
#[test]
fn riscv_gp_reaches_sections_the_script_puts_after_its_anchor() {
    let dir = &scratch_dir();
    let own_region = "MEMORY { rom : ORIGIN = 0x10000, LENGTH = 64K\n ram : ORIGIN = 0x20000, LENGTH = 64K }\n\
                      SECTIONS { .text : { *(.text) } >rom .data : { DATA } >ram AT>rom\n\
                      .elsewhere : { . = 64; *(.elsewhere) } >rom\n\
                      . = ALIGN(4); .bss (NOLOAD) : { *(.bss) } >ram }\n";
    let after_text =
        "SECTIONS { . = 0x10000; .text : { *(.text) } .data : { DATA } . = ALIGN(64); .bss : { *(.bss) } }";
    let elsewhere = "SECTIONS { . = 0x10000; .text : { *(.text) } .data : { DATA } .bss 0x10800 : { *(.bss) } }";
    for (name, script) in [("own", own_region), ("after", after_text), ("elsewhere", elsewhere)] {
        let data = "__global_pointer$ = . + 0x800; *(.data)";
        std::fs::write(dir.join(format!("{name}.ld")), script.replace("DATA", data)).unwrap();
        for calls in 0..16 {
            let source = format!(
                ".globl _start\n_start:\n.rept {calls}\n call f\n.endr\n lla a0, first\n lla a1, last\n ret\nf: ret\n\
                 .data\n.p2align 2\n.word 1\n.bss\n.p2align 2\n.space 64\nfirst: .space 3980\nlast: .word 0\n"
            );
            let object = assemble(dir, "riscv64", "+c,+relax", &format!("follow{calls}"), &source);
            let map = format!("{name}.ld");
            linked(dir, "ld", &["-T", &map, object.to_str().unwrap(), "-o", "follow"]);
            let code = disassemble(&dir.join("follow"));
            assert_eq!(code.contains("a0, gp, "), name != "elsewhere", "{name} {calls}: {code}");
            // After the text, the padding before `.bss` decides; the link must not overflow.
            if name != "after" {
                assert_eq!(code.contains("a1, gp, "), name == "own", "{name} {calls}: {code}");
            }
        }
    }
}

/// `.data . :` starts where the code ends, on less than its alignment. How far
/// `last` is behind that place depends on it, in `.data` and in what follows.
#[test]
fn riscv_gp_holds_back_where_the_script_starts_its_anchor_unaligned() {
    let dir = &scratch_dir();
    for (name, script) in [
        ("behind", ".data . : { GP *(.data) } .bss : { *(.bss) }"),
        ("inside", ".data . : { GP *(.data) *(.bss) }"),
        ("less", ".data ALIGN(2) : { GP *(.data) } .bss : { *(.bss) }"),
    ] {
        let script = script.replace("GP", "__global_pointer$ = . + 0x800;");
        let script = format!("SECTIONS {{ . = 0x10000; .text : {{ *(.text) }} {script} }}");
        std::fs::write(dir.join(format!("{name}.ld")), script).unwrap();
    }
    for (calls, odd) in (1..5).flat_map(|calls| [(calls, ""), (calls, "nop")]) {
        for space in (4060..4092).step_by(2) {
            let source = format!(
                ".globl _start\n_start:\n.rept {calls}\n call f\n.endr\n {odd}\n lla a0, last\n ret\nf: ret\n\
                 .data\n.p2align 3\n.dword 1\n.bss\n.p2align 3\n.space {space}\nlast: .byte 0\n"
            );
            let object = assemble(dir, "riscv64", "+c,+relax", "unaligned", &source);
            for name in ["behind", "inside", "less"] {
                let map = format!("{name}.ld");
                linked(dir, "ld", &["-T", &map, object.to_str().unwrap(), "-o", "unaligned"]);
                if space == 4060 {
                    let code = disassemble(&dir.join("unaligned"));
                    assert!(code.contains("a0, gp, "), "{name} {calls}: {code}");
                }
            }
        }
    }
}

/// Firmware keeps fast code in RAM beside the data. gp set behind that code
/// moves by any number of instructions, `.bss` only by its alignment.
#[test]
fn riscv_gp_holds_back_where_the_script_sets_it_behind_code() {
    let dir = &scratch_dir();
    let own = ".data : { *(.data) } .fast : { *(.fast) } GP .bss : { *(.bss) }";
    let shared = ".data : { *(.data) *(.fast) GP } .bss : { *(.bss) }";
    for (name, script) in [("own", own), ("shared", shared)] {
        let script = script.replace("GP", "__global_pointer$ = . + 0x800;");
        let script = format!("SECTIONS {{ . = 0x10000; .text : {{ *(.text) }} {script} }}");
        std::fs::write(dir.join(format!("{name}.ld")), script).unwrap();
    }
    for calls in 1..5 {
        for space in (4040..4092).step_by(2) {
            let source = format!(
                ".globl _start\n_start: call fast\n lla a0, last\n ret\n.data\n.p2align 4\n.dword 1\n\
                 .section .fast,\"ax\"\n.p2align 4\nfast:\n.rept {calls}\n call f\n.endr\n ret\nf: ret\n\
                 .bss\n.p2align 4\n.space {space}\nlast: .byte 0\n"
            );
            let object = assemble(dir, "riscv64", "+c,+relax", "behind", &source);
            for name in ["own", "shared"] {
                let map = format!("{name}.ld");
                linked(dir, "ld", &["-T", &map, object.to_str().unwrap(), "-o", "behind"]);
                if space == 4040 {
                    let code = disassemble(&dir.join("behind"));
                    assert!(code.contains("a0, gp, "), "{name} {calls}: {code}");
                }
            }
        }
    }
}

/// The same for calls from one output section to another: embedded scripts
/// give the vectors, the startup code and the rest one each.
#[test]
fn riscv_calls_relax_between_sections_the_script_puts_together() {
    let dir = &scratch_dir();
    let source = ".globl _start\n_start:\n call one\n call two\n call three\n ret\n\
                  .section .one,\"ax\"\none: call _start\n ret\n.section .two,\"ax\"\ntwo: call one\n ret\n\
                  .section .three,\"ax\"\nthree: call two\n ret\n";
    let object = assemble(dir, "riscv32", "+relax", "calls", source);
    let script = "MEMORY { rom : ORIGIN = 0x10000, LENGTH = 64K\n ram : ORIGIN = 0x20000, LENGTH = 64K }\n\
                  SECTIONS { .text : { *(.text) } >rom . = ALIGN(64); .one : ALIGN(16) { *(.one) } >rom\n\
                  .two : { *(.two) } >rom .three : { *(.three) } >ram AT>rom }\n";
    std::fs::write(dir.join("calls.ld"), script).unwrap();
    for flavor in ["ld", "ld.lld"] {
        linked(dir, flavor, &["-T", "calls.ld", object.to_str().unwrap(), "-o", "calls"]);
        let code = disassemble(&dir.join("calls"));
        // Only the call into RAM and the one out of it stay long.
        assert_eq!(code.matches("auipc").count(), 2, "{flavor}: {code}");
    }
}

/// `.pad` lies between the two in RAM, by an alias of that region or by its
/// attributes. Its end stays while the calls in front of it shrink, so `far`
/// gets out of a `jal`'s reach.
#[test]
fn riscv_calls_stay_long_across_a_section_the_script_puts_in_ram_by_another_name() {
    let dir = &scratch_dir();
    let source = ".globl _start\n_start: ret\n.space 50108\n.section .near,\"ax\"\n.rept 3000\n call f\n.endr\n\
                  call far\n ret\nf: ret\n.space 1030000\n.section .pad,\"ax\"\n nop\n\
                  .section .far,\"ax\"\nfar: ret\n";
    let object = assemble(dir, "riscv64", "+c,+relax", "far", source);
    for (name, alias, region) in [("alias", "REGION_ALIAS(\"FAST\", ram);", ">FAST"), ("attributes", "", "")] {
        let script = format!(
            "MEMORY {{ ram (rwx) : ORIGIN = 0x4000000, LENGTH = 32M }}\n{alias}\n\
             SECTIONS {{ .text : {{ *(.text) }} >ram .near : {{ *(.near) }} >ram\n\
             .pad : {{ *(.pad) . = ALIGN(0x10000); }} {region} .far : {{ *(.far) }} >ram }}"
        );
        let map = format!("{name}.ld");
        std::fs::write(dir.join(&map), script).unwrap();
        for flavor in ["ld", "ld.lld"] {
            linked(dir, flavor, &["-T", &map, object.to_str().unwrap(), "-o", "far"]);
        }
    }
}

/// Calls in RV32 firmware take two bytes up to 2 KiB away. Only what the script
/// aligns inside the section counts against that, and the calls that go move
/// `far` against it, at the end of the reach.
#[test]
fn riscv_scripted_sections_take_compressed_calls() {
    let dir = &scratch_dir();
    for (align, held_back) in [(4, 4), (64, 64)] {
        let script = format!("SECTIONS {{ . = 0x10000; .text : {{ *(.text) . = ALIGN({align}); *(.far) }} }}");
        std::fs::write(dir.join("short.ld"), script).unwrap();
        for space in (1900..2060).step_by(10) {
            let source = format!(
                ".globl _start\n_start:\n call near\n call near\n call far\nnear: ret\n .space {space}\n\
                 .section .far,\"ax\"\nfar: ret\n"
            );
            let object = assemble(dir, "riscv32", "+c,+relax", "short", &source);
            linked(dir, "ld", &["-m", "elf32lriscv", "-T", "short.ld", object.to_str().unwrap(), "-o", "short"]);
            let at = |name| symbol(&dir.join("short"), name);
            let calls = at("near") - at("_start");
            // Calls are measured before any shrinks.
            let short = at("far") - at("_start") < 2030 - held_back;
            assert!(if short { calls == 6 } else { calls <= 8 }, "{align} {space}: {calls}");
        }
    }
}

/// The same for offsets from the thread pointer, and for a template that a
/// script read as LLD does starts on less than its largest alignment.
#[test]
fn thread_offsets_hold_back_for_a_script_that_aligns_inside_the_template() {
    let dir = &scratch_dir();
    let script = |name: &str, inner: &str| {
        let text = format!(
            "SECTIONS {{ . = 0x10000; .text : {{ *(.text) }} . += 0x1000;\n\
             .tdata : {{ *(.a) {inner} *(.b) }} .tbss : {{ *(.tbss) }} }}\n"
        );
        std::fs::write(dir.join(name), text).unwrap();
    };
    script("inner.ld", ". = ALIGN(64);");
    script("start.ld", "");
    let riscv = |name: &str| {
        format!(" lui a0, %tprel_hi({name})\n add a0, a0, tp, %tprel_add({name})\n addi a0, a0, %tprel_lo({name})\n")
    };
    let loongarch = |name: &str| {
        [("HI20", "lu12i.w $a0, 0"), ("ADD", "add.d $a0, $a0, $tp"), ("LO12", "addi.d $a0, $a0, 0")]
            .map(|(part, code)| {
                format!(" .reloc ., R_LARCH_TLS_LE_{part}_R, {name}\n .reloc ., R_LARCH_RELAX, 0\n {code}\n")
            })
            .concat()
    };
    let targets = [
        ("riscv64", "+c,+relax", ["first", "last"].map(riscv).concat(), " lla a0, f\n call f\n"),
        ("loongarch64", "+relax", ["first", "last"].map(loongarch).concat(), " la.pcrel $a0, f\n"),
    ];
    for (triple, attributes, loads, shrinks) in targets {
        for count in 0..16 {
            for (name, rest) in [
                ("inner", ".section .b,\"awT\"\n.p2align 2\n.space 1984\nlast: .word 2\n"),
                ("start", ".section .tbss,\"awT\",@nobits\n.p2align 6\n.space 1972\nlast: .word 0\n"),
            ] {
                let source = format!(
                    ".globl _start\n_start:\n.rept {count}\n{shrinks}.endr\n{loads} nop\nf: ret\n\
                     .section .a,\"awT\"\n.p2align 2\nfirst: .word 1\n.space 28\n{rest}"
                );
                let object = assemble(dir, triple, attributes, &format!("{triple}{name}{count}"), &source);
                for personality in ["ld", "ld.lld"] {
                    let script = format!("{name}.ld");
                    linked(dir, personality, &["-T", &script, object.to_str().unwrap(), "-o", "threads"]);
                    // The first variable needs no high part anywhere.
                    let code = disassemble(&dir.join("threads"));
                    let high = code.lines().filter(|line| line.contains("lui\t") || line.contains("lu12i.w")).count();
                    assert!(high <= 1, "{triple} {name} {count} {personality}: {code}");
                }
            }
        }
    }
}

/// Merging places a section's constants one by one: an offset from the
/// section's symbol says nothing of how far from gp that constant is.
#[test]
fn riscv_gp_leaves_offsets_into_merged_sections_alone() {
    let dir = &scratch_dir();
    let constants = |body: &str| format!(".section .srodata.cst8,\"aM\",@progbits,8\n.p2align 3\n{body}");
    // `b`'s two constants merge with the first and last of `a`'s.
    let a = constants(".dword -1\n.set i, 0\n.rept 900\n.dword i\n.set i, i + 1\n.endr\n.dword -2\n");
    let b = format!(
        ".globl _start\n_start:\n lui a5, %hi(.srodata.cst8)\n ld a0, %lo(.srodata.cst8)(a5)\n\
         lui a5, %hi(.srodata.cst8+8)\n ld a1, %lo(.srodata.cst8+8)(a5)\n ret\n{}",
        constants(".dword -1\n.dword -2\n")
    );
    let a = assemble(dir, "riscv64", "+relax", "merged-a", &a);
    let b = assemble(dir, "riscv64", "+relax", "merged-b", &b);
    std::fs::write(
        dir.join("merged.ld"),
        "SECTIONS { . = 0x10000; .text : { *(.text*) } . = 0x20000; \
         .srodata : { __global_pointer$ = . + 0x800; *(.srodata.*) } }",
    )
    .unwrap();
    for (personality, option) in [("ld", "--relax"), ("ld.lld", "--relax-gp")] {
        let args = [option, "-T", "merged.ld", a.to_str().unwrap(), b.to_str().unwrap(), "-o", "merged"];
        linked(dir, personality, &args);
        let code = disassemble(&dir.join("merged"));
        assert!(code.contains("lui\ta5"), "{personality}: {code}");
    }
}

/// ld.lld's `w@plt - .` of a weak name nothing defines is its addend, a null
/// a relative pointer's reader can test for, wherever the word lies.
#[test]
fn riscv_lld_relative_word_to_an_undefined_weak_function_is_null() {
    let dir = &scratch_dir();
    let source = ".globl _start\n.weak w\n_start: ret\n.data\n\
                  .reloc ., R_RISCV_PLT32, w\n.word 0\n.reloc ., R_RISCV_PLT32, w+8\n.word 0\n";
    let object = assemble(dir, "riscv64", "", "weak-word", source);
    for data in ["0x20000", "0x100001000"] {
        let text = if data == "0x20000" { "0x10000" } else { "0x100000000" };
        let args = ["-Ttext", text, "-Tdata", data, object.to_str().unwrap(), "-o", "weak-word"];
        linked(dir, "ld.lld", &args);
        let address = u64::from_str_radix(&data[2..], 16).unwrap();
        assert_eq!(read_at_va(&dir.join("weak-word"), address, 8), [0, 0, 0, 0, 8, 0, 0, 0], "{data}");
    }
}

fn disassemble(image: &Path) -> String {
    let out = Command::new("llvm-objdump").args(["-d", "--no-show-raw-insn"]).arg(image).checked_output();
    String::from_utf8(out.stdout).unwrap()
}

/// GNU ld 2.44 (LoongArch) rewrites an executable's
/// `pcalau12i`+`ld.d` initial-exec pair that carries `R_LARCH_RELAX`
/// markers, against a thread-local the executable defines, to local-exec:
/// `li.w $a0, 0x10` with relaxation, `lu12i.w`+`ori` under `--no-relax`,
/// and the image has no `.got` (non-PIE and PIE alike).
#[test]
fn a34_relax_02_gnu_loongarch_relaxable_ie_becomes_le() {
    let dir = &scratch_dir();
    assemble(
        dir,
        "loongarch64",
        "+relax",
        "t",
        ".text\n.globl _start\n_start:\n\
         .reloc ., R_LARCH_TLS_IE_PC_HI20, t2\n.reloc ., R_LARCH_RELAX\n pcalau12i $a0, 0\n\
         .reloc ., R_LARCH_TLS_IE_PC_LO12, t2\n.reloc ., R_LARCH_RELAX\n ld.d $a0, $a0, 0\n ret\n\
         .section .tbss,\"awT\",@nobits\n.space 0x10\nt2: .space 0x10\n",
    );
    let mut failures = Vec::new();
    for (options, out) in [(&[][..], "relax"), (&["--no-relax"][..], "norelax"), (&["-pie"][..], "pie")] {
        let mut args = options.to_vec();
        args.extend(["t.o", "-o", out]);
        linked(dir, "ld", &args);
        let text = disassemble(&dir.join(out));
        if text.contains("pcalau12i") || text.contains("ld.d") {
            failures.push(format!("{out}: initial-exec GOT load kept:\n{text}"));
        }
    }
    assert!(failures.is_empty(), "{failures:#?}");
}

/// GNU ld 2.44's default riscv64 script sets
/// `__global_pointer$ = MIN(__SDATA_BEGIN__ + 0x800, MAX(__DATA_BEGIN__ +
/// 0x800, __BSS_END__ - 0x800))`; when the data is about 4 KiB that is
/// `__BSS_END__ - 0x800`, which does not move with `.data` when shrinking
/// text slides `.data` down under a 64-byte-aligned `.bss`. GNU ld links
/// the input below (it keeps `x`'s `lui`/`lw`, which it would otherwise
/// move onto gp).
#[test]
fn a34_relax_03_gp_window_when_gp_follows_bss_end() {
    let dir = &scratch_dir();
    assemble(
        dir,
        "riscv64",
        "+c,+relax",
        "t",
        ".globl _start\n_start:\n tail g\n lui a0, %hi(x)\n lw a0, %lo(x)(a0)\n\
         lui a1, %hi(y)\n lw a1, %lo(y)(a1)\ng: ret\n\
         .data\n.p2align 3\nw: .quad 0\nx: .quad 0\n\
         .section .sdata,\"aw\"\ny: .word 1\n.bss\n.p2align 6\nz: .space 4048\n",
    );
    linked(dir, "ld", &["t.o", "-o", "t"]);
    // The same assumption with a script that sets gp in the gap after
    // `.data`: gp follows `.data`'s end, `.sdata` (16-aligned) does not.
    assemble(
        dir,
        "riscv64",
        "+c,+relax",
        "s",
        ".globl _start\n_start:\n tail g\n lui a0, %hi(y)\n lw a0, %lo(y)(a0)\ng: ret\n\
         .data\n.p2align 2\nw: .space 12\n.section .sdata,\"aw\"\n.p2align 4\nq: .space 4088\ny: .word 0\n",
    );
    std::fs::write(
        dir.join("s.ld"),
        "SECTIONS { . = 0x10000; .text : { *(.text) } .data : { *(.data) } \
         __global_pointer$ = . + 0x800; .sdata : { *(.sdata) } }\n",
    )
    .unwrap();
    linked(dir, "ld", &["-T", "s.ld", "s.o", "-o", "s"]);
}

/// LLD rewrites the legacy LA32 PCALA initial-exec pair to a local-exec
/// constant. Spell its relocations explicitly: LLVM 22's `la.tls.ie` pseudo
/// now emits PCADD relocations, which LLD 23 also leaves as a GOT load.
#[test]
fn a34_relax_04_lld_loongarch32_ie_becomes_le() {
    let dir = &scratch_dir();
    assemble(
        dir,
        "loongarch32",
        "+relax",
        "t",
        ".text\n.globl _start\n_start:\n\
         .reloc ., R_LARCH_TLS_IE_PC_HI20, t1\n.reloc ., R_LARCH_RELAX\n pcalau12i $a0, 0\n\
         .reloc ., R_LARCH_TLS_IE_PC_LO12, t1\n.reloc ., R_LARCH_RELAX\n ld.w $a0, $a0, 0\n ret\n\
         .section .tbss,\"awT\",@nobits\n.space 16\nt1: .space 4\n",
    );
    for flags in [&[][..], &["--no-relax"][..], &["-pie"][..]] {
        let args = [&["t.o", "-o", "t"][..], flags].concat();
        linked(dir, "ld.lld", &args);
        let image = dir.join("t");
        let text = disassemble(&image);
        assert!(
            !text.contains("pcalau12i") && !text.contains("ld.w") && text.contains("ori"),
            "{flags:?}: initial-exec GOT load kept:\n{text}"
        );
        // ori $a0, $zero, 16 must materialize this thread-local's TP offset.
        let code = read_at_va(&image, symbol(&image, "_start"), 8);
        assert!(code.as_chunks::<4>().0.contains(&[0x04, 0x40, 0x80, 0x03]), "{text}");
        let sections = readelf_stdout(&["-SW"], &image);
        assert!(!sections.lines().any(|line| line.split_whitespace().any(|column| column == ".got")), "{sections}");
    }
}

/// Programs whose relaxed layout moves two places apart by more than either
/// section's own alignment tells. Each links without relaxation, so it has
/// to link with it: the linker plans once and refuses what no longer reaches.
#[test]
fn riscv_relaxation_holds_back_for_every_boundary_that_drifts() {
    let dir = &scratch_dir();
    let gp = ".globl _start\n_start: lla a0, last\n.rept CALLS\n call f\n.endr\n ret\nf: ret\n.space 200\n";
    let code = ".globl _start\n_start: ";
    for (name, args, start, rest) in [
        // Without .sdata gp follows the end of .data, not the .bss there.
        ("end", &[][..], gp, ".data\n.space 1060\n.bss\n.p2align 6\n.space 4080\nlast: .word 0\n.space 8192\n"),
        // That end also takes over from the image's as gp's anchor.
        (
            "rival",
            &[],
            gp,
            ".data\n.space 1044\n.section .sbss,\"aw\",@nobits\n.p2align 6\n.space 8\n\
             .bss\n.p2align 2\n.space 4056\nlast: .word 0\n",
        ),
        // Code between data and gp pads too.
        (
            "ramfunc",
            &[],
            gp,
            ".data\n.p2align 3\n.space 0x2e8\nlast: .space 0x818\n.section .ramfunc,\"awx\"\n.option norelax\n\
             .p2align 8\n ret\n.section .sdata,\"aw\"\n.p2align 3\n.space 8\n.bss\n.space 0x6f0\n",
        ),
        // The image's end is rounded to a word.
        (
            "word",
            &[],
            gp,
            ".space 4 - 4 * (CALLS & 1)\n.data\n.space 530\nlast: .space 2030\n.section .sdata,\"aw\"\n.space 16\n\
             .section .bss,\"aw\",@nobits\n.space 2048\n",
        ),
        // `e` ends the section before the one it seems to lie in.
        (
            "label",
            &[],
            code,
            "j go\n.rept CALLS\n call f\n.endr\nf: ret\n.space 24\ngo: ret\n.option norelax\n.p2align 6\n\
             .option relax\ne:\n.section .text.b,\"ax\"\n.option norelax\n.p2align 6\nb: ret\n.space 2044\n\
             .option relax\n tail e\n",
        ),
        // The symbol and the target are on two sides of the call.
        (
            "addend",
            &[],
            code,
            "nop\n call f\n.reloc ., R_RISCV_CALL_PLT, _start + 2054\n.reloc ., R_RISCV_RELAX\n .4byte 0x317, 0x30067\nf: ret\n.space 3000\n",
        ),
        // `-n` puts the data in the text's segment, but not on its page.
        (
            "nmagic",
            &["-n"],
            code,
            "j 2f\n call f\nf: ret\n.space 3702 + 4 * CALLS\nback: ret\n2: ret\n.data\n.word 1\n\
             .section .ramfunc,\"awx\"\n tail back\n",
        ),
        // The data moves up a page, and the call down behind other calls.
        (
            "page",
            &["-z", "separate-code"],
            code,
            ".rept 8 * CALLS\n call f\n.endr\n call t\n.space 0x81000 - 64 * CALLS - 10\nf: ret\n\
             .section .data.rel.ro,\"aw\"\n.p2align 3\n.space 4096\n.data\n.space 4096\n\
             .section .ramfunc,\"awx\"\n.space 0x7c000 + 64 * CALLS\nt: ret\n",
        ),
    ] {
        for calls in 0..64 {
            let source =
                format!(".attribute arch, \"rv64i2p1_c2p0\"\n{start}{rest}").replace("CALLS", &calls.to_string());
            let object = assemble(dir, "riscv64", "+c,+relax", &format!("{name}{calls}"), &source);
            linked(dir, "ld", &[args, &["-m", "elf64lriscv", object.to_str().unwrap(), "-o", name]].concat());
        }
    }
}

/// A script that sets gp between two sections lets the next one round to its
/// own alignment, or what the script aligns to, as code before both shrinks.
#[test]
fn riscv_gp_set_between_script_sections_keeps_its_distance_to_the_next() {
    let dir = &scratch_dir();
    for (name, script) in [
        ("section", "__global_pointer$ = ALIGN(16); .sdata : ALIGN(128) { *(.sdata) }"),
        ("dot", "__global_pointer$ = ALIGN(16); . = ALIGN(128); .sdata : { *(.sdata) }"),
        ("symbol", "start = ALIGN(16); .sdata : ALIGN(128) { *(.sdata) } __global_pointer$ = MIN(start, . + 0x1000);"),
    ] {
        let script =
            format!("ENTRY(_start) SECTIONS {{ . = 0x10000; .text : {{ *(.text*) }} . = ALIGN(16); {script} }}");
        let path = dir.join(format!("{name}.ld"));
        std::fs::write(&path, script).unwrap();
        for calls in 0..64 {
            let source = format!(
                ".attribute arch, \"rv64i2p1_c2p0\"\n.globl _start\n_start: lla a0, last\n.rept {calls}\n call f\n.endr\n\
                 ret\nf: ret\n.section .sdata,\"aw\"\n.space 1980\nlast: .word 0\n"
            );
            let object = assemble(dir, "riscv64", "+c,+relax", &format!("{name}{calls}"), &source);
            let args = ["-m", "elf64lriscv", "-T", path.to_str().unwrap(), object.to_str().unwrap(), "-o", name];
            linked(dir, "ld", &args);
        }
    }
}
