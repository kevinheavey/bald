#![cfg(target_os = "linux")]
use crate::support::{run, symbol};
use bald_test_support_base::bald_bfd_executable;
use bald_test_support_base::elf_tools::available;
use bald_test_support_drivers::{CheckedCommand, command_in, scratch_dir};

/// GNU ld 2.44 (never relaxes) and LLD 23 (`tryRelaxAdrpLdr` checks the final
/// distance) keep the `adrp`/`ldr` GOT load of a target more than ±4 GiB from
/// the site, so `.hi 0x200000000 : { *(.hi) }` holding only the label `far`
/// links and the load yields 0x200000000.
#[test]
fn aarch64_got_load_of_label_in_far_empty_section_keeps_its_slot() {
    for tool in ["aarch64-linux-gnu-as", "nm"] {
        if !available(tool) {
            eprintln!("skipping: {tool} is not available");
            return;
        }
    }
    let dir = &scratch_dir();
    std::fs::write(
        dir.join("start.s"),
        ".text\n.globl _start\n.type _start,%function\n_start:\n\
         adrp x0, :got:far\nldr x0, [x0, :got_lo12:far]\n\
         movz x1, #:abs_g3:far\nmovk x1, #:abs_g2_nc:far\n\
         movk x1, #:abs_g1_nc:far\nmovk x1, #:abs_g0_nc:far\n\
         cmp x0, x1\ncset x0, ne\nmov x8, #93\nsvc #0\n",
    )
    .unwrap();
    std::fs::write(dir.join("marker.s"), ".section .hi,\"a\"\n.globl far\nfar:\n").unwrap();
    std::fs::write(
        dir.join("far.ld"),
        "SECTIONS { . = 0x400000; .text : { *(.text) } . = ALIGN(0x10000);\n\
         .got : { *(.got) *(.got.plt) } .data : { *(.data) } .bss : { *(.bss) }\n\
         .hi 0x200000000 : { *(.hi) } }\n",
    )
    .unwrap();
    for name in ["start", "marker"] {
        run(command_in("aarch64-linux-gnu-as", dir).input_output(format!("{name}.s"), format!("{name}.o")), "assemble");
    }
    let qemu = ["qemu-aarch64", "qemu-aarch64-static"].into_iter().find(|tool| available(tool));
    for personality in ["ld", "ld.lld"] {
        bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), dir.join(personality)).unwrap();
        for (placement, arguments) in
            [("script", vec!["-T", "far.ld"]), ("section-start", vec!["--section-start=.hi=0x200000000"])]
        {
            let image = format!("{personality}-{placement}.out");
            run(
                command_in(dir.join(personality), dir)
                    .args(["-static", "-e", "_start", "start.o", "marker.o"])
                    .args(arguments)
                    .args(["-o", &image]),
                &format!("bald {personality}/{placement}: GNU ld 2.44 and LLD 23 both link this"),
            );
            assert_eq!(symbol(dir, &image, "far"), 0x2_0000_0000, "{personality}/{placement}");
            if let Some(qemu) = qemu {
                run(command_in(qemu, dir).arg(&image), &format!("{personality}/{placement}: GOT load must give far"));
            }
        }
    }
}

/// GNU ld 2.44 drops the empty output section `.hi` but
/// `_bfd_fix_excluded_sec_syms` keeps its symbols' addresses: `ld
/// --section-start=.hi=0x20000000 a.o hi.o` gives `far` = 0x20000000 (in the
/// symbol table and in `.quad far`). Same on x86-64 and AArch64.
#[test]
fn gnu_section_start_of_empty_orphan_keeps_its_symbol_address() {
    for tool in ["as", "nm", "objdump"] {
        if !available(tool) {
            eprintln!("skipping: {tool} is not available");
            return;
        }
    }
    let dir = &scratch_dir();
    std::fs::write(dir.join("a.s"), ".text\n.globl _start\n_start: ret\n.data\n.quad far\n").unwrap();
    run(command_in("as", dir).args(["a.s", "-o", "a.o"]), "as");
    bald_test_support_base::stage_bfd_linker(bald_bfd_executable(), dir.join("ld")).unwrap();
    for (stem, flags, align, address, expected, bytes) in [
        ("alloc", "a", 1, 0x2000_0000u64, 0x2000_0000u64, "00000020 00000000"),
        ("nonalloc", "", 1, 0x2000_0000, 0x2000_0000, "00000020 00000000"),
        ("aligned-alloc", "a", 4096, 0x2000_0003, 0x2000_1000, "00100020 00000000"),
        ("aligned-nonalloc", "", 4096, 0x2000_0003, 0x2000_1000, "00100020 00000000"),
    ] {
        let source = format!("hi-{stem}.s");
        let object = format!("hi-{stem}.o");
        let image = format!("out-{stem}");
        let placement = format!("--section-start=.hi={address:#x}");
        std::fs::write(dir.join(&source), format!(".section .hi,\"{flags}\"\n.balign {align}\n.globl far\nfar:\n"))
            .unwrap();
        run(command_in("as", dir).input_output(&source, &object), "as");
        run(command_in(dir.join("ld"), dir).args(["-static", "a.o", &object, &placement, "-o", &image]), "bald ld");
        assert_eq!(symbol(dir, &image, "far"), expected, "GNU ld 2.44 keeps the requested address and input alignment");
        let dump = run(command_in("objdump", dir).args(["-s", "-j", ".data", &image]), "objdump");
        let dump = String::from_utf8_lossy(&dump.stdout);
        assert!(dump.contains(bytes), ".quad far must hold {expected:#x}:\n{dump}");
    }
}

/// lld turns an `adrp`/`ldr` GOT load into `adrp`/`add` where the code reaches
/// the target, whether or not the target has a slot. Bald gave up ("GOT page
/// out of ±4GB range") if it had one that the code could not reach: for a
/// load elsewhere that needs it, or for a target near the end of the reach.
/// GNU ld 2.44 writes a wrong page there.
#[test]
fn aarch64_got_load_reaches_its_target_past_a_far_got() {
    for tool in ["aarch64-linux-gnu-as", "nm"] {
        if !available(tool) {
            eprintln!("skipping: {tool} is not available");
            return;
        }
    }
    let dir = &scratch_dir();
    std::fs::write(
        dir.join("a.s"),
        ".text\n.globl _start\n_start:\n\
         adrp x0, :got:f\nldr x0, [x0, :got_lo12:f]\n\
         movz x5, #:abs_g2:late\nmovk x5, #:abs_g1_nc:late\nmovk x5, #:abs_g0_nc:late\nbr x5\n\
         .section .f,\"ax\"\n.globl f\nf: nop\n\
         .section .late,\"ax\"\nlate: adrp x3, :got:f\nldr x4, [x3, :got_lo12:f]\n\
         movz x1, #:abs_g2:f\nmovk x1, #:abs_g1_nc:f\nmovk x1, #:abs_g0_nc:f\n\
         cmp x0, x1\nccmp x4, x1, #0, eq\ncset x0, ne\nmov x8, #93\nsvc #0\n",
    )
    .unwrap();
    run(command_in("aarch64-linux-gnu-as", dir).input_output("a.s", "a.o"), "assemble");
    let qemu = ["qemu-aarch64", "qemu-aarch64-static"].into_iter().find(|tool| available(tool));
    for personality in ["ld", "ld.lld"] {
        bald_test_support_lld::stage_elf_linker(bald_bfd_executable(), dir.join(personality)).unwrap();
        for f in [0x41_0000u64, 0x1_003f_f000] {
            std::fs::write(
                dir.join("far.ld"),
                format!(
                    "PHDRS {{ a PT_LOAD; b PT_LOAD; c PT_LOAD; }}\n\
                     SECTIONS {{ .text 0x400000 : {{ *(.text) }} :a .f {f:#x} : {{ *(.f) }} :b\n\
                     .late 0x100500000 : {{ *(.late) }} :c .got 0x100510000 : {{ *(.got) *(.got.plt) }} :c }}\n"
                ),
            )
            .unwrap();
            let image = format!("{personality}-{f:x}.out");
            run(
                command_in(dir.join(personality), dir).args(["-static", "-T", "far.ld", "a.o", "-o", &image]),
                &format!("bald {personality}, f at {f:#x}: LLD 23 links this"),
            );
            assert_eq!(symbol(dir, &image, "f"), f);
            if let Some(qemu) = qemu {
                run(command_in(qemu, dir).arg(&image), &format!("{personality}: both loads must give f = {f:#x}"));
            }
        }
    }
}
