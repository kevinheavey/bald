//! 32-bit Arm reproducers.

use bald_test_support_base::elf_core::TestDir;

use crate::support::{
    assert_no_crash, bytes_at, clang, clang_targets, lld, lld_ok, mc, mc_targets, readelf, section, sections, segments,
    stderr, symbol_value, write,
};

const ARM: &str = "armv7a-linux-gnueabihf";

fn le32(bytes: &[u8]) -> u32 {
    u32::from_le_bytes(bytes.try_into().unwrap())
}

/// The 16-bit immediate of a Thumb-2 MOVW/MOVT (imm4:i:imm3:imm8).
fn thumb_movw_imm(bytes: &[u8]) -> u64 {
    let first = u16::from_le_bytes([bytes[0], bytes[1]]) as u64;
    let second = u16::from_le_bytes([bytes[2], bytes[3]]) as u64;
    ((first & 0xf) << 12) | (((first >> 10) & 1) << 11) | (((second >> 12) & 7) << 8) | (second & 0xff)
}

/// LLD #41351: output sections of type `(OVERLAY)` lost their VMA (and LMA)
/// expressions and were placed at 0, and no range-extension thunks were made
/// for their branches. GNU ld keeps both overlays at 0x1000 and adds stubs.
#[test]
#[ignore = "Bald shares LLD #41351: as ld.lld it places (OVERLAY) output sections at address 0"]
fn lld_41351_overlay_sections_keep_their_addresses() {
    if !mc_targets(ARM) {
        return;
    }
    let t = TestDir::new();
    mc(
        &t,
        ARM,
        "overlay",
        ".section .sec1, \"ax\", %progbits\nbl far\n.section .sec2, \"ax\", %progbits\nbl far\n\
         .section .sec3, \"ax\", %progbits\n.globl far\n.type far, %function\nfar: bx lr\n",
        &[],
    );
    write(
        &t,
        "overlay.lds",
        "SECTIONS {\n  .sec1 0x1000 (OVERLAY) : AT (0x1000) { *(.sec1) }\n\
         .sec2 0x1000 (OVERLAY) : AT (0x2000) { *(.sec2) }\n  .far 0x10000000 : { *(.sec3) }\n}\n",
    );
    lld_ok(&t, &["overlay.o", "--script", "overlay.lds", "-o", "out"]);
    let far = symbol_value(&t, "out", "far");
    for name in [".sec1", ".sec2"] {
        let overlay = section(&t, "out", name);
        assert_eq!(overlay.address, 0x1000, "{name} must be at its script address: {overlay:?}");
        // The BL reaches `far` directly or a thunk inside the overlay.
        let insn = le32(&bytes_at(&t, "out", overlay.address, 4));
        let offset = (((insn & 0x00ff_ffff) << 8) as i32 >> 6) as i64;
        let target = (overlay.address as i64 + 8 + offset) as u64;
        assert!(
            target == far || (overlay.address..overlay.address + overlay.size).contains(&target),
            "{name}: bl goes to {target:#x}"
        );
    }
}

/// LLD #47340: LLD copies the first input's `.ARM.attributes`, so an Armv7
/// object linked before an Armv8 one gives an output claiming Armv7, which
/// disassemblers then decode wrongly. The highest architecture should win.
#[test]
fn lld_47340_build_attributes_keep_the_highest_architecture() {
    if !mc_targets("armv8a") {
        return;
    }
    let t = TestDir::new();
    let flags = ["--arm-add-build-attributes"];
    mc(&t, "armv8a", "ldab", ".text\n.thumb\n.globl _start\n_start:\nldab r0, [r0]\nnop\n", &flags);
    mc(&t, "armv7a", "nop", ".text\n.thumb\nnop.w\n", &flags);
    for (order, out) in [(["nop.o", "ldab.o"], "a.out"), (["ldab.o", "nop.o"], "b.out")] {
        lld_ok(&t, &[order[0], order[1], "-o", out]);
        let attributes = readelf(&t, &["-A"], out);
        let arch = attributes
            .split("TagName: CPU_arch\n")
            .nth(1)
            .and_then(|rest| rest.lines().next())
            .unwrap_or_else(|| panic!("no CPU_arch in {out}:\n{attributes}"));
        assert!(arch.contains("v8"), "{order:?}: output Tag_CPU_arch is {arch:?}, want v8");
    }
}

const RWPI_SCRIPT: &str = "MEMORY { FLASH (rx) : ORIGIN = 0x08000000, LENGTH = 64K\n\
                                     RAM (rwx) : ORIGIN = 0x20000000, LENGTH = 16K }\n\
     SECTIONS {\n  .text : { *(.text*) } > FLASH\n  .ARM.exidx : { *(.ARM.exidx*) } > FLASH\n\
     .data : { *(.data*) } > RAM AT> FLASH\n  .bss : { *(.bss*) *(COMMON) } > RAM\n}\n";

/// Compile `source` with `-frwpi`, link it with an embedded script whose
/// `.data` is loaded from flash and `.bss` is not, and check every
/// R9-relative (MOVW_BREL) offset against the one RW base R9 holds, the start
/// of `.data`.
fn check_rwpi_offsets(source: &str, function: &str) {
    let target = "armv7m-none-eabi";
    if !clang_targets(target, false) {
        return;
    }
    let t = TestDir::new();
    let object = clang(&t, target, "rw.c", source, &["-frwpi", "-O1", "-fno-common"]);
    write(&t, "rw.ld", RWPI_SCRIPT);
    lld_ok(&t, &[&object, "-T", "rw.ld", "-e", function, "-o", "out"]);
    let text_start = symbol_value(&t, "out", function) - symbol_value(&t, &object, function);
    let rw_base = section(&t, "out", ".data").address;
    let mut checked = 0;
    for line in readelf(&t, &["-r"], &object).lines() {
        let columns: Vec<&str> = line.split_whitespace().collect();
        if columns.len() < 5 || columns[2] != "R_ARM_THM_MOVW_BREL_NC" {
            continue;
        }
        let offset = u64::from_str_radix(columns[0], 16).unwrap();
        let name = columns[columns.len() - 1];
        let want = symbol_value(&t, "out", name) - rw_base;
        let got = thumb_movw_imm(&bytes_at(&t, "out", text_start + offset, 4));
        assert_eq!(got, want, "R9-relative offset of {name} (RW base {rw_base:#x})");
        checked += 1;
    }
    assert!(checked >= 2, "no MOVW_BREL relocations found in {object}");
}

/// LLD #50823: with `-frwpi`, `.data` and `.bss` landed in different PT_LOAD
/// segments and each SBREL offset was computed from its own segment's base,
/// although R9 holds one static base for all read-write data (GNU ld keeps
/// `.data` and `.bss` in one RW segment).
#[test]
#[ignore = "Bald shares LLD #50823: as ld.lld it splits .data/.bss into two segments and computes .bss SBREL offsets from the .bss segment"]
fn lld_50823_rwpi_offsets_share_one_static_base() {
    check_rwpi_offsets(
        "unsigned uwTick;\nunsigned uwTickFreq = 1U;\nvoid HAL_IncTick(void) { uwTick += uwTickFreq; }\n",
        "HAL_IncTick",
    );
}

/// LLD #55628: under the RWPI relocation model a zero-initialised global in
/// `.bss` and an initialised one in `.data` got the same R9-relative offset
/// (both 0), because SBREL offsets were taken from separate segment bases.
#[test]
#[ignore = "Bald shares LLD #55628: as ld.lld it gives a .bss and a .data global the same R9-relative offset"]
fn lld_55628_rwpi_globals_get_distinct_offsets() {
    check_rwpi_offsets(
        "volatile int vola1 = 0;\nvolatile int vola2 = 0x2333;\nvolatile int vola3 = 0x3742;\n\
         volatile int vola4 = 0x4444;\nvolatile int vola5 = 0;\n\
         int main(void) { vola1 += 1; vola2 += 2; vola3 += 3; vola4 += 4; vola5 += 5; return 0; }\n",
        "main",
    );
}

/// LLD #58349: LLD accepted big-endian (BE32) Arm objects but wrote branch
/// relocations little-endian, silently producing garbage instructions. A BE32
/// link must either encode `bl` big-endian (eb000000, as GNU ld -EB does) or
/// be refused; a `--be8` link must store instructions little-endian.
#[test]
fn lld_58349_big_endian_arm_branches_are_encoded_correctly() {
    let triple = "armebv5te-none-eabi";
    if !mc_targets(triple) {
        return;
    }
    let t = TestDir::new();
    mc(&t, triple, "start", ".globl _start\n_start:\nnop\nbl foo\nbl bar\nfoo:\nnop\nbx lr\nbar:\nnop\nbx lr\n", &[]);
    let be32 = lld(&t, &["-Ttext=0x10000", "start.o", "-o", "be32"]);
    assert_no_crash(&be32, "BE32 link");
    if be32.status.success() {
        let start = symbol_value(&t, "be32", "_start");
        assert_eq!(bytes_at(&t, "be32", start + 4, 8), [0xeb, 0, 0, 0, 0xeb, 0, 0, 1], "BE32 bl encodings");
    } else {
        assert!(!stderr(&be32).trim().is_empty(), "a refused BE32 link needs a diagnostic");
    }
    lld_ok(&t, &["--be8", "-Ttext=0x10000", "start.o", "-o", "be8"]);
    let start = symbol_value(&t, "be8", "_start");
    assert_eq!(bytes_at(&t, "be8", start + 4, 8), [0, 0, 0, 0xeb, 1, 0, 0, 0xeb], "BE8 bl encodings");
}

/// LLD #59071: GNU ld for Arm accepts `--no-enum-size-warning` and
/// `--no-wchar-size-warning` (they silence build-attribute compatibility
/// warnings); LLD rejects them as unknown, breaking GCC-oriented builds.
#[test]
#[ignore = "Bald shares LLD #59071: as ld.lld it rejects --no-enum-size-warning and --no-wchar-size-warning"]
fn lld_59071_accepts_enum_and_wchar_size_warning_switches() {
    if !mc_targets(ARM) {
        return;
    }
    let t = TestDir::new();
    mc(&t, ARM, "a", ".globl _start\n_start: bx lr\n", &[]);
    lld_ok(&t, &["--no-enum-size-warning", "--no-wchar-size-warning", "a.o", "-o", "out"]);
}

/// LLD #59692: an `R_ARM_THM_MOVW_BREL` relocation made LLD fail with an
/// internal error ("cannot read addend"). It must link, with the immediate
/// holding the symbol's offset from the base of its segment.
#[test]
fn lld_59692_thumb_movw_brel_links() {
    let triple = "thumbv7-none-eabi";
    if !mc_targets(triple) {
        return;
    }
    let t = TestDir::new();
    mc(
        &t,
        triple,
        "brel",
        ".syntax unified\n.text\n.globl _start\n.thumb_func\n_start:\n\
         .reloc ., R_ARM_THM_MOVW_BREL, external_sym\nmovw r0, #0\n\
         .data\n.word 0\n.globl external_sym\nexternal_sym:\n.word 1\n",
        &[],
    );
    lld_ok(&t, &["brel.o", "-o", "out"]);
    let target = symbol_value(&t, "out", "external_sym");
    let (_, base, ..) = segments(&t, "out")
        .into_iter()
        .find(|(kind, vaddr, _, _, memsz)| kind == "LOAD" && (*vaddr..vaddr + memsz).contains(&target))
        .expect("segment holding external_sym");
    let start = symbol_value(&t, "out", "_start") & !1;
    assert_eq!(thumb_movw_imm(&bytes_at(&t, "out", start, 4)), (target - base) & 0xffff);
}

/// LLD #60599: a MEMORY region sized for the merged `.ARM.exidx` overflows
/// because the region check uses the sum of the unmerged per-function
/// EXIDX_CANTUNWIND entries; after merging, one entry (plus sentinel) fits.
#[test]
#[ignore = "Bald shares LLD #60599: as ld.lld it keeps one .ARM.exidx entry per cantunwind function, so the region overflows"]
fn lld_60599_merged_exidx_fits_its_memory_region() {
    let triple = "armv7a-none-eabi";
    if !mc_targets(triple) {
        return;
    }
    let t = TestDir::new();
    let mut source = String::from(".syntax unified\n.globl _start\n");
    for i in 0..100 {
        let label = if i == 0 { "_start:\n".to_owned() } else { String::new() };
        source += &format!(
            ".section .text.f{i},\"ax\",%progbits\n.globl f{i}\n.type f{i},%function\n{label}f{i}:\n\
             .fnstart\nbx lr\n.cantunwind\n.fnend\n"
        );
    }
    mc(&t, triple, "exidx", &source, &[]);
    write(
        &t,
        "exidx.ld",
        "MEMORY { ROM (rx) : ORIGIN = 0x10000, LENGTH = 0x1000\n EXIDX (r) : ORIGIN = 0x20000, LENGTH = 0x20 }\n\
         SECTIONS {\n .text : { *(.text*) } > ROM\n .ARM.exidx : { *(.ARM.exidx*) } > EXIDX\n}\n",
    );
    lld_ok(&t, &["exidx.o", "-T", "exidx.ld", "-o", "out"]);
    assert!(section(&t, "out", ".ARM.exidx").size <= 0x20);
}

/// LLD #62292: `ld.lld -pie` crashed when a linker script discarded `.got`
/// while code still used GOT-relative relocations. A link must either be
/// refused with a diagnostic or keep a usable GOT; it must not crash or emit
/// dynamic relocations aimed outside every section.
#[test]
#[ignore = "Bald shares LLD #62292: as ld.lld it discards .got yet emits GOT-relative code and an R_ARM_RELATIVE at offset 0"]
fn lld_62292_discarding_got_is_not_silently_broken() {
    let target = "armv7a-linux-androideabi21";
    if !clang_targets(target, false) {
        return;
    }
    let t = TestDir::new();
    let object =
        clang(&t, target, "got.c", "extern int g;\nint _start(void) { return g; }\nint g = 1;\n", &["-fpic", "-O1"]);
    write(&t, "got.ld", "SECTIONS { /DISCARD/ : { *(.got) } }\n");
    let out = lld(&t, &["-pie", &object, "-T", "got.ld", "-o", "out"]);
    assert_no_crash(&out, "link discarding .got");
    if !out.status.success() {
        assert!(!stderr(&out).trim().is_empty(), "a refused link needs a diagnostic");
        return;
    }
    let sections = sections(&t, "out");
    assert!(sections.iter().any(|section| section.name == ".got"), "GOT-relative code needs a GOT: {sections:#?}");
    for line in readelf(&t, &["-r"], "out").lines() {
        let columns: Vec<&str> = line.split_whitespace().collect();
        if columns.len() >= 3 && columns[2].starts_with("R_ARM_") {
            let offset = u64::from_str_radix(columns[0], 16).unwrap();
            assert!(
                sections.iter().any(|s| s.address != 0 && (s.address..s.address + s.size).contains(&offset)),
                "dynamic relocation outside every section: {line}"
            );
        }
    }
}

/// LLD #63390: R_ARM_ABS32 computes `(S + A) | T`; for a Thumb function and
/// addend 1, LLD added the addend to the already Thumb-tagged value, giving
/// fn+2 instead of fn|1.
#[test]
fn lld_63390_thumb_bit_with_odd_addend() {
    if !mc_targets("armv7a") {
        return;
    }
    let t = TestDir::new();
    mc(
        &t,
        "armv7a",
        "tmp",
        " .text\n .globl _start\n_start:\n .thumb_func\nfn:\n bx lr\n .data\nvar1:\n .word fn\nvar2:\n .word fn+1\n",
        &[],
    );
    lld_ok(&t, &["tmp.o", "-o", "out"]);
    let function = symbol_value(&t, "out", "fn");
    assert_eq!(function & 1, 1, "fn is a Thumb function");
    let data = section(&t, "out", ".data").address;
    let words = bytes_at(&t, "out", data, 8);
    assert_eq!(le32(&words[..4]) as u64, function, "fn");
    assert_eq!(le32(&words[4..]) as u64, function, "fn+1 is (S + A) | T");
}

/// LLD #64571: an empty output section whose LMA is aligned (`ALIGN(16)` with
/// `AT>`) pushed the next section's LMA up to that alignment, although GNU ld
/// drops the empty section and loads `.data` right after `.text`.
#[test]
fn lld_64571_empty_aligned_section_does_not_bump_next_lma() {
    let triple = "armv7a-none-eabi";
    if !mc_targets(triple) {
        return;
    }
    let t = TestDir::new();
    mc(&t, triple, "a", ".text\n.globl _start\n_start: .space 0x48\n.data\n.word 1,2,3\n", &[]);
    write(
        &t,
        "a.ld",
        "MEMORY { FLASH (rx) : ORIGIN = 0x1000, LENGTH = 64K\n RAM (rwx) : ORIGIN = 0x20000000, LENGTH = 16K }\n\
         SECTIONS {\n .text : { *(.text) } > FLASH\n .align_bug : ALIGN(16) { . = .; } > RAM AT> FLASH\n\
         .data : { *(.data) } > RAM AT> FLASH\n /DISCARD/ : { *(.ARM.*) }\n}\n",
    );
    lld_ok(&t, &["a.o", "-T", "a.ld", "-o", "out"]);
    let text = section(&t, "out", ".text");
    let data = section(&t, "out", ".data");
    let (.., lma, _, _) = segments(&t, "out")
        .into_iter()
        .find(|(kind, vaddr, ..)| kind == "LOAD" && *vaddr == data.address)
        .expect("segment of .data");
    assert_eq!(lma, text.address + text.size, ".data LMA follows .text");
}

/// LLD #68178: LLD placed `.ARM.exidx` between `.rel.dyn` and `.rel.plt`.
/// glibc 2.16-2.22 assumes DT_REL and DT_JMPREL are contiguous and crashes
/// with `-z now`; GNU ld keeps them adjacent.
#[test]
fn lld_68178_rel_dyn_and_rel_plt_stay_adjacent() {
    if !mc_targets(ARM) {
        return;
    }
    let t = TestDir::new();
    mc(&t, ARM, "lib", ".globl ext\n.type ext,%function\next: bx lr\n.data\n.globl dv\ndv: .word 0\n", &[]);
    lld_ok(&t, &["-shared", "lib.o", "-soname", "libext.so", "-o", "libext.so"]);
    mc(
        &t,
        ARM,
        "main",
        ".syntax unified\n.globl _start\n.type _start,%function\n_start:\n.fnstart\n bl ext\n bx lr\n.fnend\n\
         .data\n.word dv\n",
        &[],
    );
    lld_ok(&t, &["-z", "now", "--dynamic-linker", "/lib/ld-linux-armhf.so.3", "main.o", "libext.so", "-o", "out"]);
    let rel_dyn = section(&t, "out", ".rel.dyn");
    let rel_plt = section(&t, "out", ".rel.plt");
    assert!(rel_dyn.size > 0, "the test needs a non-empty .rel.dyn");
    assert_eq!(rel_plt.index, rel_dyn.index + 1, "nothing between .rel.dyn and .rel.plt");
    assert_eq!(rel_dyn.address + rel_dyn.size, rel_plt.address, ".rel.dyn and .rel.plt are contiguous");
}
