#![cfg(target_os = "linux")]
use bald_test_support_base::bald_as;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_drivers::write_fixture;
use std::path::{Path, PathBuf};
use std::process::Command;

use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{read_at_va, sym_addr};

/// The vector table of an NXP LPC (Cortex-M3) startup file, as LPCXpresso /
/// MCUXpresso projects ship it: word 7 is the checksum the boot ROM checks.
const LPC_STARTUP: &str = "\
	.syntax unified
	.cpu cortex-m3
	.thumb
	.section .isr_vector,\"a\",%progbits
	.globl g_pfnVectors
g_pfnVectors:
	.word _vStackTop
	.word ResetISR
	.word NMI_Handler
	.word HardFault_Handler
	.word 0, 0, 0
	.word __valid_user_code_checksum
	.text
	.globl ResetISR
	.type ResetISR,%function
	.thumb_func
ResetISR:
	b ResetISR
	.weak NMI_Handler
	.type NMI_Handler,%function
	.thumb_func
NMI_Handler:
	b NMI_Handler
	.weak HardFault_Handler
	.type HardFault_Handler,%function
	.thumb_func
HardFault_Handler:
	b HardFault_Handler
";

/// The memory layout and checksum lines of an LPCXpresso managed linker
/// script (LPC13xx/LPC17xx), trimmed.
const LPC_SCRIPT: &str = "\
MEMORY
{
  MFlash32 (rx) : ORIGIN = 0x0, LENGTH = 0x8000
  RamLoc8 (rwx) : ORIGIN = 0x10000000, LENGTH = 0x2000
}
ENTRY(ResetISR)
SECTIONS
{
  .text : ALIGN(4)
  {
    FILL(0xff)
    KEEP(*(.isr_vector))
    *(.text*)
    *(.rodata*)
  } > MFlash32
  .data : ALIGN(4) { *(.data*) } > RamLoc8 AT> MFlash32
  .bss : { *(.bss*) } > RamLoc8
  PROVIDE(_vStackTop = ORIGIN(RamLoc8) + LENGTH(RamLoc8));
  PROVIDE(__valid_user_code_checksum = 0 -
    (_vStackTop
    + (ResetISR + 1)
    + (NMI_Handler + 1)
    + (HardFault_Handler + 1)));
}
";

fn llvm_mc(t: &TestDir, triple: &str, name: &str, source: &str) -> PathBuf {
    let src = write_fixture(t.path(&format!("{name}.s")), source);
    let obj = t.path(&format!("{name}.o"));
    Command::new("llvm-mc")
        .arg(format!("-triple={triple}"))
        .arg("-filetype=obj")
        .arg(&src)
        .arg("-o")
        .arg(&obj)
        .checked_output();
    obj
}

fn gnu_link(t: &TestDir, script: &str, objects: &[&Path], out: &str) -> PathBuf {
    let linker = bald_as(t.dir.path(), "ld");
    let script_path = write_fixture(t.path(&format!("{out}.ld")), script);
    let image = t.path(out);
    Command::new(&linker)
        .env("BALD_CACHE", "0")
        .arg("-T")
        .arg(&script_path)
        .args(objects)
        .arg("-o")
        .arg(&image)
        .checked_output();
    image
}

/// In GNU ld a Thumb function symbol's value in a linker-script expression is
/// its address without the Thumb bit: BFD's ARM backend clears bit 0 of
/// `STT_FUNC` symbols when it reads them and records the instruction set
/// separately (`ST_BRANCH_TO_THUMB`). NXP's generated scripts rely on this: the
/// LPC boot ROM accepts an image only if the first eight vector-table words sum
/// to zero, and the script computes word 7 as `0 - (_vStackTop + (ResetISR + 1) +
/// (NMI_Handler + 1) + ...)`, adding the Thumb bit back by hand to match the
/// `.word ResetISR` entries the assembler/linker set it on.
/// arm-linux-gnueabihf-ld 2.42 writes 0xefffdf91 here and the vector table sums
/// to 0. (The same rule makes `LONG(thumb_func)` and `end - thumb_func` size
/// words one off.)
#[test]
fn gnu_script_expressions_use_thumb_function_addresses_without_the_thumb_bit() {
    let Some(t) = TestDir::requiring(&["llvm-mc"], "llvm-mc missing") else {
        return;
    };
    let object = llvm_mc(&t, "thumbv7m-none-eabi", "cr_startup", LPC_STARTUP);
    let image = gnu_link(&t, LPC_SCRIPT, &[&object], "firmware.axf");
    let table = read_at_va(&image, sym_addr(&image, "g_pfnVectors"), 32);
    let words: Vec<u32> = table.chunks(4).map(|word| u32::from_le_bytes(word.try_into().unwrap())).collect();
    assert_eq!(words[1], 0x21, "layout changed: vector table {words:#x?}");
    let sum = words.iter().fold(0u32, |sum, word| sum.wrapping_add(*word));
    // GNU ld: ResetISR, NMI_Handler and HardFault_Handler are 0x20, 0x24 and
    // 0x28 in the expression, so the checksum is 0 - 0x1000206f.
    assert_eq!(words[7], 0xefff_df91, "vector table {words:#x?}");
    assert_eq!(sum, 0, "the LPC boot ROM rejects a vector table that does not sum to zero: {words:#x?}");
}
