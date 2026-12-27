#![cfg(target_os = "linux")]
//! SH-4 GOT offsets include the in-place word once, even through a partial link.

use bald_test_support_base::bald_executable;
use bald_test_support_host_tools::{have, ok};
use std::process::Command;

#[test]
fn sh4_got_words_keep_their_addends_through_partial_link() {
    let assembler = "sh4-linux-gnu-as";
    let objcopy = "sh4-linux-gnu-objcopy";
    if !have(&[assembler, objcopy]) {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    // Use .reloc because GAS 2.44 emits a zero word for .long datum@GOT+7.
    let source = ".text
.global _start
_start: nop
.data
datum:
.reloc ., R_SH_GOT32, datum
.long 0
.reloc ., R_SH_GOT32, datum
.long 7
.reloc ., R_SH_GOTPLT32, datum
.long -9
";
    std::fs::write(dir.path().join("words.s"), source).unwrap();
    ok(Command::new(assembler).current_dir(dir.path()).args(["--isa=sh4", "-o", "words.o", "words.s"]), assembler);
    let link = |args: &[&str]| {
        ok(
            Command::new(bald_executable())
                .current_dir(dir.path())
                .args(["--flavor", "ld.bfd", "-m", "shlelf_linux"])
                .args(args),
            "bald",
        );
    };
    let words = |file: &str| {
        ok(Command::new(objcopy).current_dir(dir.path()).args(["-O", "binary", "-j", ".data", file, "data"]), objcopy);
        let bytes = std::fs::read(dir.path().join("data")).unwrap();
        let bytes: [u8; 12] = bytes.try_into().unwrap();
        [0, 4, 8].map(|i| i32::from_le_bytes(bytes[i..i + 4].try_into().unwrap()))
    };
    link(&["-r", "words.o", "-o", "partial.o"]);
    assert_eq!(words("partial.o"), [0, 7, -9]);
    for input in ["partial.o", "words.o"] {
        link(&[input, "-o", "out"]);
        let [slot, plus, minus] = words("out");
        assert_eq!([plus, minus], [slot + 7, slot - 9], "{input}");
    }
}
