use bald_test_support_incremental::{cache, checked, compile_asm as compile, relocated};
use std::path::Path;

fn link(dir: &Path, macho: bool, arm: bool, fresh: bool) -> String {
    let mut command = crate::support::bald_in(dir);
    command.args(["--no-fork", "--threads=1", "--incremental", "--stats", "-r"]);
    if macho {
        command.args(["-platform_version", "macos", "11", "11"]);
        command.args(["-arch", if arm { "arm64" } else { "x86_64" }, "-no_uuid", "-no_adhoc_codesign"]);
    } else {
        command.arg("--build-id=none");
    }
    checked(
        command
            .args(["prefix.o", "fixed.o", "-o", if fresh { "scratch/out" } else { "out" }])
            .env("BALD_CACHE", cache(dir, fresh)),
    )
}
fn coordinate_proof(triple: &str, macho: bool, arm: bool) {
    let temp = bald_test_support_incremental::fixture();
    let dir = temp.path();
    let word = if triple.starts_with("i386") || triple.starts_with("powerpc-") { "long" } else { "quad" };
    for (step, (prefix, within, addend)) in [(32, 16, 0), (16, 32, 0), (16, 32, 7), (32, 16, 0)].into_iter().enumerate()
    {
        compile(
            dir,
            triple,
            "prefix",
            &format!(".data\n.globl {0}target\n{0}target: .long 7\n.space {prefix}\n", if macho { "_" } else { "" }),
        );
        compile(
            dir,
            triple,
            "fixed",
            &format!(".data\n.space {within}\n.{word} {}target+{addend}\n", if macho { "_" } else { "" }),
        );
        let log = link(dir, macho, arm, false);
        // Extern Mach-O records do not consume the field's addend. ELF RELA
        // records do (including decoded REL addends), so a change must miss.
        if step == 1 || step == 3 || (macho && step == 2) {
            assert_eq!(relocated(&log), 1, "{triple}, step={step}: {log}");
        } else if step == 2 {
            assert_eq!(relocated(&log), 0, "changed addend must miss: {log}");
        }
        link(dir, macho, arm, true);
        bald_test_support_incremental::assert_scratch(dir);
    }
    assert!(link(dir, macho, arm, false).contains("null-link:"));
}
#[test]
fn elf_partial_records_ignore_rebased_input_offsets() {
    coordinate_proof("x86_64-linux-gnu", false, false);
}
#[test]
fn large_elf_partial_rewrites_track_edits_and_still_allow_null_links() {
    let dir = bald_test_support_incremental::fixture();
    let dir = dir.path();
    let target = "x86_64-linux-gnu";
    // Cross the aggregate cutoff in both directions. Each object alone
    // stays below it. Moving a section also rebases its symbol and addend.
    for (count, prefix, addend) in [(7, 8, 0), (512, 8, 0), (512, 32, 0), (513, 32, 7), (7, 8, 0)] {
        compile(
            dir,
            target,
            "prefix",
            &format!(".data\n.globl target\ntarget: .long 1\n.space {prefix}\n.rept {count}\n.quad target\n.endr\n"),
        );
        compile(
            dir,
            target,
            "fixed",
            &format!(".data\n.Lvalue: .long 2\n.rept {count}\n.quad .Lvalue+{addend}\n.endr\n"),
        );
        let log = link(dir, false, false, false);
        if count >= 512 {
            assert_eq!(relocated(&log), 0, "{log}");
        }
        link(dir, false, false, true);
        bald_test_support_incremental::assert_scratch(dir);
        assert!(link(dir, false, false, false).contains("null-link:"));
    }
}

#[test]
fn elf_big_endian_partial_records_ignore_rebased_input_offsets() {
    coordinate_proof("aarch64_be-linux-gnu", false, true);
}
#[test]
fn macho_x86_partial_records_ignore_rebased_input_offsets() {
    coordinate_proof("x86_64-apple-macos11", true, false);
}
#[test]
fn macho_arm_partial_records_ignore_rebased_input_offsets() {
    coordinate_proof("arm64-apple-macos11", true, true);
}

fn field_proof(arm: bool, pcrel: bool) {
    let triple = if arm { "arm64-apple-macos11" } else { "x86_64-apple-macos11" };
    let temp = bald_test_support_incremental::fixture();
    let dir = temp.path();
    for (step, size) in [16, 48, 80, 16].into_iter().enumerate() {
        compile(dir, triple, "prefix", &format!(".section __DATA,__prefix\n.space {}\n", 128 - size));
        let source = if pcrel {
            format!(
                ".section __DATA,__prefix\n.space {size}\n.section __TEXT,__refs,regular,pure_instructions\nleaq Ltarget(%rip), %rax\nret\n.data\nLtarget: .quad 7\n"
            )
        } else {
            format!(
                ".data\nLtarget: .quad 7\n.section __DATA,__prefix\n.space {size}\n.section __DATA,__refs\n.quad Ltarget\n"
            )
        };
        compile(dir, triple, "fixed", &source);
        let log = link(dir, true, arm, false);
        if step > 0 {
            assert_eq!(relocated(&log), 1, "arm={arm}, pcrel={pcrel}: {log}");
        }
        link(dir, true, arm, true);
        bald_test_support_incremental::assert_scratch(dir);
    }
}
#[test]
fn macho_absolute_fields_ignore_the_source_delta() {
    field_proof(false, false);
}
#[test]
fn macho_arm_absolute_fields_ignore_the_source_delta() {
    field_proof(true, false);
}
#[test]
fn macho_relative_fields_follow_the_net_correction() {
    field_proof(false, true);
}

// LLVM's Mach-O assembler sorts undefined symbols. Permute two entries and
// their relocation references to vary physical coordinates without semantics.
fn reindex_macho(path: &Path) {
    let mut bytes = std::fs::read(path).unwrap();
    let word = |bytes: &[u8], at| u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()) as usize;
    let mut at = 32;
    let mut symbols = None;
    let mut fields = Vec::new();
    for _ in 0..word(&bytes, 16) {
        match word(&bytes, at) {
            2 => symbols = Some((word(&bytes, at + 8), word(&bytes, at + 12))),
            0x19 => {
                for section in 0..word(&bytes, at + 64) {
                    let section = at + 72 + 80 * section;
                    let relocations = word(&bytes, section + 56);
                    for relocation in 0..word(&bytes, section + 60) {
                        fields.push(relocations + relocation * 8 + 4);
                    }
                }
            }
            _ => {}
        }
        at += word(&bytes, at + 4);
    }
    let (symbols, count) = symbols.unwrap();
    let (a, b) = (count - 2, count - 1);
    // The trailing undefined entries share the same DYSYMTAB range; arm64
    // additionally emits local ltmp symbols before them.
    assert_eq!(bytes[symbols + a * 16 + 4] & 0x0e, 0);
    assert_eq!(bytes[symbols + b * 16 + 4] & 0x0e, 0);
    for field in fields {
        let info = word(&bytes, field) as u32;
        if info & 0x0800_0000 == 0 {
            continue;
        }
        let symbol = (info & 0x00ff_ffff) as usize;
        let mapped = if symbol == a {
            b
        } else if symbol == b {
            a
        } else {
            symbol
        };
        bytes[field..field + 4].copy_from_slice(&((info & 0xff00_0000) | mapped as u32).to_le_bytes());
    }
    for i in 0..16 {
        bytes.swap(symbols + a * 16 + i, symbols + b * 16 + i);
    }
    std::fs::write(path, bytes).unwrap();
}
fn symbol_proof(macho: bool, arm: bool) {
    let triple =
        if macho { if arm { "arm64-apple-macos11" } else { "x86_64-apple-macos11" } } else { "x86_64-linux-gnu" };
    let prefix = if macho { "_" } else { "" };
    let temp = bald_test_support_incremental::fixture();
    let dir = temp.path();
    compile(
        dir,
        triple,
        "prefix",
        &format!(".data\n.globl {prefix}target,{prefix}spare\n{prefix}target: .quad 7\n{prefix}spare: .quad 9\n"),
    );
    let mut previous = Vec::new();
    for (step, swapped) in [false, true, false, true].into_iter().enumerate() {
        let declarations = if !macho && swapped {
            ".globl target,spare\n"
        } else if !macho {
            ".globl spare,target\n"
        } else {
            ".globl _spare\n"
        };
        compile(dir, triple, "fixed", &format!("{declarations}.data\n.quad {prefix}target\n"));
        if macho && swapped {
            reindex_macho(&dir.join("fixed.o"));
        }
        let current = std::fs::read(dir.join("fixed.o")).unwrap();
        assert_ne!(previous, current, "the physical symbol order must actually change");
        previous = current;
        let log = link(dir, macho, arm, false);
        if step > 0 {
            assert_eq!(relocated(&log), 1, "macho={macho}, arm={arm}: {log}");
        }
        link(dir, macho, arm, true);
        bald_test_support_incremental::assert_scratch(dir);
    }
}
#[test]
fn elf_partial_records_follow_mapped_symbol_indices() {
    symbol_proof(false, false);
}
#[test]
fn macho_x86_partial_records_follow_mapped_symbol_indices() {
    symbol_proof(true, false);
}
#[test]
fn macho_arm_partial_records_follow_mapped_symbol_indices() {
    symbol_proof(true, true);
}

#[test]
fn elf_32_bit_rel_records_ignore_rebased_input_offsets() {
    coordinate_proof("i386-linux-gnu", false, false);
}
#[test]
fn elf_32_bit_big_endian_rela_records_ignore_rebased_input_offsets() {
    coordinate_proof("powerpc-linux-gnu", false, false);
}

/// A partial link of many relocations is edited over and over. Its records
/// took a hundred times the output's size, and more to look up and write
/// than the links they were kept for.
#[test]
fn large_macho_partial_links_keep_no_record_per_relocation() {
    let dir = bald_test_support_incremental::fixture();
    let dir = dir.path();
    for (step, count) in [600, 601, 602, 7].into_iter().enumerate() {
        for (name, value) in [("prefix", "_target"), ("fixed", "_other")] {
            let source = format!(".data\n.globl {value}\n{value}: .long 1\n.rept {count}\n.quad {value}\n.endr\n");
            compile(dir, "arm64-apple-macos11", name, &source);
        }
        link(dir, true, true, false);
        link(dir, true, true, true);
        bald_test_support_incremental::assert_scratch(dir);
        let store = dir.join("cache.macho-partial-reuse");
        assert_eq!(store.exists(), step == 3, "step={step}");
    }
}
