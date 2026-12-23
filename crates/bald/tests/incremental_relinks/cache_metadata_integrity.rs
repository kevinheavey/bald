use bald_test_support_incremental::{fixture, fresh_equal, link, x86_64_asm};
use std::path::Path;

const ARGS: &[&str] = &["--no-fork", "--threads=1", "--stats", "--incremental", "--build-id", "-e", "_start", "edit.o"];

fn object(dir: &Path, name: &str, source: &str) {
    x86_64_asm(dir, name, source);
}

#[test]
fn corrupt_build_id_offset_cannot_redirect_a_patch() {
    let temp = fixture();
    let dir = temp.path();
    let source = |value| format!(".text\n.globl _start\n_start:mov ${value},%edi;mov $60,%eax;syscall\n");
    object(dir, "edit", &source(7));
    link(dir, ARGS, false);
    let path = dir.join("cache");
    let mut bytes = std::fs::read(&path).unwrap();
    // The build-ID payload offset lives at byte 88 of the cache header.
    bytes[88] ^= 1;
    std::fs::write(path, bytes).unwrap();
    object(dir, "edit", &source(8));
    let log = link(dir, ARGS, false);
    assert!(!log.contains("patch-link:"), "{log}");
    fresh_equal(dir, ARGS);
}

#[test]
fn corrupt_entry_path_cannot_transfer_an_objects_output_slots() {
    let temp = fixture();
    let dir = temp.path();
    object(
        dir,
        "start",
        ".text\n.globl _start\n_start:mov data_start(%rip),%edi;add data_start+4(%rip),%edi;mov $60,%eax;syscall\n",
    );
    object(dir, "a", ".data\n.weak value\nvalue:.long 7\n");
    object(dir, "b", ".data\n.weak value\nvalue:.long 9\n");
    std::fs::write(
        dir.join("layout.ld"),
        "SECTIONS { . = 0x10000; .text : { *(.text*) } .data : { data_start = .; *(.data) } }",
    )
    .unwrap();
    let args = &[
        "--no-fork",
        "--threads=1",
        "--stats",
        "--incremental",
        "-T",
        "layout.ld",
        "-e",
        "_start",
        "start.o",
        "a.o",
        "b.o",
    ];
    link(dir, args, false);
    let path = dir.join("cache");
    let mut bytes = std::fs::read(&path).unwrap();
    let u64_at = |at| u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap()) as usize;
    let count = u64_at(16);
    // Entries follow the fixed header and 1,026 bucket offsets, at 152 bytes each.
    let mut entries = Vec::new();
    for index in 0..count {
        let at = bald_input_cache_format::CacheHeader::data_offset(index).unwrap();
        let offset = u64_at(at);
        let len = u32::from_le_bytes(bytes[at + 8..at + 12].try_into().unwrap()) as usize;
        let name = &bytes[offset..offset + len];
        if name == b"a.o" || name == b"b.o" {
            entries.push((at, offset, name.to_vec()));
        }
    }
    assert_eq!(entries.len(), 2);
    let (at, _, _) = entries[1];
    bytes[at..at + 8].copy_from_slice(&(entries[0].1 as u64).to_le_bytes());
    std::fs::write(path, bytes).unwrap();
    let name = std::str::from_utf8(&entries[0].2).unwrap().trim_end_matches(".o");
    object(dir, name, ".data\n.weak value\nvalue:.long 11\n");
    link(dir, args, false);
    fresh_equal(dir, args);
}

/// A patch that lays an edited object out again reads where the last link put
/// it, and which names it defines and uses, from the cache.
#[test]
fn a_damaged_record_of_an_object_is_not_laid_out_again() {
    let temp = fixture();
    let dir = temp.path();
    let function = |name: &str, body: &str| {
        format!(
            ".section .note.GNU-stack,\"\",@progbits\n.section .text.{name},\"ax\"\n.globl {name}\n{name}:.cfi_startproc\n{body}\nret\n.cfi_endproc\n"
        )
    };
    object(
        dir,
        "start",
        ".text\n.globl _start\n_start:.cfi_startproc\ncall edited\ncall kept\nmov $60,%eax\nsyscall\n.cfi_endproc\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    object(dir, "kept", &function("kept", "add $2,%edi"));
    let edited = |padding: &str| {
        let body = format!("{padding}\nmov pointer(%rip),%rax\nmov (%rax),%edi");
        format!("{}.data\npointer:.quad value\nvalue:.long 40\n", function("edited", &body))
    };
    let args = ["--no-fork", "--threads=1", "--stats", "--incremental", "--eh-frame-hdr", "-e", "_start"];
    let args = [&args[..], &["start.o", "edited.o", "kept.o"]].concat();
    let link_edited = |damage: Option<(usize, u8)>| {
        for file in ["out", "cache"] {
            let _ = std::fs::remove_file(dir.join(file));
        }
        object(dir, "edited", &edited(""));
        link(dir, &args, false);
        let path = dir.join("cache");
        let mut bytes = std::fs::read(&path).unwrap();
        if let Some((at, bit)) = damage {
            bytes[at] ^= bit;
            std::fs::write(path, &bytes).unwrap();
        }
        object(dir, "edited", &edited(".zero 40, 0x90"));
        (link(dir, &args, false), bytes)
    };
    let (log, bytes) = link_edited(None);
    assert!(log.contains("replace-link:"), "{log}");
    let u32_at = |at| u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()) as usize;
    let u64_at = |at| u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap()) as usize;
    let entry = (0..u64_at(16))
        .map(|index| bald_input_cache_format::CacheHeader::data_offset(index).unwrap())
        .find(|&at| &bytes[u64_at(at)..u64_at(at) + u32_at(at + 8)] == b"edited.o")
        .unwrap();
    // Global symbols, section lengths and the patch blob: offset, count and width.
    let mut damaged = 0;
    for (offset, count, width) in [(48, 64, 24), (88, 96, 4), (136, 144, 1)] {
        let (start, len) = (u64_at(entry + offset), u32_at(entry + count) * width);
        assert_ne!(len, 0);
        for at in (start..start + len).step_by(12) {
            let (log, _) = link_edited(Some((at, 1 << (at % 8))));
            assert!(!log.contains("replace-link:") && !log.contains("patch-link:"), "byte {}: {log}", at - start);
            fresh_equal(dir, &args);
            damaged += 1;
        }
    }
    assert!(damaged > 40);
}
