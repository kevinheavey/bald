use bald_test_support_drivers::command_in;
use bald_test_support_incremental::{cache, checked, linked_output, scratch_output};
use std::path::Path;

fn compile(dir: &Path, wide: bool, name: &str, source: &str) {
    bald_test_support_incremental::compile_asm(dir, if wide { "wasm64" } else { "wasm32" }, name, source);
}
fn link(dir: &Path, wide: bool, fresh: bool) -> String {
    link_order(dir, wide, fresh, false)
}
/// As in wasm-ld, a partial link of wasm64 objects names its width.
fn link_order(dir: &Path, wide: bool, fresh: bool, padding_first: bool) -> String {
    checked(
        command_in(bald_test_support_base::bald_executable(), dir)
            .args([
                "-flavor",
                "wasm",
                "--incremental",
                "--stats",
                "-r",
                // The TLS fixtures name no features.
                "--no-check-features",
                if wide { "-mwasm64" } else { "-mwasm32" },
                if padding_first { "padding.o" } else { "target.o" },
                if padding_first { "target.o" } else { "padding.o" },
                "pointer.o",
                "-o",
                if fresh { "scratch/out" } else { "out" },
            ])
            .env("BALD_CACHE", cache(dir, fresh)),
    )
}
fn data_proof(wide: bool, tls: bool) {
    let temp = bald_test_support_incremental::fixture();
    let dir = temp.path();
    let word = if wide { "int64" } else { "int32" };
    let ty = if wide { "i64" } else { "i32" };
    let pointer = if tls {
        format!(
            ".functype get () -> ({ty})\n.section .text.get,\"\",@\n.globl get\nget:\n.functype get () -> ({ty})\n{ty}.const target@TLSREL\nend_function\n"
        )
    } else {
        format!(
            ".section .data.pointer,\"\",@\n.globl pointer\n.type pointer,@object\npointer:\n.{word} target\n.size pointer,{}\n",
            if wide { 8 } else { 4 }
        )
    };
    compile(dir, wide, "pointer", &pointer);
    for (padding, offset) in [(16, 0), (48, 0), (80, 16), (16, 0)] {
        compile(
            dir,
            wide,
            "target",
            &format!(
                ".section .{}.target,\"{}\",@\n.skip {offset}\n.globl target\n.type target,@object\ntarget:\n.int32 7\n.size target,4\n",
                if tls { "tdata" } else { "data" },
                if tls { "T" } else { "" }
            ),
        );
        compile(
            dir,
            wide,
            "padding",
            &format!(
                ".section .data.padding,\"\",@\n.globl padding\n.type padding,@object\npadding:\n.skip {padding}\n.size padding,{padding}\n"
            ),
        );
        link(dir, wide, false);
        link(dir, wide, true);
        bald_test_support_incremental::assert_scratch(dir);
    }
    let log = link(dir, wide, false);
    assert!(log.contains("null-link:"), "{log}");
}
#[test]
fn wasm32_partial_data_ignores_its_own_address() {
    data_proof(false, false);
}
#[test]
fn wasm64_partial_data_ignores_its_own_address() {
    data_proof(true, false);
}
#[test]
fn wasm32_partial_tls_ignores_the_segment_address() {
    data_proof(false, true);
}
#[test]
fn wasm64_partial_tls_ignores_the_segment_address() {
    data_proof(true, true);
}

fn uint(bytes: &[u8], at: &mut usize) -> usize {
    let mut value = 0;
    for shift in (0..35).step_by(7) {
        let byte = bytes[*at];
        *at += 1;
        value |= usize::from(byte & 127) << shift;
        if byte < 128 {
            return value;
        }
    }
    panic!("invalid ULEB32")
}
fn local_relative_object(dir: &Path, wide: bool) {
    let path = dir.join("pointer.o");
    let mut bytes = std::fs::read(&path).unwrap();
    let mut at = 8;
    let mut changed = false;
    while at < bytes.len() {
        let kind = bytes[at];
        at += 1;
        let len = uint(&bytes, &mut at);
        let end = at + len;
        if kind == 0 {
            let len = uint(&bytes, &mut at);
            let relocations = &bytes[at..at + len] == b"reloc.DATA";
            at += len;
            if relocations {
                uint(&bytes, &mut at);
                assert_eq!(uint(&bytes, &mut at), 1);
                assert_eq!(bytes[at], if wide { 16 } else { 5 });
                bytes[at] = if wide { 27 } else { 23 };
                changed = true;
            }
        }
        at = end;
    }
    assert!(changed);
    std::fs::write(path, bytes).unwrap();
}

#[test]
fn partial_patches_retain_resolved_fields_when_input_bytes_change() {
    for (wide, code) in [(false, false), (false, true), (true, false), (true, true)] {
        let temp = bald_test_support_incremental::fixture();
        let dir = temp.path();
        compile(
            dir,
            wide,
            "target",
            ".functype target () -> ()\n.globl target\ntarget:\n.functype target () -> ()\nend_function\n",
        );
        compile(dir, wide, "padding", ".section .data.padding,\"\",@\n.int32 0\n");
        let bits = if wide { 64 } else { 32 };
        let source = if code {
            format!(
                ".functype target () -> ()\n.functype pointer () -> (i{bits})\n.globl pointer\npointer:\n.functype pointer () -> (i{bits})\ni{bits}.const target\nend_function\n"
            )
        } else {
            format!(
                ".functype target () -> ()\n.section .data.pointer,\"\",@\n.globl pointer\n.type pointer,@object\npointer:\n.int{bits} target\n.size pointer,{}\n",
                bits / 8
            )
        };
        compile(dir, wide, "pointer", &source);
        let original = std::fs::read(dir.join("pointer.o")).unwrap();
        let mut at = 8;
        let mut sections = Vec::new();
        let mut field = None;
        while at < original.len() {
            let kind = original[at];
            at += 1;
            let len = uint(&original, &mut at);
            let end = at + len;
            sections.push(at);
            if kind == 0 {
                let mut cursor = at;
                let len = uint(&original, &mut cursor);
                if original[cursor..cursor + len].starts_with(b"reloc.") {
                    cursor += len;
                    let target = uint(&original, &mut cursor);
                    assert_eq!(uint(&original, &mut cursor), 1);
                    assert_eq!(
                        original[cursor],
                        match (wide, code) {
                            (false, false) => 2,
                            (false, true) => 1,
                            (true, false) => 19,
                            (true, true) => 18,
                        }
                    );
                    cursor += 1;
                    field = Some(sections[target] + uint(&original, &mut cursor));
                }
            }
            at = end;
        }
        let field = field.unwrap();
        for (step, value) in [0u64, 42, 7, 0].into_iter().enumerate() {
            let mut bytes = original.clone();
            if code {
                bytes[field] = value as u8 | 0x80;
            } else {
                let width = if wide { 8 } else { 4 };
                bytes[field..field + width].copy_from_slice(&value.to_le_bytes()[..width]);
            }
            std::fs::write(dir.join("pointer.o"), bytes).unwrap();
            let log = link(dir, wide, false);
            if step > 0 {
                assert!(log.contains("patch-link:"), "{log}");
            }
            link(dir, wide, true);
            assert_eq!(linked_output(dir), scratch_output(dir), "wide={wide}, code={code}: {log}");
        }
    }
}
fn relative_proof(wide: bool) {
    let temp = bald_test_support_incremental::fixture();
    let dir = temp.path();
    compile(
        dir,
        wide,
        "pointer",
        &format!(
            ".section .data.pointer,\"\",@\n.globl pointer\n.type pointer,@object\npointer:\n.int{} target\n.size pointer,{}\n",
            if wide { 64 } else { 32 },
            if wide { 8 } else { 4 }
        ),
    );
    local_relative_object(dir, wide);
    for (padding, tail) in [(16, 0), (48, 0), (80, 16), (16, 0)] {
        compile(
            dir,
            wide,
            "target",
            &format!(
                ".section .data.target,\"\",@\n.globl target\n.type target,@object\ntarget:\n.int32 7\n.size target,4\n.skip {tail}\n"
            ),
        );
        compile(
            dir,
            wide,
            "padding",
            &format!(
                ".section .data.padding,\"\",@\n.globl padding\n.type padding,@object\npadding:\n.skip {padding}\n.size padding,{padding}\n"
            ),
        );
        link_order(dir, wide, false, true);
        link_order(dir, wide, true, true);
        bald_test_support_incremental::assert_scratch(dir);
    }
}
#[test]
fn wasm32_partial_local_relative_fields_survive_comovement() {
    relative_proof(false);
}
#[test]
fn wasm64_partial_local_relative_fields_survive_comovement() {
    relative_proof(true);
}

/// As `large_macho_partial_links_keep_no_record_per_relocation`: here each
/// record also holds the bytes of its whole chunk.
#[test]
fn large_partial_links_keep_no_transformed_chunks() {
    let dir = bald_test_support_incremental::fixture();
    let dir = dir.path();
    for count in [600, 601, 602] {
        for (name, symbol) in [("target", "target"), ("padding", "padding"), ("pointer", "pointer")] {
            let source = format!(
                ".section .data.{symbol},\"\",@\n.globl {symbol}\n{symbol}:\n.rept {count}\n.int32 {symbol}\n.endr\n.size {symbol}, {}\n",
                4 * count
            );
            compile(dir, false, name, &source);
        }
        link(dir, false, false);
        link(dir, false, true);
        assert!(linked_output(dir) == scratch_output(dir), "count={count}");
        let store = std::fs::metadata(dir.join("cache.wasm-reuse")).map_or(0, |metadata| metadata.len());
        assert!(store < 1000, "count={count}: {store}");
    }
}
