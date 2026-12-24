mod common;

use bald_coff::CoffObject;
use bald_pe_write_plan::PeOptions;
use bald_pe_write_types::StdcallExports;

fn record(extra: &str, i386: bool) -> bool {
    let temp = tempfile::tempdir().unwrap();
    let input = temp.path().join("input.s");
    let output = temp.path().join("input.o");
    std::fs::write(&input, format!(".text\n.globl start\nstart: movl $10, %eax\nret\n{extra}")).unwrap();
    let triple = if i386 { "i686-windows-gnu" } else { "x86_64-windows-gnu" };
    let compiled = bald_test_support_pe::pe::assembler(triple).arg("-o").arg(&output).arg(&input).output().unwrap();
    assert!(compiled.status.success(), "{}", String::from_utf8_lossy(&compiled.stderr));
    let bytes = std::fs::read(output).unwrap();
    let objects = [CoffObject::parse("input.o", &bytes).unwrap()];
    let options = PeOptions {
        image: bald_pe_write_plan::ImageOptions {
            entry: "start".into(),
            machine: if i386 { 0x14c } else { 0x8664 },
            base: if i386 { 0x400000 } else { 0x140000000 },
            ..Default::default()
        },
        incremental: true,
        incremental_record: true,
        mingw_section_names: true,
        stdcall: StdcallExports { msvc: true, mingw: true, ..StdcallExports::default() },
        ..PeOptions::default()
    };
    let output = common::link(&objects, &[], &options).unwrap();
    let bald_pe_write_plan::Recording::Ready(recorded) = output.recording else { panic!("expected eager record") };
    recorded.state.is_some()
}

#[test]
fn runtime_lists_whose_shape_a_patch_can_keep_gain_native_state() {
    assert!(record("", false));
    assert!(record("", true));
    for list in ["ctors", "ctors.100", "dtors", "dtors$b"] {
        assert!(record(&format!(".section .{list},\"dw\"\n.quad start\n"), false), "{list}");
        assert!(record(&format!(".section .{list},\"dw\"\n.long start\n"), true), "{list}");
    }
    for odd in [".section .ctors_a,\"dw\"\n.quad start\n", ".section .ctors,\"bw\"\n.zero 8\n"] {
        assert!(!record(odd, false), "a list that is not understood was admitted: {odd}");
    }
}
