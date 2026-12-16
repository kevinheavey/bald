mod common;

use bald_coff::CoffObject;
use bald_pe_write_plan::PeOptions;
use bald_pe_write_types::StdcallExports;

fn recorded(extra: &str, merge: Option<&str>, target: &str, machine: u16) -> bool {
    let t = tempfile::tempdir().unwrap();
    let input = t.path().join("input.s");
    let object = t.path().join("input.obj");
    let name = if machine == 0x14c { "_entry" } else { "entry" };
    let code = if machine == 0xaa64 { ".long 0x52800540,0xd65f03c0" } else { ".byte 0xb8,42,0,0,0,0xc3" };
    let directive = merge.map_or(String::new(), |m| format!(".section .drectve,\"yn\"\n.ascii \" /merge:{m}\"\n"));
    std::fs::write(&input, format!(".text\n.p2align 2\n.globl {name}\n{name}: {code}\n{extra}\n{directive}")).unwrap();
    let result = bald_test_support_pe::pe::assembler(target).arg("-o").arg(&object).arg(&input).output().unwrap();
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    let data = std::fs::read(&object).unwrap();
    let objects = [CoffObject::parse("input.obj", &data).unwrap()];
    let options = PeOptions {
        image: bald_pe_write_plan::ImageOptions {
            entry: name.into(),
            machine,
            base: if machine == 0x14c { 0x400000 } else { 0x140000000 },
            ..Default::default()
        },
        incremental: true,
        incremental_record: true,
        incremental_generation: bald_input_cache_format::Generation([7; 16]),
        incremental_inputs: Some(["input.obj".to_owned()].into_iter().collect()),
        stdcall: StdcallExports { msvc: true, ..StdcallExports::default() },
        ..PeOptions::default()
    };
    let output = common::link(&objects, &[], &options).unwrap();
    let bald_pe_write_plan::Recording::Ready(recorded) = output.recording else { panic!("expected eager record") };
    assert_eq!(recorded.incremental.is_some(), recorded.state.is_some());
    recorded.state.is_some()
}

#[test]
fn ordinary_merge_aliases_and_proved_callbacks_keep_incremental_records() {
    for (target, machine, pointer, name) in [
        ("x86_64-pc-windows-msvc", 0x8664, ".quad", "entry"),
        ("aarch64-pc-windows-msvc", 0xaa64, ".quad", "entry"),
        ("i686-pc-windows-msvc", 0x14c, ".long", "_entry"),
    ] {
        assert!(recorded("", None, target, machine));
        assert!(recorded(".section .rdata,\"dr\"\n.long 7", Some(".rdata=.text"), target, machine));
        assert!(recorded(".data\n.long 7\n.bss\n.space 32", Some(".data=.rdata"), target, machine));
        let callback = format!(
            ".section .rdata,\"dr\"\n.long 1\n.section .xdata,\"dr\"\n.long 0\n.section .CRT$XCU,\"dr\"\n{pointer} {name}"
        );
        assert!(recorded(&callback, Some(".CRT=.rdata"), target, machine));
    }
}

#[test]
fn gnu_import_members_can_only_merge_into_read_only_data() {
    let target = "x86_64-pc-windows-msvc";
    let body = ".rva lookup\n.long 0,0\n.rva dllname,iat\n.section .idata$3,\"dw\"\n.space 20\n\
             .section .idata$4,\"dw\"\nlookup:.rva hint\n.long 0\n.quad 0\n\
             .section .idata$5,\"dw\"\niat:.rva hint\n.long 0\n.quad 0\n\
             .section .idata$6,\"dr\"\nhint:.short 0\n.asciz \"ExitProcess\"\n\
             .section .idata$7,\"dr\"\ndllname:.asciz \"KERNEL32.dll\"";
    let source = format!(".section .rdata,\"dr\"\n.long 1\n.section .idata$2,\"dr\"\n{body}");
    // Replaying these members later requires a full link, but unrelated
    // body edits can reuse the recorded import directory in .rdata.
    assert!(recorded(&source, Some(".idata=.rdata"), target, 0x8664));
    // Native directives follow the default .idata to .rdata merge.
    assert!(!recorded(&source, Some(".rdata=.text"), target, 0x8664));
}

#[test]
fn untracked_loader_and_crt_merges_remain_guarded() {
    let target = "x86_64-pc-windows-msvc";
    for (section, merge) in [
        (".didat$2", ".didat=.rdata"),
        (".tls$A", ".tls=.rdata"),
        (".CRT$Q", ".CRT=.rdata"),
        (".CRT$XCU", ".CRT=.text"),
    ] {
        let source = format!(".section .rdata,\"dr\"\n.long 1\n.section {section},\"dr\"\n.quad entry");
        assert!(!recorded(&source, Some(merge), target, 0x8664), "unguarded merge: {section} {merge}");
    }
}
