//! `-sectalign` naming a section by its output (renamed) name, and the last
//! one winning, compared with ld64.lld, and `-r -d` defining common symbols
//! in `__DATA,__common`.

use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_lld::Flavor;

#[test]
fn sectalign_applies_to_the_output_segment_and_section_names() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-readobj"], false) else { return };
    let obj = t.obj_for(
        "mac",
        "x86_64-apple-macos",
        &[],
        ".text\n.globl _main\n_main: ret\n.section __DATA,__const\n.quad 7\n",
    );
    let rename = ["-rename_section", "__DATA", "__const", "__RENAMED", "__value"];
    for (options, segment, section) in [(&[][..], "__DATA_CONST", "__const"), (&rename[..], "__RENAMED", "__value")] {
        for linker in t.lld_pair(Flavor::Ld64Lld) {
            let platform = ["-arch", "x86_64", "-platform_version", "macos", "13.0", "13.0", "-dylib", "-data_const"];
            let align = ["-sectalign", segment, section, "0x4000", "-o", "out", &obj];
            t.run_ok(&linker, &[&platform[..], options, &align].concat());
            let headers = t.tool("llvm-readobj", &["--sections", "out"]);
            let record =
                headers.split("Section {").find(|record| record.contains(&format!("Name: {section} "))).unwrap();
            let case = format!("{} {section}:\n{record}", linker.display());
            assert!(record.contains(&format!("Segment: {segment} ")) && record.contains("Alignment: 14\n"), "{case}");
            let address = record.split_once("Address: 0x").unwrap().1.lines().next().unwrap();
            assert_eq!(u64::from_str_radix(address, 16).unwrap() % 0x4000, 0, "{case}");
        }
    }
}

/// The last `-sectalign` for a section wins, as in ld64.lld, even when an
/// earlier one asked for more. ld64.lld can then set the section below
/// what its inputs need, misaligning them; Bald keeps their alignment.
#[test]
fn the_last_sectalign_wins_without_misaligning_inputs() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-readobj"], false) else { return };
    let source = ".text\n.globl _main\n_main: ret\n.section __TEXT,__const\n.p2align 6\n.quad 7\n";
    let obj = t.obj_for("last", "x86_64-apple-macos", &[], source);
    let link = |linker: &std::path::Path, last: &str| {
        let platform = ["-arch", "x86_64", "-platform_version", "macos", "13.0", "13.0", "-dylib"];
        let align = ["-sectalign", "__TEXT", "__const", "0x4000", "-sectalign", "__TEXT", "__const", last];
        t.run_ok(linker, &[&platform[..], &align, &["-o", "out", &obj]].concat());
        let headers = t.tool("llvm-readobj", &["--sections", "out"]);
        let record = headers.split("Section {").find(|record| record.contains("Name: __const ")).unwrap().to_owned();
        let address = record.split_once("Address: 0x").unwrap().1.lines().next().unwrap();
        let address = u64::from_str_radix(address, 16).unwrap();
        (record, address)
    };
    for linker in t.lld_pair(Flavor::Ld64Lld) {
        let (record, address) = link(&linker, "0x80");
        assert!(record.contains("Alignment: 7\n") && address % 0x80 == 0, "{}:\n{record}", linker.display());
    }
    let (record, address) = link(&t.bald("ld64.lld"), "0x4");
    assert!(record.contains("Alignment: 6\n") && address % 0x40 == 0, "{record}");
}

/// LLD's Mach-O driver does not implement `-r`, so the section and nlist
/// contract is checked directly, with the ordinary `-r` as a control.
#[test]
fn relocatable_define_commons_allocates_them_in_data_common() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-nm", "llvm-objdump", "llvm-readobj"], false) else { return };
    let ld64 = t.bald("ld64.lld");
    let partial = |define: bool, inputs: &[&str]| {
        let mut args = vec!["-platform_version", "macos", "11", "11", "-r"];
        args.extend(define.then_some("-d"));
        args.extend(["-arch", "x86_64", "-o", "out"]);
        args.extend(inputs);
        t.run_ok(&ld64, &args);
        t.tool("llvm-nm", &["-m", "out"])
    };
    let obj = t.obj_for("common", "x86_64-apple-macos", &[], ".comm _common,24,4\n");
    assert!(partial(false, &[&obj]).contains("(common)"));
    let symbols = partial(true, &[&obj]);
    assert!(symbols.contains("(__DATA,__common)") && !symbols.contains("(common)"), "{symbols}");
    let other = t.obj_for("common2", "x86_64-apple-macos", &[], ".comm _common,40,5\n.comm _second,8,3\n");
    let symbols = partial(true, &[&obj, &other]);
    assert_eq!(symbols.matches("external _common").count(), 1, "{symbols}");
    assert!(!symbols.contains("(common)"), "{symbols}");
    assert!(t.tool("llvm-objdump", &["--macho", "--section-headers", "out"]).contains("__common"));
    let details = t.tool("llvm-readobj", &["--sections", "out"]);
    let common = details.split("Section {").find(|record| record.contains("Name: __common ")).unwrap();
    assert!(common.contains("Size: 0x30\n") && common.contains("Alignment: 5\n"), "{common}");
    let strong = t.obj_for("strong", "x86_64-apple-macos", &[], ".data\n.globl _common\n_common: .quad 7\n");
    let symbols = partial(true, &[&obj, &other, &strong]);
    assert!(
        symbols.lines().any(|line| line.contains("(__DATA,__data)") && line.contains("external _common")),
        "{symbols}"
    );
}

/// Every input section starts at address 0, so `-r -d` must place the new
/// `__common` past them: there, an FDE whose `pc_begin` field names `_f`
/// by address (no relocation) was taken to name the common at that address.
#[test]
fn relocatable_define_commons_do_not_overlap_the_code_frames_name() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-nm", "llvm-objdump"], false) else { return };
    let ld64 = t.bald("ld64.lld");
    // DW_CFA_GNU_args_size keeps the frame out of compact unwind: an FDE.
    let source = ".text\n.globl _f\n_f:\n.cfi_startproc\npushq %rbp\n.cfi_def_cfa_offset 16\n\
                  .cfi_offset %rbp, -16\n.cfi_escape 0x2e, 0x10\npopq %rbp\nretq\n.cfi_endproc\n\
                  .comm _aaa,4000,4\n.subsections_via_symbols\n";
    let obj = t.obj_for("frames", "x86_64-apple-macos", &[], source);
    let args = ["-platform_version", "macos", "11", "11", "-r", "-d", "-arch", "x86_64", "-o", "out", &obj];
    t.run_ok(&ld64, &args);
    let relocations = t.tool("llvm-objdump", &["--macho", "-r", "out"]);
    let frames = relocations.split("Relocation information").find(|part| part.contains("__eh_frame")).unwrap();
    assert!(frames.contains("UNSIGND False     _f") && !frames.contains("_aaa"), "{relocations}");
    let symbols = t.tool("llvm-nm", &["-n", "out"]);
    let address = |name: &str| {
        let line = symbols.lines().find(|line| line.ends_with(name)).unwrap();
        u64::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap()
    };
    assert!(address(" _aaa") > address(" _f"), "{symbols}");
}

/// An armv7 function reaches its exception table only through a scattered
/// SECTDIFF pair. `-r` read only section ordinals, judged the table
/// unreferenced, dropped it, and then failed on the pair naming it.
#[test]
fn relocatable_armv7_keeps_exception_tables_scattered_pairs_reach() {
    let Some(t) = AsmLinks::ready(&["clang++", "llvm-objdump"], false) else { return };
    t.write("e.cpp", "void g(int);\nint f(int x) { try { g(x); } catch (int e) { return e; } return 0; }\n");
    t.tool("clang++", &["--target=armv7-apple-ios9", "-c", "e.cpp", "-o", "e.o"]);
    let ld64 = t.bald("ld64.lld");
    t.run_ok(&ld64, &["-arch", "armv7", "-platform_version", "ios", "9.0", "10.0", "-r", "-o", "out", "e.o"]);
    let sections = t.tool("llvm-objdump", &["--macho", "--section-headers", "out"]);
    assert!(sections.contains("__gcc_except_tab"), "{sections}");
}

/// A losing weak copy's atom stays when its own object names a local label
/// in it: the label means that body, not the winning definition. `-r`
/// dropped it and then failed on the reference to the label.
#[test]
fn relocatable_keeps_a_losing_weak_body_a_local_label_reaches() {
    let Some(t) = AsmLinks::ready(&["clang", "llvm-objdump"], false) else { return };
    let ld64 = t.bald("ld64.lld");
    let weak = t.obj_for(
        "weak",
        "arm64-apple-macos",
        &[],
        ".text\n.globl _foo\n.weak_definition _foo\n_foo:\nret\nlhelper:\nret\n\
         .section __DATA,__const\n.p2align 3\n.quad lhelper\n",
    );
    let strong = t.obj_for("strong", "arm64-apple-macos", &[], ".text\n.globl _foo\n_foo:\nnop\nret\n");
    t.run_ok(&ld64, &["-arch", "arm64", "-platform_version", "macos", "11", "11", "-r", "-o", "out", &weak, &strong]);
    let relocations = t.tool("llvm-objdump", &["--macho", "-r", "out"]);
    let constants = relocations.split("Relocation information").find(|part| part.contains("__const")).unwrap();
    // The pointer still names the retained body, by section.
    assert!(constants.contains("UNSIGND"), "{relocations}");
}
