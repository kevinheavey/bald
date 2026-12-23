#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]

mod common;

use bald_validate::{Error, Options, validate};
use bald_validate_elf::parse;
use common::{assemble, link, run};
use std::fs;
use std::process::Command;

const ENTRY: &str = ".globl _start\n_start: call foo\nret\n";

// The only observable difference between the two candidates is *which*
// object the live pointer denotes. Retain both possible referents so either
// address looks plausible, even under GC and with no output symbol table.
#[test]
fn identical_code_does_not_authorize_the_losing_groups_pointer() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = assemble(dir, "entry.o", &format!("{ENTRY}.section .rodata\n.globl x,y\nx: .quad 5\ny: .quad 5\n"));
    let candidate = r#"
.section .text.foo,"axG",@progbits,foo,comdat
.globl foo
foo: ret
.section .data.ptr,"awG",@progbits,foo,comdat
.globl ptr
ptr: .quad x
"#;
    let left = assemble(dir, "left.o", candidate);
    let right = assemble(dir, "right.o", &candidate.replace(".quad x", ".quad y"));
    let one = [&entry[..], &left, &right];
    let two = [&entry[..], &right, &left];
    for gc_sections in [false, true] {
        for stripped in [false, true] {
            let options = Options { gc_sections, stripped, ..Options::default() };
            let first = link(dir, &["entry.o", "left.o", "right.o"], gc_sections, stripped);
            let second = link(dir, &["entry.o", "right.o", "left.o"], gc_sections, stripped);
            let report = validate(&options, &one, &first).unwrap();
            assert_eq!(report, validate(&options, &two, &second).unwrap());
            assert_eq!((report.sections, report.fields, report.bytes), (4, 2, 31));
            let x = parse(&first).unwrap();
            let y = parse(&second).unwrap();
            for s in x.sections.iter().filter(|s| s.flags & 2 != 0 && s.size != 0) {
                let other = y.sections.iter().find(|t| t.name == s.name).unwrap();
                assert_eq!(s.data == other.data, s.name != b".data");
            }
            assert!(matches!(validate(&options, &one, &second), Err(Error::Contradiction(_))));
            assert!(matches!(validate(&options, &two, &first), Err(Error::Contradiction(_))));
        }
    }
}

#[test]
fn link_order_metadata_follows_the_winning_text_section() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = assemble(dir, "entry.o", ENTRY);
    // 'signature' is a local assembler label on the group header.
    let candidate = r#"
.section .text.foo,"axG",@progbits,signature,comdat
.globl foo
foo: ret
.section .rodata.meta,"ao",@progbits,.text.foo
.quad 17
"#;
    let first = assemble(dir, "one.o", candidate);
    let second = assemble(dir, "two.o", &candidate.replace("17", "19"));
    let inputs = [&entry[..], &first, &second];
    for gc_sections in [false, true] {
        let options = Options { gc_sections, ..Options::default() };
        let mut output = link(dir, &["entry.o", "one.o", "two.o"], gc_sections, false);
        let report = validate(&options, &inputs, &output).unwrap();
        assert_eq!((report.sections, report.fields, report.bytes), (3, 1, 15));
        let image = parse(&output).unwrap();
        let meta = image.sections.iter().position(|s| s.name == b".rodata").unwrap();
        assert_eq!(image.sections[meta].data, 17u64.to_le_bytes());
        let table = u64::from_le_bytes(output[40..48].try_into().unwrap()) as usize;
        let sh_link = table + meta * 64 + 40;
        output[sh_link..sh_link + 4].copy_from_slice(&(meta as u32).to_le_bytes());
        assert!(matches!(validate(&options, &inputs, &output), Err(Error::Contradiction(_))));
    }
}

#[test]
fn gcc_and_clang_template_instantiations_share_one_definition() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = assemble(dir, "entry.o", &ENTRY.replace("foo", "_Z9candidateILi7EEii"));
    fs::write(
        dir.join("candidate.cc"),
        "template<int N> int candidate(int x) { return x + N; }\ntemplate int candidate<7>(int);\n",
    )
    .unwrap();
    for (compiler, name) in [("g++", "gcc.o"), ("clang++", "clang.o")] {
        let mut cmd = Command::new(compiler);
        if compiler == "clang++" {
            cmd.arg("-fno-addrsig");
        }
        run(
            dir,
            cmd.args([
                "-c",
                "-O2",
                "-fno-exceptions",
                "-fno-unwind-tables",
                "-fno-asynchronous-unwind-tables",
                "-ffunction-sections",
                "-fcf-protection=none",
                "-o",
                name,
                "candidate.cc",
            ]),
        );
    }
    let gcc = fs::read(dir.join("gcc.o")).unwrap();
    let clang = fs::read(dir.join("clang.o")).unwrap();
    let opts = Options { gc_sections: true, ..Options::default() };
    for (a, b, left, right) in [("gcc.o", "clang.o", &gcc, &clang), ("clang.o", "gcc.o", &clang, &gcc)] {
        let image = link(dir, &["entry.o", a, b], true, false);
        let report = validate(&opts, &[&entry, left, right], &image).unwrap();
        assert_eq!((report.sections, report.fields), (2, 1));
    }
}

#[test]
fn gnu_linkonce_competes_with_only_same_key_single_member_groups() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let stack = ".section .note.GNU-stack,\"\",@progbits\n";
    let entry = assemble(dir, "entry.o", &format!("{ENTRY}{stack}"));
    let legacy =
        assemble(dir, "old.o", &format!(".section .gnu.linkonce.t.foo,\"ax\"\n.weak foo\nfoo: nop; ret\n{stack}"));
    let group = ".section .text.foo,\"axG\",@progbits,foo,comdat\n.weak foo\nfoo: ret\n";
    let single = assemble(dir, "single.o", &format!("{group}{stack}"));
    let multi =
        assemble(dir, "multi.o", &format!("{group}.section .rodata.x,\"aG\",@progbits,foo,comdat\n.long 1\n{stack}"));
    let other = assemble(dir, "other.o", &format!("{}{stack}", group.replace("foo", "bar")));
    let opts = Options { driver: Some(bald_validate_invocation::Driver::Gnu), ..Options::default() };
    let check = |a, b, left: &[u8], right: &[u8], sections| {
        let out = link(dir, &["entry.o", a, b], false, false);
        let c = validate(&opts, &[&entry, left, right], &out).unwrap();
        assert_eq!(c.sections, sections);
        out
    };
    let first = check("old.o", "single.o", &legacy, &single, 2);
    let second = check("single.o", "old.o", &single, &legacy, 2);
    assert!(matches!(validate(&opts, &[&entry, &legacy, &single], &second), Err(Error::Contradiction(_))));
    assert!(matches!(validate(&opts, &[&entry, &single, &legacy], &first), Err(Error::Contradiction(_))));
    check("old.o", "old.o", &legacy, &legacy, 2);
    check("old.o", "other.o", &legacy, &other, 3);
    let both = check("old.o", "multi.o", &legacy, &multi, 4);
    assert!(matches!(validate(&opts, &[&entry, &legacy, &single], &both), Err(Error::Contradiction(_))));
}

#[test]
fn patchable_entries_root_code_only_without_link_order() {
    use std::os::unix::process::CommandExt;
    let Some(ld) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let opts = Options { gc_sections: true, ..Options::default() };
    for driver in ["ld.bfd", "ld.lld"] {
        for (ordered, live, expected) in [(false, false, 3), (true, false, 1), (true, true, 3)] {
            let owner = if ordered { "\"awo\",@progbits,.text.probe" } else { "\"aw\",@progbits" };
            let call = if live { "call probe" } else { "" };
            let src = format!(
                r#"
.globl _start
_start: {call}
ret
.section .text.probe,"ax",@progbits
probe: nop; ret
.section __patchable_function_entries,{owner}
.p2align 3
.quad probe
.section .note.GNU-stack,"",@progbits
"#
            );
            let input = assemble(dir, "in.o", &src);
            let result = Command::new(fs::canonicalize(&ld).unwrap())
                .arg0(driver)
                .current_dir(dir)
                .args([
                    "--no-incremental",
                    "--no-fork",
                    "-static",
                    "--gc-sections",
                    "-e",
                    "_start",
                    "-o",
                    "out",
                    "in.o",
                ])
                .output()
                .unwrap();
            assert!(result.status.success(), "{result:?}");
            assert_eq!(String::from_utf8_lossy(&result.stderr).contains("has no SHF_LINK_ORDER"), !ordered);
            let mut output = fs::read(dir.join("out")).unwrap();
            let c = validate(&opts, &[&input], &output).unwrap();
            assert_eq!(c.sections, expected);
            let elf = parse(&output).unwrap();
            let table = elf.sections.iter().find(|s| s.name == b"__patchable_function_entries");
            assert_eq!(table.is_some(), !ordered || live);
            if let Some(s) = table {
                let at = s.offset as usize;
                output[at] ^= 1;
                assert!(matches!(validate(&opts, &[&input], &output), Err(Error::Contradiction(_))));
            }
        }
    }
}

#[test]
fn ordered_patch_entries_omit_dead_owners_and_cannot_exchange_live_targets() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let source = r#"
.globl _start
_start: call beta
call gamma
ret
.macro entry target
.section .text.\target,"ax",@progbits
\target: nop; ret
.section __patchable_function_entries,"awo",@progbits,.text.\target
.p2align 3
.quad \target
.endm
entry alpha
entry beta
entry gamma
.section .note.GNU-stack,"",@progbits
"#;
    let obj = assemble(dir, "probe.o", source);
    let mut image = link(dir, &["probe.o"], true, false);
    let opts = Options { gc_sections: true, ..Options::default() };
    let c = validate(&opts, &[&obj], &image).unwrap();
    assert_eq!((c.sections, c.fields), (5, 4));
    let elf = parse(&image).unwrap();
    let table = elf.sections.iter().find(|s| s.name == b"__patchable_function_entries").unwrap();
    assert_eq!(table.size, 16);
    let start = table.offset as usize;
    image[start..start + 16].rotate_left(8);
    assert!(matches!(validate(&opts, &[&obj], &image), Err(Error::Contradiction(_))));
}

#[test]
fn repeated_private_group_signature_in_one_object_keeps_the_first_member_set() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let source = r#"
.globl _start
_start: ret
.section .text.a,"axG",@progbits,foo,comdat
.local foo
foo: ret
.section .text.b,"axG",@progbits,bar,comdat
.local bar
bar: nop; ret
.section .note.GNU-stack,"",@progbits
"#;
    let mut object = assemble(dir, "two.o", source);
    let both = link(dir, &["two.o"], false, false);
    // GNU as would put sections sharing the same key into one group.
    // Give the two local signatures the same name after assembly.
    let pos = object.windows(5).position(|w| w == b"\0bar\0").unwrap();
    object[pos + 1..pos + 4].copy_from_slice(b"foo");
    fs::write(dir.join("two.o"), &object).unwrap();
    let one = link(dir, &["two.o"], false, false);
    let args = ["ld.bfd", "--no-incremental", "-static", "-e", "_start", "-o", "out", "two.o"].map(Into::into);
    let cmd = bald_validate_invocation::capture(dir, &args).unwrap();
    assert_eq!(bald_validate::validate_invocation(&cmd, &one).unwrap().sections, 2);
    assert!(matches!(bald_validate::validate_invocation(&cmd, &both), Err(Error::Contradiction(_))));
    let elf = parse(&object).unwrap();
    let at = elf.sections.iter().find(|s| s.kind == 17).unwrap().offset as usize;
    object[at] = 2;
    fs::write(dir.join("two.o"), &object).unwrap();
    let cmd = bald_validate_invocation::capture(dir, &args).unwrap();
    assert!(
        matches!(bald_validate::validate_invocation(&cmd,&one),Err(Error::Unsupported(why)) if why.contains("GRP_COMDAT"))
    );
}

#[test]
fn discarded_hidden_definitions_restrict_the_selected_comdat() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = assemble(dir, "entry.o", ENTRY);
    let source = r#"
.section .text.foo,"axG",@progbits,foo,comdat
.weak foo
.type foo,@function
foo: ret
.size foo,.-foo
.section .data.item,"awG",@progbits,foo,comdat
.globl item
.type item,@object
item: .long 42
.size item,.-item
"#;
    let visible = assemble(dir, "default.o", source);
    run(dir, Command::new("ar").args(["rcs", "libfoo.a", "default.o"]));
    let library = fs::read(dir.join("libfoo.a")).unwrap();
    let options = Options::default();
    let public = link(dir, &["entry.o", "libfoo.a", "default.o"], false, false);
    validate(&options, &[&entry, &library, &visible], &public).unwrap();
    for name in ["foo", "item"] {
        let hidden = assemble(dir, "hidden.o", &format!(".hidden {name}\n{source}"));
        let inputs = [&entry[..], &library, &hidden];
        let image = link(dir, &["entry.o", "libfoo.a", "hidden.o"], false, false);
        validate(&options, &inputs, &image).unwrap();
        assert!(matches!(validate(&options, &inputs, &public), Err(Error::Contradiction(_))));
    }
}

#[test]
fn compact_group_relocations_have_the_same_obligations_as_rela() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = assemble(dir, "entry.o", ".globl _start, x\n_start: ret\nx: ret\n");
    let mut bytes =
        assemble(dir, "ptr.o", ".section .data.ptr,\"awG\",@progbits,ptr,comdat\n.globl ptr\nptr: .quad x\n");
    let image = link(dir, &["entry.o", "ptr.o"], false, false);
    let options = Options::default();
    let expected = validate(&options, &[&entry, &bytes], &image).unwrap();
    assert_eq!(expected.fields, 1);

    // Re-encode the single R_X86_64_64 in the same extent. The symbol
    // and type change from zero. Offset and explicit addend stay zero.
    let elf = parse(&bytes).unwrap();
    let index = elf.sections.iter().position(|s| s.name == b".rela.data.ptr").unwrap();
    let offset = elf.sections[index].offset as usize;
    let sym = elf.relas[0].symbol;
    assert!(sym < 64);
    let header = u64::from_le_bytes(bytes[40..48].try_into().unwrap()) as usize + 64 * index;
    bytes[header + 4..header + 8].copy_from_slice(&0x4000_0014u32.to_le_bytes());
    for (field, value) in [(32, 4u64), (48, 1), (56, 1)] {
        bytes[header + field..header + field + 8].copy_from_slice(&value.to_le_bytes());
    }
    bytes[offset..offset + 4].copy_from_slice(&[12, 3, sym as u8, 1]);
    assert_eq!(validate(&options, &[&entry, &bytes], &image).unwrap(), expected);
    bytes[header + 32] = 5;
    bytes[offset + 1] = 7;
    bytes[offset + 4] = 1;
    assert!(matches!(validate(&options, &[&entry, &bytes], &image), Err(Error::Contradiction(_))));
    bytes[header + 32] = 4;
    assert!(parse(&bytes).is_err());
}
