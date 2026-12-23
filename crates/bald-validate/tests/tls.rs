#![cfg(all(target_arch = "x86_64", target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]
mod common;

use bald_validate::{Error, Options, validate};
use bald_validate_elf::parse;
use common::{assemble, link, run};
use std::fs;
use std::process::Command;

const ENTRY: &str = r#"
.text
.globl _start
_start:
mov %fs:x@tpoff,%edi
lea y@tpoff(%rax),%rcx
ret
.data
.globl positions
positions: .quad y@tpoff
.long x@tpoff+1
.zero 4
.section .note.GNU-stack,"",@progbits
"#;

const FIRST: &str = r#"
.section .tdata,"awT",@progbits
.balign 4
.globl x
x: .long 77
.section .tbss,"awT",@nobits
.balign 32
.globl y
y: .skip 6
.section .note.GNU-stack,"",@progbits
"#;

const SECOND: &str = r#"
.section .tdata,"awT",@progbits
.balign 16
.globl other_x
other_x: .byte 33
.section .tbss,"awT",@nobits
.balign 8
.globl other_y
other_y: .skip 10
.section .note.GNU-stack,"",@progbits
"#;

#[test]
fn initialized_and_zero_fill_align_independently_in_one_tls_module() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = assemble(dir, "entry.o", ENTRY);
    let first = assemble(dir, "first.o", FIRST);
    let second = assemble(dir, "second.o", SECOND);
    let options = Options::default();
    for (reverse, initialized, total, x, y) in [(false, 17, 50, 0, 32), (true, 8, 70, 4, 64)] {
        let mut names = ["entry.o", "first.o", "second.o"];
        let mut inputs = [&entry[..], &first, &second];
        if reverse {
            names.swap(1, 2);
            inputs.swap(1, 2);
        }
        let image = link(dir, &names, false, false);
        assert_eq!(validate(&options, &inputs, &image).unwrap().fields, 4);
        let elf = parse(&image).unwrap();
        let tls = elf.segments.iter().position(|p| p.kind == 7).unwrap();
        let p = elf.segments[tls];
        assert_eq!((p.filesz, p.memsz, p.align), (initialized, total, 32));
        let section = |name: &[u8]| *elf.sections.iter().find(|s| s.name == name).unwrap();
        let symbol = |name: &[u8]| elf.symbols.iter().find(|s| s.name == name).unwrap().value;
        assert_eq!((symbol(b"x"), symbol(b"y")), (x, y));
        let reject = |at: usize, replacement: &[u8], reason: &str| {
            let mut bad = image.clone();
            bad[at..at + replacement.len()].copy_from_slice(replacement);
            let error = validate(&options, &inputs, &bad).unwrap_err();
            assert!(matches!(&error, Error::Contradiction(s) if s.contains(reason)), "{error}");
        };
        let header = elf.phoff as usize + 56 * tls;
        for (offset, value) in [(32, p.filesz + 1), (40, p.memsz - 1), (48, 16)] {
            reject(header + offset, &value.to_le_bytes(), "invalid PT_TLS");
        }
        reject(header + 8, &(p.offset - 32).to_le_bytes(), "wrong TLS layout");
        reject(header + 16, &(p.vaddr + 32).to_le_bytes(), "wrong TLS layout");
        reject(header + 4, &6u32.to_le_bytes(), "invalid PT_TLS");
        reject(header, &0u32.to_le_bytes(), "missing PT_TLS");
        reject(p.offset as usize, &[0xff], "unrelocated byte");
        if !reverse {
            reject(p.offset as usize + 4, &[1], "TLS padding");
        }
        // Correctly sized displacements into another live variable in this module.
        let tp = total.next_multiple_of(32);
        let other_x = symbol(b"other_x").wrapping_sub(tp) as i32;
        let other_y = symbol(b"other_y").wrapping_sub(tp);
        reject(section(b".text").offset as usize + 4, &other_x.to_le_bytes(), "relocation type 23");
        reject(section(b".data").offset as usize, &other_y.to_le_bytes(), "relocation type 18");
        // A regular data symbol can coincide with .tbss. It is still
        // not a TLS provider, even if its arithmetic displacement fits.
        let obj = parse(&entry).unwrap();
        let data = obj.symbols.iter().position(|s| s.name == b"positions").unwrap() as u32;
        let reference = obj.sections.iter().find(|s| s.name == b".rela.text").unwrap();
        let at = reference.offset as usize + 24 + 12;
        let mut bad = entry.clone();
        bad[at..at + 4].copy_from_slice(&data.to_le_bytes());
        assert!(matches!(validate(&options, &[&bad, inputs[1], inputs[2]], &image), Err(Error::Unsupported(_))));
        let row = elf.symbols.iter().position(|s| s.name == b"y").unwrap();
        let offset = section(b".symtab").offset as usize + row * 24 + 8;
        reject(offset, &symbol(b"other_y").to_le_bytes(), "wrong output definition");
    }
}

#[test]
fn gcc_local_exec_data_only_zero_only_and_mixed() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    for (source, filesz, memsz) in [
        ("__thread int x=13; int _start(void){return x;}", 4, 4),
        ("__thread int y; int _start(void){return y;}", 0, 4),
        ("__thread int x=13,y; int _start(void){return x+y;}", 4, 8),
    ] {
        fs::write(dir.join("tls.c"), source).unwrap();
        run(dir, Command::new("gcc").args(["-O2", "-fno-pic", "-fno-pie", "-ftls-model=local-exec", "-c", "tls.c"]));
        let input = fs::read(dir.join("tls.o")).unwrap();
        for stripped in [false, true] {
            let image = link(dir, &["tls.o"], true, stripped);
            let options = Options { gc_sections: true, stripped, ..Options::default() };
            let report = validate(&options, &[&input], &image).unwrap();
            assert_eq!(report.fields, memsz / 4);
            let elf = parse(&image).unwrap();
            let tls = elf.segments.iter().find(|p| p.kind == 7).unwrap();
            assert_eq!((tls.filesz, tls.memsz), (filesz, memsz as u64));
        }
    }
}

#[test]
fn initial_exec_loads_relax_to_the_selected_tls_offset() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let code = r#"
.text
.globl _start
_start:
mov x@GOTTPOFF(%rip),%rax
mov y@GOTTPOFF(%rip),%r13
mov %fs:(%rax),%edi
ret
.section .note.GNU-stack,"",@progbits
"#;
    let entry = assemble(dir, "entry.o", code);
    let vars = assemble(dir, "vars.o", FIRST);
    let inputs = [&entry[..], &vars];
    for gc in [false, true] {
        let options = Options { gc_sections: gc, ..Options::default() };
        let image = link(dir, &["entry.o", "vars.o"], gc, false);
        assert_eq!(validate(&options, &inputs, &image).unwrap().fields, 2);
        let elf = parse(&image).unwrap();
        let text = elf.sections.iter().find(|s| s.name == b".text").unwrap();
        assert_eq!(&text.data[..3], &[0x48, 0xc7, 0xc0]);
        assert_eq!(&text.data[7..10], &[0x49, 0xc7, 0xc5]);
        // Signed immediates differ only by 32, the distance between x
        // and y. Also change the extended-register bit and every other
        // byte, including the first unrelocated instruction.
        for at in 0..text.data.len() {
            let mut bad = image.clone();
            bad[text.offset as usize + at] ^= if at == 3 { 32 } else { 1 };
            assert!(matches!(validate(&options, &inputs, &bad), Err(Error::Contradiction(_))), "{at}");
        }
        let mut bad = image.clone();
        let at = text.offset as usize;
        bad[at..at + 3].copy_from_slice(&[0x48, 0x8d, 0x05]); // LEA instead of signed MOV
        assert!(matches!(validate(&options, &inputs, &bad), Err(Error::Contradiction(_))));
    }
}

#[test]
fn local_dynamic_relaxation_checks_both_the_base_and_its_uses() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let source = r#"
        static __thread volatile int empty;
        static __thread volatile int initialized = 40;
        int _start(void) { return empty + initialized; }
    "#;
    fs::write(dir.join("ld.c"), source).unwrap();
    for mode in ["-fplt", "-fno-plt"] {
        run(
            dir,
            Command::new("gcc").args([
                "-O2",
                "-fPIC",
                "-fno-asynchronous-unwind-tables",
                "-ftls-model=local-dynamic",
                mode,
                "-c",
                "ld.c",
            ]),
        );
        let input = fs::read(dir.join("ld.o")).unwrap();
        let obj = parse(&input).unwrap();
        assert_eq!(
            obj.relas.iter().map(|r| r.kind).collect::<Vec<_>>(),
            [20, if mode == "-fplt" { 4 } else { 41 }, 21, 21]
        );
        for gc in [false, true] {
            let options =
                Options { gc_sections: gc, driver: Some(bald_validate_invocation::Driver::Gnu), ..Options::default() };
            let output = link(dir, &["ld.o"], gc, false);
            let report = validate(&options, &[&input], &output).unwrap();
            assert_eq!(report.fields, 4);
            let elf = parse(&output).unwrap();
            let text = elf.sections.iter().find(|s| s.name == b".text").unwrap();
            for index in 0..text.data.len() {
                let mut bad = output.clone();
                bad[text.offset as usize + index] ^= 1;
                assert!(
                    matches!(validate(&options, &[&input], &bad), Err(Error::Contradiction(_))),
                    "{mode} byte {index}"
                );
            }
            // Lose the relation to the module base despite keeping
            // both referenced TLS declarations.
            let relas = obj.sections.iter().find(|s| s.name == b".rela.text").unwrap();
            let mut bad = input.clone();
            bad[relas.offset as usize + 8] = 19;
            assert!(matches!(validate(&options, &[&bad], &output), Err(Error::Unsupported(_))));
        }
    }
}

#[test]
fn static_and_pie_local_exec_edits_preserve_the_tls_template() {
    use std::os::unix::process::CommandExt;
    let Some(linker) = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER") else {
        eprintln!("skipping: BALD_INTERNAL_TEST_GC_LINKER is not set");
        return;
    };
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let source = r#"
.text
.globl _start
.type _start,@function
_start:
mov %fs:x@tpoff,%edi
lea y@tpoff(%rax),%rcx
ret
.size _start,.-_start
.section .tdata,"awT",@progbits
.balign 4
.globl x
x: .long 77
.section .tbss,"awT",@nobits
.balign 32
.globl y
y: .skip 6
.section .note.GNU-stack,"",@progbits
"#;
    for (driver, mode) in [("ld.bfd", "-static"), ("ld.bfd", "-pie"), ("ld.lld", "-pie")] {
        let pie = mode == "-pie";
        let name = format!("out-{driver}{mode}");
        for (value, zero) in [(77, 6), (83, 38), (77, 6)] {
            let input = assemble(
                dir,
                "module.o",
                &source.replace(".long 77", &format!(".long {value}")).replace(".skip 6", &format!(".skip {zero}")),
            );
            for reserved in [false, true] {
                let path = if reserved { &name } else { "fresh" };
                let args = [
                    mode,
                    if reserved { "--incremental" } else { "--no-incremental" },
                    "--no-fork",
                    "-o",
                    path,
                    "module.o",
                ];
                run(dir, Command::new(&linker).arg0(driver).args(args));
                let image = fs::read(dir.join(path)).unwrap();
                let options = Options {
                    reserved,
                    pie: pie.then_some(bald_validate_pie::Mode::Rela),
                    driver: Some(if driver == "ld.bfd" {
                        bald_validate_invocation::Driver::Gnu
                    } else {
                        bald_validate_invocation::Driver::Lld
                    }),
                    ..Options::default()
                };
                let check = |bytes: &[u8]| validate(&options, &[&input], bytes);
                let report = check(&image).unwrap();
                let argv: Vec<_> = std::iter::once(driver).chain(args).map(std::ffi::OsString::from).collect();
                let invocation = bald_validate_invocation::capture(dir, &argv).unwrap();
                bald_validate::validate_invocation(&invocation, &image).unwrap();
                assert_eq!((report.fields, report.dynamic_fields), (2, 0));
                let elf = if pie { bald_validate_elf::parse_pie(&image) } else { parse(&image) }.unwrap();
                let tls = elf.segments.iter().position(|s| s.kind == 7).unwrap();
                let header = elf.segments[tls];
                assert_eq!((header.filesz, header.memsz, header.align), (4, 32 + zero, 32));
                let mut offsets = vec![header.offset, elf.phoff + 56 * tls as u64 + 40];
                offsets
                    .extend(elf.sections.iter().filter(|s| matches!(s.name, b".got" | b".got.plt")).map(|s| s.offset));
                let text = elf.sections.iter().find(|s| s.name == b".text").unwrap();
                offsets.push(text.offset + 4);
                for at in offsets {
                    let mut wrong = image.clone();
                    wrong[at as usize] ^= 1;
                    assert!(matches!(check(&wrong), Err(Error::Contradiction(_))), "accepted change at {at:#x}");
                }
            }
        }
    }
}

#[test]
fn gnu_unique_tls_comdat_selects_one_template_and_checks_its_binding() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let entry = assemble(dir, "entry.o", ".globl _start\n_start: mov %fs:item@tpoff,%eax; ret\n");
    let provider = r#"
.section .tdata.item,"awTG",@progbits,item,comdat
.globl item
.type item,@gnu_unique_object
item: .long 42
.size item,4
"#;
    let first = assemble(dir, "first.o", provider);
    let second = assemble(dir, "second.o", &provider.replace("42", "77"));
    let inputs = [&entry[..], &first, &second];
    let image = link(dir, &["entry.o", "first.o", "second.o"], false, false);
    let options = Options::default();
    let proof = validate(&options, &inputs, &image).unwrap();
    assert_eq!((proof.sections, proof.fields), (2, 1));
    let swapped = link(dir, &["entry.o", "second.o", "first.o"], false, false);
    assert!(matches!(validate(&options, &inputs, &swapped), Err(Error::Contradiction(_))));
    assemble(dir, "plain.o", &provider.replace("@gnu_unique_object", "@tls_object"));
    let plain = link(dir, &["entry.o", "plain.o"], false, false);
    assert!(matches!(validate(&options, &inputs, &plain), Err(Error::Contradiction(_))));
    let weak = assemble(dir, "weak.o", ".section .tbss,\"awT\",@nobits\n.weak item\nitem: .zero 4\n");
    assert!(matches!(validate(&options, &[&entry, &weak, &first], &image), Err(Error::Unsupported(_))));
}
