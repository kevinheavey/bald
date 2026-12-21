#![cfg(not(windows))]

use bald_test_support_base::elf_core::{TestDir, elf_x86_64_host, run};
use bald_test_support_base::elf_tools::{read_at_va, sym_addr};
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_dynamic::driver::with_bald;
use bald_test_support_elf::elf_harness::bald_ld;
use bald_test_support_host_tools::skip_unless;

#[test]
fn ifunc_calls_do_not_fold_with_calls_to_their_resolver() {
    skip_unless!(elf_x86_64_host());
    for local in [false, true] {
        let mut t = TestDir::new();
        let source = format!(
            r#"
.section .text.f,"ax",@progbits
.globl f
f: jmp indirect
.section .text.g,"ax",@progbits
.globl g
g: jmp resolver
.section .text.h,"ax",@progbits
.globl h
h: jmp indirect
.data
.globl probes
probes: .quad f,g,h
.section .note.GNU-stack,"",@progbits
.section .text.resolve,"ax",@progbits
{}
.type indirect,@gnu_indirect_function
.type resolver,@function
indirect:
resolver:
 lea implementation(%rip),%rax
 ret
.section .text.implementation,"ax",@progbits
implementation:
 mov $42,%eax
 ret
.section .note.GNU-stack,"",@progbits
"#,
            if local { "" } else { ".globl resolver,indirect" }
        );
        let mut objects = vec!["functions.o"];
        if local {
            t.add_source("functions.s", &source);
        } else {
            // The wrappers' undefined NOTYPE references must also observe
            // the resolved definition's IFUNC type in another object.
            let (wrappers, definition) = source.split_once(".section .text.resolve").unwrap();
            t.add_source("functions.s", wrappers);
            t.add_source("definition.s", &format!(".section .text.resolve{definition}"));
            objects.push("definition.o");
        }
        for revision in [1, 2] {
            t.add_source(
                "main.c",
                &format!(
                    "#include <stdint.h>\nextern uintptr_t f(void),g(void),h(void);\n\
                 int revision={revision};\nint main(void){{return f()!=42 || g()==42 || h()!=42;}}\n"
                ),
            );
            for (tag, flags) in [("plain", "--icf=none"), ("folded", "--icf=all")] {
                if revision == 2 {
                    // Retain parsed/derived caches while requiring a full write.
                    std::fs::remove_file(t.path(tag)).unwrap();
                }
                with_bald("cc", &t)
                    .current_dir(t.dir.path())
                    .args(["-no-pie", "-o", tag, "main.o"])
                    .args(&objects)
                    .arg(format!("-Wl,{flags},--incremental,--stats"))
                    .env("BALD_CACHE", t.path(&format!("cache-{tag}")))
                    .checked_as("link IFUNC regression");
                let image = t.path(tag);
                assert_eq!(run(&image).status.code(), Some(0), "{tag}, local={local}");
                let pointers = read_at_va(&image, sym_addr(&image, "probes"), 24);
                assert_ne!(&pointers[..8], &pointers[8..16]);
                assert_eq!(pointers[..8] == pointers[16..24], tag == "folded");
            }
        }
    }
}

#[test]
fn got_slot_addends_are_not_offsets_into_the_pointee() {
    check_got("b: .quad 2", "lea a@GOTPCREL+8(%rip),%rax");
}

#[test]
fn got_slot_addresses_keep_aliases_distinct() {
    check_got(".set b,a", "lea a@GOTPCREL(%rip),%rax");
}

#[test]
fn indirect_tail_calls_to_folded_functions_still_fold() {
    let Some(mut t) = TestDir::x86_64_quiet() else { return };
    t.add_source(
        "tail.s",
        r#"
.text
.globl _start
_start:
 call f
 sub $42,%eax
 mov %eax,%edi
 mov $60,%eax
 syscall
.section .text.f,"ax",@progbits
.globl f
f: jmp *a@GOTPCREL(%rip)
.section .text.g,"ax",@progbits
.globl g
g: jmp *b@GOTPCREL(%rip)
.section .text.a,"ax",@progbits
.globl a
a: mov $42,%eax
 ret
.section .text.b,"ax",@progbits
.globl b
b: mov $42,%eax
 ret
.data
.globl probes
probes: .quad f,g
.section .note.GNU-stack,"",@progbits
"#,
    );
    let image = t.link_ok(&["--no-fork", "--icf=all"]);
    assert_eq!(run(&image).status.code(), Some(0));
    let pointers = read_at_va(&image, sym_addr(&image, "probes"), 16);
    assert_eq!(pointers[..8], pointers[8..]);
}

fn check_got(b: &str, f: &str) {
    skip_unless!(elf_x86_64_host());
    for local in [false, true] {
        let mut t = TestDir::new();
        let source = format!(
            r#"
.text
.globl _start
_start:
 lea a@GOTPCREL(%rip),%rsi
 lea c@GOTPCREL(%rip),%rdi
 call f
 mov %rax,%rbx
 call g
 cmp %rbx,%rax
 setne %dil
 movzbl %dil,%edi
 mov $60,%eax
 syscall
.section .text.f,"ax",@progbits
.globl f
f: {f}
 ret
.section .text.g,"ax",@progbits
.globl g
g: lea b@GOTPCREL(%rip),%rax
 ret
.section .text.h,"ax",@progbits
.globl h
h: {f}
 ret
.data
{}
a: .quad 1
{b}
c: .quad 3
.globl probes
probes: .quad f,g,h
.section .note.GNU-stack,"",@progbits
"#,
            if local { "" } else { ".globl a,c,b" }
        );
        for revision in [1, 2] {
            t.objects.clear();
            let object = t.add_source("got.s", &format!("{source}.quad {revision}\n"));
            for mode in ["none", "all"] {
                let image = t.path(mode);
                if revision == 2 {
                    std::fs::remove_file(&image).unwrap();
                }
                bald_ld()
                    .args(["--no-fork", "--threads=2", "--incremental", "--stats"])
                    .arg(format!("--icf={mode}"))
                    .input_output(&object, &image)
                    .env("BALD_CACHE", t.path(&format!("cache-{mode}")))
                    .checked_as("link GOT identity regression");
                assert_eq!(run(&image).status.code(), Some(1), "{mode}, local={local}");
                let address = sym_addr(&image, "probes");
                let values = read_at_va(&image, address, 24);
                assert_ne!(&values[..8], &values[8..16], "distinct slot users folded");
                assert_eq!(values[..8] == values[16..24], mode == "all", "true clones must still fold");
            }
        }
    }
}

#[test]
fn named_exception_tables_affect_gnu_folding_without_an_fde() {
    skip_unless!(elf_x86_64_host());
    let mut t = TestDir::new();
    // Only the GNU personality associates these tables by name alone.
    // No CIE here advertises an LSDA to exclude either function in LLD.
    let mut source = String::from(".text\n.globl _start\n_start: ret\n");
    for (name, value) in [("f", 1), ("g", 2)] {
        source.push_str(&format!(
            ".section .text.{name},\"ax\",@progbits\n.globl {name}\n{name}: mov $41, %eax\nret\n\
             .section .gcc_except_table.{name},\"a\",@progbits\n.long {value}\n"
        ));
    }
    source.push_str(".data\n.globl probes\nprobes: .quad f,g\n.section .note.GNU-stack,\"\",@progbits\n");
    let object = t.object("named.s", &source);
    for flavor in ["ld.bfd", "ld.lld"] {
        let image = t.path(flavor);
        bald_ld().args(["-flavor", flavor, "--icf=all", "-o"]).arg(&image).arg(&object).checked_output();
        let bytes = read_at_va(&image, sym_addr(&image, "probes"), 16);
        assert_eq!(bytes[..8] == bytes[8..], flavor == "ld.lld", "{flavor}");
    }
}

#[test]
fn rejected_unwind_targets_still_distinguish_their_callers() {
    skip_unless!(elf_x86_64_host());
    let mut t = TestDir::new();
    // In LLD mode an LSDA in the CIE augmentation excludes the function
    // from folding. Even identical code and unwind data must stay distinct.
    let mut source = String::from(
        ".text\n.globl _start\n_start: ret\n.section .gcc_except_table,\"a\",@progbits\n.Ltable: .long 0\n",
    );
    for name in ["first", "second"] {
        source.push_str(&format!(
            ".section .text.{name},\"ax\",@progbits\n.globl {name}\n{name}:\n\
             .cfi_startproc\n.cfi_personality 0x3, _start\n.cfi_lsda 0x3, .Ltable\n\
             mov $41, %eax\nret\n.cfi_endproc\n"
        ));
    }
    for (name, target) in [("f", "first"), ("g", "second"), ("twin", "first")] {
        source.push_str(&format!(".section .text.{name},\"ax\",@progbits\n.globl {name}\n{name}: jmp {target}\n"));
    }
    source.push_str(
        ".data\n.globl probes\nprobes: .quad first,second,f,g,twin\n.section .note.GNU-stack,\"\",@progbits\n",
    );
    let object = t.object("unwind.s", &source);
    let image = t.path("folded");
    bald_ld().args(["-flavor", "ld.lld", "--icf=all", "--threads=4", "-o"]).arg(&image).arg(object).checked_output();
    let bytes = read_at_va(&image, sym_addr(&image, "probes"), 40);
    let pointers: Vec<_> = bytes.as_chunks::<8>().0.iter().map(|b| u64::from_le_bytes(*b)).collect();
    assert_ne!(pointers[0], pointers[1]);
    assert_ne!(pointers[2], pointers[3]);
    assert_eq!(pointers[2], pointers[4]);
}
