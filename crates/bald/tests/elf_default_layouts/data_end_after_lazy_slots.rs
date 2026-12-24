#![cfg(target_os = "linux")]
//! Without other data, the slots of a lazy GOT end the data. Only their header is in the RELRO range.
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_base::elf_tools::{readelf_stdout, sym_addr};

#[test]
fn lazy_slots_lie_before_the_end_of_the_data() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let note = ".section .note.GNU-stack,\"\",@progbits\n";
    t.add_source("library.s", &format!(".globl one,two\n.text\none: ret\ntwo: ret\n{note}"));
    let library = t.link_ok(&["-flavor", "ld.bfd", "-shared"]);
    let mut t = TestDir::x86_64().unwrap();
    let source = ".globl _start\n.hidden _end,_edata,__bss_start\n.text\n_start: call one@plt; call two@plt\n\
        lea _end(%rip),%rax; lea _edata(%rip),%rax; lea __bss_start(%rip),%rax\n";
    t.add_source("a.s", &format!("{source}{note}"));
    for (kind, binding) in [("-pie", "lazy"), ("-no-pie", "lazy"), ("-shared", "lazy"), ("-pie", "now")] {
        let out = t.link_ok(&["-flavor", "ld.bfd", kind, "-z", binding, library.to_str().unwrap()]);
        let sections = readelf_stdout(&["-SW"], &out);
        let row = sections.lines().find(|line| line.contains(" .got.plt ")).unwrap_or_else(|| panic!("{sections}"));
        let words: Vec<_> = row.split_whitespace().skip_while(|word| *word != "PROGBITS").collect();
        let number = |word: &str| u64::from_str_radix(word, 16).unwrap();
        let slots = number(words[1]) + number(words[3]);
        for name in ["_edata", "__bss_start", "_end"] {
            assert!(sym_addr(&out, name) >= slots, "{kind} {binding}: {name} before {slots:x}\n{sections}");
        }
    }
}
