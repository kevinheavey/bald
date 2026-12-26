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

/// The writable slot table separates protected data from ordinary data even
/// after GNU note placement. The two calls share one table in both modes.
#[test]
fn one_got_plt_at_the_relro_boundary() {
    let Some(mut lib) = TestDir::x86_64() else { return };
    lib.add_source("library.s", ".globl one,two\n.text\none: ret\ntwo: ret\n");
    let library = lib.link_ok(&["-flavor", "ld.bfd", "-shared"]);
    let mut t = TestDir::x86_64().unwrap();
    t.add_source("first.s", ".globl _start\n.text\n_start: call one@plt\n.data\n.quad 7\n");
    t.add_source(
        "second.s",
        ".text\ncall two@plt\n.section .data.rel.ro,\"aw\"\n.quad 9\n\
         .section .note.order,\"a\",@note\n.balign 4\n.long 4,4,1\n.asciz \"ord\"\n.long 1\n",
    );
    for binding in ["lazy", "now"] {
        let out = t.link_ok(&["-flavor", "ld.bfd", "-pie", "-z", "relro", "-z", binding, library.to_str().unwrap()]);
        let sections = readelf_stdout(&["-SW"], &out);
        let range = |name: &str| {
            let mut lines = sections.lines().filter(|l| l.split_whitespace().any(|w| w == name));
            let row = lines.next().unwrap_or_else(|| panic!("missing {name}\n{sections}"));
            assert!(lines.next().is_none(), "duplicate {name}\n{sections}");
            let fields: Vec<_> = row.split_whitespace().skip_while(|w| *w != name).collect();
            let start = crate::support::hex(fields[2]);
            (start, start + crate::support::hex(fields[4]), fields[6])
        };
        let (start, end, flags) = range(".got.plt");
        assert_eq!(flags, "WA");
        assert_eq!(end - start, 24 + 2 * 8);
        assert_eq!(range(".plt").2, "AX");
        assert_eq!(range(".note.order").2, "A");
        let headers = readelf_stdout(&["-lW"], &out);
        let relro = headers.lines().find(|l| l.trim_start().starts_with("GNU_RELRO")).unwrap();
        let words: Vec<_> = relro.split_whitespace().collect();
        let low = crate::support::hex(words[2]);
        let high = low + crate::support::hex(words[5]);
        let data = range(".data.rel.ro");
        assert!(low <= data.0 && data.1 <= start && start < high, "{sections}\n{headers}");
        assert!(end <= range(".data").0 && high <= range(".data").0, "{sections}\n{headers}");
        if binding == "lazy" {
            assert_eq!(high, start + 24);
            assert!(high < end);
        } else {
            assert!(end <= high);
        }
    }
}
