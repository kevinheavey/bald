//! GNU ld's default script takes `_end`, `_edata` and `__bss_start` from the
//! inputs, so a use of one does not keep the section that an input defined it
//! in. LLD keeps the input's definition, and with it the section.

use bald_test_support_elf::elf_harness::x86_64_host;
use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::elf_image::Image;
use bald_test_support_host_tools::skip_unless;
use bald_test_support_lld::{Flavor, reference_lld_path};

fn data(t: &AsmLinks, image: &str) -> Vec<Vec<u8>> {
    let elf = Image::read(&t.path(image));
    elf.sections
        .iter()
        .filter(|section| section.name == ".data")
        .map(|section| elf.contents(section).to_vec())
        .collect()
}

#[test]
fn an_input_bound_keeps_its_section_only_for_lld() {
    // It runs the reference GNU ld and the programs it links.
    skip_unless!(x86_64_host());
    let t = AsmLinks::new();
    let gnu = bald_test_support_host_tools::gnu_ld();
    let lld = reference_lld_path(Flavor::LdLld);
    for name in ["_end", "_edata", "__bss_start"] {
        let object = t.obj(
            name,
            &format!(
                ".section .text._start,\"ax\",@progbits\n.globl _start\n_start: lea {name}(%rip),%rdi\n\
                 xor %edi,%edi\nmov $60,%eax\nsyscall\n\
                 .section .data.mine,\"aw\",@progbits\n.globl {name}\n{name}: .quad 0x1122334455667788\n"
            ),
        );
        // An unrelated --defsym makes Bald mark the sections after it binds the names.
        for extra in [&[][..], &["--defsym", "unrelated=1"]] {
            let args = [&["-static", "--gc-sections"], extra, &[object.as_str()]].concat();
            for (flavor, reference, sections) in [("ld.bfd", &gnu, 0), ("ld.lld", &lld, 1)] {
                t.link_to_ok(reference, "reference", &args, false);
                t.link_to_ok(&t.bald(flavor), "out", &args, false);
                assert_eq!(data(&t, "reference").len(), sections, "{flavor} {args:?}");
                assert_eq!(data(&t, "out"), data(&t, "reference"), "{flavor} {args:?}");
                assert_eq!(t.exit_code("out"), Some(0), "{flavor} {args:?}");
            }
        }
    }
}
