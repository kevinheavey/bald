//! A section with SHF_LINK_ORDER leaves the link with the section that it
//! follows if that one's COMDAT group loses. GNU ld and LLD still count the
//! definitions in it: another one of the name is a duplicate, the linker
//! does not define a name of its own, and even a weak use fails. LLD also
//! refuses the section itself unless it collects garbage, so the links that
//! it should make have --gc-sections.

use bald_test_support_base::elf_core::elf_x86_64_host;
use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::gnu_ld;
use bald_test_support_lld::{Flavor, reference_lld_path};

const GROUP: &str = ".section .text.g,\"axG\",@progbits,g,comdat\n.weak g\ng: ret\n";

#[test]
fn a_definition_in_a_dropped_follower_counts() {
    bald_test_support_host_tools::skip_unless!(
        elf_x86_64_host() && gnu_ld().is_file(),
        "skipping: needs an x86-64 Linux ELF host and GNU ld"
    );
    let t = AsmLinks::new();
    let kept = |name: &str, text: &str| t.obj(name, &format!("{GROUP}.text\n.globl _start\n_start: call g\n{text}"));
    let follower = |name: &str, binding: &str, symbol: &str| {
        let section = ".section meta,\"ao\",@progbits,.text.g";
        t.obj(name, &format!("{GROUP}{section}\n.{binding} {symbol}\n{symbol}: .quad 0\n"))
    };
    let defines = kept("defines", ".globl f\nf: ret\n");
    let plain = kept("plain", "");
    let uses = kept("uses", "lea etext(%rip), %rax\n");
    let weakly = kept("weakly", ".weak f, etext, h\nlea f(%rip), %rax\nlea etext(%rip), %rax\nlea h(%rip), %rax\n");
    // A group can lose a definition that the copy in its place does not have.
    let member = t.obj("member", &format!("{GROUP}.globl h\nh: ret\n"));
    let dead = kept("dead", ".section .text.dead,\"ax\"\nlea etext(%rip), %rax\n");
    let strong = follower("strong", "globl", "f");
    let again = follower("again", "globl", "f");
    let weak = follower("weak", "weak", "f");
    // The follower can also be in a group of its own, which stays.
    let section = ".section meta,\"aoG\",@progbits,.text.g,k,comdat";
    let grouped = t.obj("grouped", &format!("{GROUP}{section}\n.globl f\nf: .quad 0\n"));
    // LLD names only the object in its error.
    let own = follower("etext", "globl", "etext");
    let reference = reference_lld_path(Flavor::LdLld);
    for linker in [gnu_ld(), t.bald("ld.bfd"), reference, t.bald("ld.lld")] {
        t.link_fails(&linker, &[&defines, &strong], "f");
        t.link_fails(&linker, &[&strong, &defines], "f");
        t.link_fails(&linker, &[&plain, &strong, &again], "f");
        t.link_fails(&linker, &[&defines, &grouped], "f");
        t.link_fails(&linker, &[&grouped, &defines], "f");
        t.link_fails(&linker, &[&uses, &own], "etext");
        for lost in [&strong, &own, &member] {
            t.link_fails(&linker, &[&weakly, lost], "");
            t.link_fails(&linker, &[&plain, lost, &weakly], "");
        }
        t.link_ok(&linker, &[&weakly]);
        t.link_ok(&linker, &["--gc-sections", &plain, &strong]);
        t.link_ok(&linker, &["--gc-sections", &plain, &grouped]);
        t.link_ok(&linker, &["--gc-sections", &defines, &weak]);
        t.link_ok(&linker, &["--gc-sections", "-z", "muldefs", &defines, &strong]);
        t.link_ok(&linker, &["--gc-sections", &dead, &own]);
    }
}

/// The error names the file and the section that the link dropped. A use that
/// only debug information has is as fine as for any undefined name.
#[test]
fn a_use_of_a_dropped_definition_names_its_section() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host(), "skipping: needs an x86-64 Linux ELF host");
    let t = AsmLinks::new();
    let kept = |name: &str, text: &str| t.obj(name, &format!("{GROUP}.text\n.globl _start\n_start: call g\n{text}"));
    let uses = kept("uses", "lea h(%rip), %rax\n");
    let debug = kept("debug", ".section .debug_info,\"\",@progbits\n.quad h\n");
    let unwinds = kept("unwinds", "");
    let member = t.obj("member", &format!("{GROUP}.globl h\nh: ret\n"));
    let cfi = ".globl h\nh: .cfi_startproc\nret\n.cfi_endproc\n";
    let described = t.obj("described", &format!("{GROUP}{cfi}"));
    let follower = t.obj("follower", &format!("{GROUP}.section meta,\"ao\",@progbits,.text.g\n.globl h\nh: .quad 0\n"));
    for linker in [t.bald("ld.bfd"), t.bald("ld.lld")] {
        t.link_fails(&linker, &[&uses, &member], "defined in discarded section `.text.g' of");
        t.link_fails(&linker, &[&uses, &follower], "defined in discarded section `meta' of");
        t.link_ok(&linker, &[&unwinds, &described]);
    }
    t.link_ok(&t.bald("ld.lld"), &[&debug, &member]);
    t.link_fails(&t.bald("ld.bfd"), &[&debug, &member], "h");
}
