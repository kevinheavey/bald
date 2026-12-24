//! A LOAD without file bytes can take its file offset from another LOAD.
//! ELF still requires that offset to agree with the address modulo `p_align`.

use bald_test_support_base::elf_core::elf_x86_64_host;
use bald_test_support_host_tools::asm_links::AsmLinks;
use bald_test_support_host_tools::elf_image::Image;

const PT_LOAD: u32 = 1;

#[test]
fn an_empty_load_keeps_its_offset_congruent_above_the_image_base() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host(), "skipping: needs an x86-64 Linux ELF host");
    let t = AsmLinks::new();
    for exponent in [12, 14, 21, 22, 23] {
        let object = t.obj(
            "wide",
            &format!(
                ".text\n.globl _start\n_start: movb wide(%rip),%dil\nmov $60,%eax\nsyscall\n\
                 .section .rodata\n.byte 1\n.data\n.bss\n.p2align {exponent}\nwide: .zero 24\n"
            ),
        );
        t.link_ok(&t.bald("ld.bfd"), &[&object]);
        let image = Image::read(&t.path("out"));
        let loads: Vec<_> = image.segments.iter().filter(|s| s.kind == PT_LOAD).collect();
        assert!(loads.iter().any(|s| s.filesz == 0 && s.memsz != 0), "{loads:?}");
        for load in &loads {
            assert_eq!(load.offset % load.align, load.vaddr % load.align, "2^{exponent}: {load:?}");
        }
        assert!(std::process::Command::new(t.path("out")).status().unwrap().success(), "2^{exponent}");
    }
}

/// GNU ld drops the empty section, and writes an offset for the other one that does not agree with its address.
/// llvm-objcopy refuses a LOAD that starts past the end of the file.
#[test]
fn an_empty_load_stays_inside_the_file_when_a_later_section_is_wide() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host(), "skipping: needs an x86-64 Linux ELF host");
    let t = AsmLinks::new();
    for (space, last) in [(64, 0), (0xd900, 0), (0xd900, 1)] {
        for exponent in [16, 21] {
            let object = t.obj(
                "later",
                &format!(
                    ".text\n.globl _start\n_start: mov $wide,%edi\nand ${mask},%edi\nmov $60,%eax\nsyscall\n\
                     .bss\n.p2align 5\n.zero {space}\n\
                     .section zbss,\"aw\",@nobits\n.p2align {exponent}\nwide: .zero {last}\n",
                    mask = (1 << exponent) - 1
                ),
            );
            t.link_ok(&t.bald("ld.bfd"), &["-s", &object]);
            let size = std::fs::metadata(t.path("out")).unwrap().len();
            let image = Image::read(&t.path("out"));
            for load in image.segments.iter().filter(|s| s.kind == PT_LOAD) {
                assert!(load.offset + load.filesz <= size, "{space} {last} 2^{exponent}: {load:?} in {size}");
                assert_eq!(load.offset % load.align, load.vaddr % load.align, "{load:?}");
            }
            assert!(std::process::Command::new(t.path("out")).status().unwrap().success(), "2^{exponent}");
        }
    }
}

/// GNU ld writes the place of the section, and llvm-objcopy refuses its output.
#[test]
fn the_segment_of_a_numa_node_without_file_bytes_stays_inside_the_file() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host(), "skipping: needs an x86-64 Linux ELF host");
    const PT_GNU_MBIND_LO: u32 = 0x6474_e555;
    let t = AsmLinks::new();
    let object = t.obj(
        "node",
        ".text\n.globl _start\n_start: mov $60,%eax\nxor %edi,%edi\nsyscall\n\
         .section .node,\"0x1000003\",@nobits\n.zero 64\n",
    );
    t.link_ok(&t.bald("ld.bfd"), &["-s", &object]);
    let size = std::fs::metadata(t.path("out")).unwrap().len();
    let image = Image::read(&t.path("out"));
    let node = image.segments.iter().find(|s| s.kind == PT_GNU_MBIND_LO).unwrap();
    assert_eq!((node.filesz, node.memsz), (0, 64));
    assert!(node.offset <= size, "{node:?} in {size}");
    assert!(std::process::Command::new(t.path("out")).status().unwrap().success());
}

/// GNU ld leaves such a RELRO segment out, and llvm-strip refuses one that starts past the end of the file.
#[test]
fn a_relro_segment_without_file_bytes_stays_inside_the_file() {
    bald_test_support_host_tools::skip_unless!(elf_x86_64_host(), "skipping: needs an x86-64 Linux ELF host");
    const PT_GNU_RELRO: u32 = 0x6474_e552;
    let t = AsmLinks::new();
    let object = t.obj(
        "protected",
        ".text\n.globl _start\n_start: mov $60,%eax\nxor %edi,%edi\nsyscall\n\
         .section .data.rel.ro.x,\"aw\",@nobits\n.zero 64\n.bss\n.zero 100\n",
    );
    for driver in ["ld.bfd", "ld.lld"] {
        t.link_ok(&t.bald(driver), &["-s", "-z", "relro", &object]);
        let size = std::fs::metadata(t.path("out")).unwrap().len();
        let image = Image::read(&t.path("out"));
        let relro = image.segments.iter().find(|s| s.kind == PT_GNU_RELRO).unwrap();
        assert_eq!(relro.filesz, 0, "{driver}");
        assert!(relro.offset <= size, "{driver}: {relro:?} in {size}");
        assert!(std::process::Command::new(t.path("out")).status().unwrap().success(), "{driver}");
    }
}
