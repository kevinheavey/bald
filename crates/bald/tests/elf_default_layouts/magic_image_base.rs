#![cfg(target_os = "linux")]
//! GNU ld starts an -N or -n image at the target's usual base, whatever the
//! maximum page size. Bald as ld.bfd moved it up to that size, where the
//! kernel cannot map a program linked with a very large one.
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_host_tools::elf_image::Image;

#[test]
fn magic_images_keep_the_default_base_with_a_large_page_size() {
    for (magic, page) in [("-N", "0x4000000000000000"), ("-N", "0x1000000"), ("-n", "0x1000000")] {
        let Some(mut t) = TestDir::x86_64() else { return };
        t.add_source(
            "a.s",
            ".text\n.globl _start\n_start: xor %edi, %edi\n mov $60, %eax\n syscall\n\
             .data\nd: .quad d\n.section .note.GNU-stack,\"\",@progbits\n",
        );
        let page = format!("max-page-size={page}");
        let out = t.link_ok(&["-flavor", "ld.bfd", "-static", magic, "-z", &page]);
        let image = Image::read(&out);
        let text = image.sections.iter().find(|s| s.name == ".text").unwrap();
        assert_eq!(text.addr, 0x4000b0, "{magic} {page}: as GNU ld 2.42");
        assert!(std::process::Command::new(&out).status().unwrap().success(), "{magic} {page}");
    }
}
