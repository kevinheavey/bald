use crate::dylib_link_fixture::{ARCHES, DylibLinks};
use bald_test_support_macho::lld_pairs::Image;

const TAIL: &str = "--tail-merge-strings";

#[test]
fn suffixes_redirect_symbols_duplicates_and_relocations() {
    let Some(t) = DylibLinks::with_tools() else { return };
    for arch in ARCHES {
        let a = t.cc(arch, ".cstring\n.globl _short_name\n_short_name: .asciz \"ker\"\n.data\n.globl _ptr\n_ptr: .quad _short_name+1\n.subsections_via_symbols\n");
        let b = t.cc(arch, ".cstring\n.globl _long_name, _alias\n_long_name: .asciz \"linker\"\n_alias: .asciz \"ker\"\n.subsections_via_symbols\n");
        for (flags, merged) in [
            (vec![TAIL], true),
            (vec!["--no-tail-merge-strings", TAIL, "-dead_strip"], true),
            (vec![TAIL, "--no-tail-merge-strings"], false),
            (vec![TAIL, "--no-deduplicate-strings"], false),
            (vec![], false),
        ] {
            let image = Image::read(&t.link(arch, &[&a, &b], &flags, false, false));
            let short = image.value("_short_name");
            assert_eq!(short == image.value("_long_name") + 3, merged, "{arch} {flags:?}");
            assert_eq!(image.u64(image.value("_ptr")), short + 1);
            assert_eq!(image.bytes(short, 4), b"ker\0");
            if merged {
                assert_eq!(short, image.value("_alias"));
                assert_eq!(image.section("__TEXT", "__cstring").unwrap().size, 7);
            }
        }
    }
}

#[test]
fn suffixes_respect_alignment_and_section_separation() {
    let Some(t) = DylibLinks::with_tools() else { return };
    for arch in ARCHES {
        let a = t.cc(arch, ".cstring\n.globl _base\n_base: .asciz \"linker\"\n.subsections_via_symbols\n");
        let b =
            t.cc(arch, ".cstring\n.p2align 2\n.globl _aligned\n_aligned: .asciz \"ker\"\n.subsections_via_symbols\n");
        let image = Image::read(&t.link(arch, &[&a, &b], &[TAIL], false, false));
        assert_eq!(image.value("_aligned") % 4, 0);
        assert_ne!(image.value("_aligned"), image.value("_base") + 3);
        let c = t.cc(arch, ".section __TEXT,__extra,cstring_literals\n.globl _other\n_other: .asciz \"ker\"\n.subsections_via_symbols\n");
        for separate in [false, true] {
            let mut flags = vec![TAIL];
            if separate {
                flags.push("--separate-cstring-literal-sections");
            }
            let image = Image::read(&t.link(arch, &[&a, &c], &flags, false, false));
            assert_eq!(image.value("_other") != image.value("_base") + 3, separate);
        }
    }
}
