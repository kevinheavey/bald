use bald_elf_types::{SHT_FINI_ARRAY, SHT_INIT_ARRAY, SHT_PROGBITS};
use bald_layout_bin_names::{FoldedSection, is_crt_list_file, output_name_from};

#[test]
fn gnu_crt_exclusions_match_the_default_script_globs() {
    for name in ["crtbegin.o", "clang_rt.crtbegin.o", "/x/crtendS.o", "lib.a(crtbeginT.o)"] {
        assert!(is_crt_list_file(name), "{name}");
        assert_eq!(output_name_from(name, b".ctors"), b".ctors");
    }
    for name in ["crtbegin_x.o", "crtbegin-x86_64.o", "crtendfoo.o", "crtbegin", "other.o"] {
        assert!(!is_crt_list_file(name), "{name}");
        assert_eq!(output_name_from(name, b".ctors"), b".init_array");
    }
}

#[test]
fn lld_crt_boundaries_follow_basename_and_exact_suffix_rule() {
    use bald_layout_default_names::lld_crt_rank;
    for path in ["crtbegin.o", "crtbeginS.o", "lib.a(crtbeginT.o)", "/x/clang_rt.crtbegin-x86_64.o"] {
        assert_eq!(lld_crt_rank(path), 0, "{path}");
    }
    for path in ["crtend.o", "crtendS.o", "clang_rt.crtend-anything.o"] {
        assert_eq!(lld_crt_rank(path), 2, "{path}");
    }
    for path in ["crtbeginXY.o", "crtbegin_foo.o", "crtend_foo.o", "clang_rt.crtbegin", "xcrtbegin.o"] {
        assert_eq!(lld_crt_rank(path), 1, "{path}");
    }
}

#[test]
fn folded_lists_keep_the_output_name_and_array_type_together() {
    for (output, legacy, array) in
        [(b".init_array", b".ctors", SHT_INIT_ARRAY), (b".fini_array", b".dtors", SHT_FINI_ARRAY)]
    {
        for (suffix, expected) in [(b"".as_slice(), array), (b".100", array), (b"extra", SHT_PROGBITS)] {
            let input = [legacy.as_slice(), suffix].concat();
            let folded = FoldedSection::classify(output, || &input, SHT_PROGBITS, true);
            assert_eq!(folded.parts(), (output.as_slice(), expected));
        }
    }
}

#[test]
fn unrelated_sections_do_not_read_the_input_name() {
    for (output, ty, fold) in [
        (b".text".as_slice(), SHT_PROGBITS, true),
        (b".init_array", SHT_INIT_ARRAY, true),
        (b".fini_array", SHT_PROGBITS, false),
    ] {
        let folded = FoldedSection::classify(output, || panic!("unexpected name lookup"), ty, fold);
        assert_eq!(folded.parts(), (output, ty));
    }
}
