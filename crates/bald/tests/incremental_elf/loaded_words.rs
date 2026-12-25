//! The words that the loader writes, in objects that a patch lays out again.
#![cfg(not(windows))]

use bald_test_support_incremental::{INCREMENTAL_STATS, clang_object, fixture, link, linked_output};

/// The bytes of `.data`, whose places an edit of the code leaves alone.
fn data(image: &[u8]) -> Vec<u8> {
    let view = bald_elf64_view::Elf64View::parse(image).unwrap();
    let mut sections = (0..view.section_count()).filter_map(|i| view.section(i));
    let section = sections.find(|&section| view.section_name(section) == Some(b".data")).unwrap();
    image[section.file_range(image.len()).unwrap()].to_vec()
}

/// GNU ld leaves a symbolic word of x86-64 at zero, and either linker's RISC-V output has no addends in place. LLD
/// leaves the addend elsewhere, and in RISC-V's too if asked. Either leaves zero if asked for no addends.
#[test]
fn a_patch_leaves_the_words_of_a_full_link() {
    let source = |size: usize| {
        format!(
            "extern int away[]; int here[4] = {{1, 2, 3}};\n\
             int *imported = away + 4, *own = here + 1; static int hidden[2] = {{5}}; int *relative = hidden + 1;\n\
             int code(int x) {{ {} return *imported + *own + *relative + x; }}",
            "x = x * 5 + here[x & 3];".repeat(size)
        )
    };
    for target in ["x86_64-linux-gnu", "aarch64-linux-gnu", "riscv64-linux-gnu"] {
        let options = [None, Some("--apply-dynamic-relocs"), Some("--no-apply-dynamic-relocs")];
        for (flavor, option) in
            ["ld.bfd", "ld.lld"].into_iter().flat_map(|flavor| options.map(|option| (flavor, option)))
        {
            let directory = fixture();
            let dir = directory.path();
            let flags = ["-target", target, "-O1", "-fPIC", "-ffunction-sections", "-fno-inline"];
            let args =
                [&["-flavor", flavor][..], &INCREMENTAL_STATS, &["-shared", "--eh-frame-hdr", "code.o"]].concat();
            let args: Vec<_> = args.into_iter().chain(option).collect();
            for size in [1, 60] {
                clang_object(dir, "code", "c", source(size), &flags);
                let log = link(dir, &args, false);
                assert!(size == 1 || log.contains("replace-link:"), "{target} {flavor}: {log}");
            }
            let patched = data(&linked_output(dir));
            link(dir, &args, true);
            let fresh = data(&bald_test_support_incremental::read_output(dir.join("scratch/out")).unwrap());
            assert_eq!(patched, fresh, "{target} {flavor} {option:?}");
        }
    }
}
