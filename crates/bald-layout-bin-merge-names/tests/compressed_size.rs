#![cfg(target_os = "linux")]
use bald_input_parse::parse_object;
use bald_input_storage::LinkStorage;
use bald_input_types::{FileRef, InputSectionId};
use bald_layout_bin_merge_core::MergeInputId;
use bald_layout_bin_merge_names::merge_names;
use bald_layout_bin_names::OrphanNaming;
use std::{fs, process::Command};

/// The counts choose the hash tables and check the limits of the merge, so
/// they need the bytes that are merged and not the compressed ones.
#[test]
fn a_compressed_section_counts_with_its_decompressed_size() {
    let temp = tempfile::tempdir().unwrap();
    let source = temp.path().join("strings.s");
    let string = "a string that compresses well ".repeat(200);
    fs::write(&source, format!(".section .debug_str,\"MS\",@progbits,1\n.asciz \"{string}\"\n")).unwrap();
    for compression in ["none", "zlib"] {
        let object = temp.path().join(format!("{compression}.o"));
        let output = Command::new("as")
            .args(["--64", &format!("--compress-debug-sections={compression}"), "-o"])
            .args([&object, &source])
            .output()
            .unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        let bytes = fs::read(object).unwrap();
        let storage = LinkStorage::new();
        bald_test_support_par::par(|par| {
            let file: FileRef<'_> = &*parse_object(par, &storage, "strings.o", &bytes).unwrap();
            let section = file.sections.iter().position(|header| file.section_name(header) == b".debug_str").unwrap();
            let stored = file.sections[section].sh_size;
            assert_eq!(stored < string.len() as u64, compression == "zlib");
            let inputs = [InputSectionId::from_usize_unchecked(0, section)];
            let representatives = [MergeInputId::from_usize_unchecked(0)];
            let names = merge_names(
                par,
                &storage,
                &[file],
                &inputs,
                OrphanNaming::of(false, None, false),
                &representatives,
                &[1],
            )
            .unwrap();
            assert_eq!(names.representative_bytes, string.len() as u64 + 1, "{compression}");
        });
    }
}
