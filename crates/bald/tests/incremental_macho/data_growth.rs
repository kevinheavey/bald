#![cfg(unix)]
use bald_test_support_macho::image::{read_at_vmaddr, symbol_table};
use bald_test_support_macho::macho::{Md, have_tools};

#[test]
fn plain_data_growth_and_shrink_preserve_addresses_and_clear_old_tails() {
    bald_test_support_host_tools::skip_unless!(have_tools());
    for archive in [false, true] {
        for size in [4 << 20, 17 << 20] {
            let t = Md::new();
            std::fs::create_dir(t.path("fresh")).unwrap();
            let stage = |length, value| {
                let object = t.cc_for(
                    "arm64-apple-macos11",
                    "data.s",
                    &format!(".data\n.globl _payload\n_payload: .fill {length},1,{value}\n.subsections_via_symbols\n"),
                );
                crate::stage_input(&t, object, archive, "data.a")
            };
            let link = |input: &std::path::Path, cold: bool| {
                let mut command = bald_test_support_macho::macho::link_command();
                if archive {
                    command.arg("-all_load");
                }
                command
                    .args(bald_test_support_incremental::SERIAL_INCREMENTAL)
                    .args(bald_test_support_incremental::dylib_args("arm64", "11", "/data-growth"))
                    .arg(input);
                crate::link_edit(&t, &mut command, cold)
            };
            let address = |bytes: &[u8]| symbol_table(bytes).iter().find(|s| s.name == "_payload").unwrap().n_value;
            let input = stage(size, 1);
            link(&input, false);
            let original = bald_test_support_incremental::read_output(t.path("out")).unwrap();
            let original_address = address(&original);
            let mut previous = size;
            for (length, value) in [(size + 16, 2), (size / 2, 3), (size / 2 + 32, 4)] {
                let input = stage(length, value);
                let log = link(&input, false);
                if !cfg!(target_os = "macos") && length > 16 << 20 {
                    // The measured large-data patch exception is Darwin-only.
                    // Other hosts must fall back to the same bytes as a cold link.
                    assert!(!log.contains("patch-link:"), "{log}");
                    link(&input, true);
                    assert!(
                        bald_test_support_incremental::read_output(t.path("out")).unwrap()
                            == bald_test_support_incremental::read_output(t.path("fresh/out")).unwrap()
                    );
                    continue;
                }
                assert!(log.contains("patch-link:"), "{log}");
                let patched = bald_test_support_incremental::read_output(t.path("out")).unwrap();
                assert_eq!(address(&patched), original_address);
                assert_eq!(read_at_vmaddr(&patched, original_address, length).unwrap(), vec![value; length]);
                if length < previous {
                    assert_eq!(
                        read_at_vmaddr(&patched, original_address + length as u64, previous - length).unwrap(),
                        vec![0; previous - length]
                    );
                }
                link(&input, true);
                let cold = bald_test_support_incremental::read_output(t.path("fresh/out")).unwrap();
                assert_eq!(
                    read_at_vmaddr(&patched, original_address, length),
                    read_at_vmaddr(&cold, address(&cold), length)
                );
                assert!(link(&input, false).contains("null-link:"));
                // Restoring an executed/deleted output must use the last patch's
                // UUID and state, including its cleared data tail.
                std::fs::remove_file(t.path("out")).unwrap();
                assert!(link(&input, false).contains("null-link:"));
                assert!(patched == bald_test_support_incremental::read_output(t.path("out")).unwrap());
                previous = length;
            }
        }
    }
}
