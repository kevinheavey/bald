use bald_test_support_drivers::CheckedCommand;
use bald_test_support_incremental::linked_output;

#[test]
fn local_only_inputs_keep_null_reuse_and_rebuild_resized_bodies() {
    for bytes in [64, 8 << 20] {
        let dir = &bald_test_support_drivers::scratch_dir();
        bald_test_support_incremental::x86_64_asm(dir, "entry", ".text\n.globl entry\nentry: ret\n");
        for (name, length, value) in [("base", bytes, 3), ("grown", bytes + 16, 5)] {
            bald_test_support_incremental::x86_64_asm(
                dir,
                name,
                &format!(".data\n.local payload\npayload:\n.fill {length},1,{value}\n"),
            );
        }
        let link = |cold: bool| {
            let output = crate::support::entry_command(dir, cold).args(["input.o", "-o", "out"]).checked_output();
            String::from_utf8(output.stderr).unwrap()
        };
        std::fs::copy(dir.join("base.o"), dir.join("input.o")).unwrap();
        std::thread::sleep(std::time::Duration::from_millis(50));
        link(false);
        if bytes == 64 {
            // Even without incremental recording the digest of this local-only
            // input must permit a same-content timestamp repair.
            std::fs::copy(dir.join("base.o"), dir.join("input.o")).unwrap();
            let log = link(false);
            assert!(log.contains("null-link"), "{log}");
        }
        std::fs::copy(dir.join("grown.o"), dir.join("input.o")).unwrap();
        let log = link(false);
        assert!(log.contains("fast relink declined"), "{log}");
        let incremental = linked_output(dir);
        link(true);
        assert_eq!(incremental, linked_output(dir));
    }
}

#[test]
fn same_size_edits_in_a_local_only_object_patch_and_recheck_its_symbols() {
    use bald_test_support_incremental::{fixture, fresh_equal, link, null_link, x86_64_asm};

    for local in ["", ".local payload\npayload: .quad payload\n"] {
        let temp = fixture();
        let dir = temp.path();
        x86_64_asm(dir, "entry", ".text\n.globl entry\nentry: ret\n");
        let args = [
            "--incremental",
            "--stats",
            "--no-fork",
            "--threads=4",
            "--build-id=sha1",
            "-e",
            "entry",
            "entry.o",
            "input.o",
        ];
        let stage = |label: &str, value: u8| {
            x86_64_asm(dir, "input", &format!(".data\n{label}.fill 64,1,{value}\n"));
        };

        stage(local, 3);
        link(dir, &args, false);
        let original = linked_output(dir);
        null_link(dir, &args);
        stage(local, 5);
        let log = link(dir, &args, false);
        assert!(log.contains("patch-link:"), "{log}");
        assert_ne!(original, linked_output(dir));
        fresh_equal(dir, &args);
        null_link(dir, &args);

        // A newly visible definition changes the symbol table even when
        // all the data and the local relocation have stayed the same.
        stage(&format!(".global exported\nexported:\n{local}"), 5);
        let log = link(dir, &args, false);
        assert!(!log.contains("null-link:") && !log.contains("patch-link:"), "{log}");
        fresh_equal(dir, &args);
    }
}
