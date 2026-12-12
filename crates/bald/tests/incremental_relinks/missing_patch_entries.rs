use bald_test_support_drivers::CheckedCommand;
use bald_test_support_incremental::linked_output;

#[test]
fn local_only_inputs_keep_null_reuse_and_rebuild_resized_bodies() {
    for bytes in [64, 8 << 20] {
        let temp = tempfile::tempdir().unwrap();
        let dir = temp.path();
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
            // No parse/patch record is retained for this local-only input, but
            // its known digest must still permit a same-content timestamp repair.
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
