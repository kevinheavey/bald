#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
use bald_test_support_incremental::x86_64_asm;

#[test]
fn balanced_ordering_rebuilds_changed_bytes_but_keeps_null_proofs() {
    for (incremental, threads) in [(false, 1), (true, 1), (false, 4), (true, 4)] {
        let dir = &bald_test_support_drivers::scratch_dir();
        x86_64_asm(
            dir,
            "entry",
            ".text\n.globl entry\nentry: movzbl value(%rip),%edi\nmov $60,%eax\nsyscall\n.section .note.GNU-stack,\"\",@progbits\n",
        );
        let inputs = crate::support::batch_inputs(
            dir,
            &[("base", "entry", 81920, 1), ("body", "entry", 81920, 2), ("resize", "entry", 81936, 3)],
        );
        let stage = |variant: &str| crate::support::stage_batch(dir, &inputs, variant);
        let link = |cold| {
            let mut command = crate::support::relink_mode(dir, cold, incremental);
            command.arg(format!("--threads={threads}"));
            command.args(["--no-fork", "--stats", "--build-id=none", "--bp-compression-sort=data"]);
            crate::support::link_entry(&mut command, &inputs, if cold { "fresh" } else { "out" })
        };
        let fresh_equal = |exit| crate::support::check_batch(dir, &link, exit);
        stage("base");
        link(false);
        assert!(link(false).contains("null-link"));
        stage("base"); // Every identity changes, but the content is identical.
        assert!(link(false).contains("null-link"));
        fresh_equal(1);
        stage("body");
        let changed = link(false);
        assert!(changed.contains("changed input bytes affect section ordering"), "{changed}");
        assert!(!changed.contains("patch-link"), "{changed}");
        fresh_equal(2);
        assert!(link(false).contains("null-link"));
        // A few changed inputs amid timestamp repairs must still rebuild.
        stage("body");
        crate::support::stage_batch(dir, &inputs[..8], "base");
        assert!(!link(false).contains("patch-link"));
        fresh_equal(1);
        assert!(link(false).contains("null-link"));
        stage("resize");
        assert!(!link(false).contains("patch-link"));
        fresh_equal(3);
        assert!(link(false).contains("null-link"));
    }
}
