#![cfg(target_os = "linux")]
use bald_test_support_base::elf_core::default_cache_dir;
use bald_test_support_incremental::{checked, x86_64_asm};

#[test]
fn medium_batches_match_full_links_and_keep_relocation_changes_out_of_patches() {
    for (incremental, threads, default_cache) in
        [(false, 1, false), (true, 1, false), (false, 4, false), (true, 4, false), (false, 4, true), (true, 4, true)]
    {
        let dir = &bald_test_support_drivers::scratch_dir();
        x86_64_asm(
            dir,
            "entry",
            ".text\n.globl entry\nentry: movzbl value(%rip), %edi\nmov $60, %eax\nsyscall\n.section .note.GNU-stack,\"\",@progbits\n",
        );
        let inputs = crate::support::batch_inputs(
            dir,
            &[("base", "entry+0", 81920, 1), ("body", "entry+0", 81920, 2), ("reloc", "entry+8", 81920, 3)],
        );
        let stage = |variant: &str| crate::support::stage_batch(dir, &inputs, variant);
        let link = |cold: bool| {
            let mut command = crate::support::relink_mode(dir, cold, incremental);
            if default_cache && !cold {
                command.env_remove("BALD_CACHE");
            }
            checked(
                command
                    .arg(format!("--threads={threads}"))
                    .args(["--no-fork", "--build-id=none", "--stats", "-e", "entry", "entry.o"])
                    .args(&inputs)
                    .args(["-o", if cold { "fresh" } else { "out" }]),
            )
        };
        let fresh_equal = |exit| crate::support::check_batch(dir, &link, exit);
        stage("base");
        link(false);
        stage("body");
        let patched = link(false);
        assert!(patched.contains("patch-link"), "{patched}");
        fresh_equal(2);
        stage("body");
        let repaired = link(false);
        assert!(repaired.contains("null-link"), "{repaired}");
        fresh_equal(2);
        for (index, path) in inputs.iter().enumerate() {
            let variant = if index < 8 { "base" } else { "body" };
            std::fs::copy(dir.join(format!("{variant}-{}.o", index == 0)), dir.join(path)).unwrap();
        }
        let mixed = link(false);
        assert!(mixed.contains("patch-link"), "{mixed}");
        fresh_equal(1);
        assert!(link(false).contains("null-link"));
        stage("reloc");
        let changed_relocation = link(false);
        assert!(!changed_relocation.contains("patch-link"), "{changed_relocation}");
        if incremental {
            assert!(
                changed_relocation.contains("fast relink declined: proof: changed inputs are not safely patchable"),
                "{changed_relocation}"
            );
        }
        fresh_equal(3);
        if default_cache {
            std::fs::write(default_cache_dir(&dir.join("out")).join("out.bald-cache"), b"invalid cache").unwrap();
        } else {
            // Keep the cache magic. An explicit path containing unrelated bytes must be refused.
            let cache = std::fs::OpenOptions::new().write(true).open(dir.join("cache")).unwrap();
            cache.set_len(8).unwrap();
        }
        stage("base");
        let invalid_cache = link(false);
        assert!(!invalid_cache.contains("patch-link"), "{invalid_cache}");
        fresh_equal(1);
    }
}
