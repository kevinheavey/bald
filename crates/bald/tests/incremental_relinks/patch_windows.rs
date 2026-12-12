use bald_test_support_incremental::{checked, compile_asm, linked_output, x86_64_asm};
use std::fs;

#[test]
fn retained_windows_match_rela_and_crel_proofs_without_changing_fingerprints() {
    use bald_input_fingerprint::{fingerprint, fingerprint_for_cache, fingerprint_for_patch, relocation_windows};
    for target in ["x86_64-linux-gnu", "aarch64-linux-gnu", "riscv64-linux-gnu", "powerpc64le-linux-gnu"] {
        let temp = tempfile::tempdir().unwrap();
        compile_asm(
            temp.path(),
            target,
            "input",
            ".data\n.quad target\n.fill 64,1,9\n.section .debug_custom,\"\",@progbits\n.quad target\n.fill 32,1,7\n.section .empty,\"aw\",@progbits\n",
        );
        let mut bytes = fs::read(temp.path().join("input.o")).unwrap();
        for crel in [false, true] {
            if crel {
                bald_test_support_incremental::crel::compact_single_relocations(&mut bytes, true);
            }
            let normal = fingerprint(&bytes).unwrap_or_else(|| panic!("{target}, crel={crel}"));
            let cache = fingerprint_for_cache(&bytes, true, &|_| true, &[]).unwrap();
            let patch = fingerprint_for_patch(&bytes, &|_| false).unwrap();
            assert!(normal.patch_windows.is_none() && cache.patch_windows.is_none());
            assert_eq!(
                (normal.shdr_hash, normal.branch_hash, normal.aggregate_hash),
                (patch.shdr_hash, patch.branch_hash, patch.aggregate_hash)
            );
            let retained = patch.patch_windows.unwrap();
            assert_eq!(retained.len(), patch.secs.len());
            let mut relocated = 0;
            for (i, ((sec, old), windows)) in patch.secs.iter().zip(&normal.secs).zip(&retained).enumerate() {
                assert_eq!((sec.sechash, sec.winhash), (old.sechash, old.winhash));
                if let Some(rela) = &sec.rela {
                    relocated += 1;
                    let expected =
                        relocation_windows(patch.arch, rela.bytes(&bytes).unwrap(), sec.body.len, sec.alloc).unwrap();
                    assert_eq!(
                        windows.view().iter().map(|w| (w.start, w.end)).collect::<Vec<_>>(),
                        expected,
                        "{target}, crel={crel}, section={i}"
                    );
                } else {
                    assert!(windows.view().is_empty());
                }
            }
            assert_eq!(relocated, 2);
        }
    }
}

#[test]
fn retained_windows_patch_sampled_edits_or_rebuild_then_rearm() {
    let limit = bald_performance_policy::fast_relink::PRODUCTION.patch_count_limit();
    for inputs in [129, limit, limit + 1] {
        sampled_edits(inputs, limit);
    }
}
fn sampled_edits(input_count: usize, limit: usize) {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    x86_64_asm(dir, "entry", ".text\n.globl entry\nentry: ret\n");
    for (name, value) in [("base", 1), ("body", 2), ("next", 3)] {
        x86_64_asm(dir, name, &format!(".data\n.quad entry\n.fill 16384,1,{value}\n"));
    }
    let inputs: Vec<_> = (0..input_count).map(|i| format!("input-{i}.o")).collect();
    fs::write(dir.join("inputs.rsp"), inputs.join("\n")).unwrap();
    // Every staged input is rewritten now, as `fs::copy` leaves it on Unix:
    // Windows keeps the source's mtime, which would tell bald exactly which
    // inputs changed and leave nothing for the sample to find.
    let stage = |changed| {
        for (index, input) in inputs.iter().enumerate() {
            fs::copy(dir.join(if index < changed { "body.o" } else { "base.o" }), dir.join(input)).unwrap();
            let file = fs::File::options().write(true).open(dir.join(input)).unwrap();
            file.set_modified(std::time::SystemTime::now()).unwrap();
        }
    };
    let link = |cold| {
        checked(crate::support::relink_command(dir, cold).args([
            "--no-fork",
            if input_count == limit { "--threads=4" } else { "--threads=1" },
            "--incremental",
            "--stats",
            "--build-id=none",
            "-e",
            "entry",
            "entry.o",
            "@inputs.rsp",
            "-o",
            if cold { "fresh" } else { "out" },
        ]))
    };
    for count in [0, 1, 8, 9, input_count] {
        // A new recording makes all changed timestamp candidates comparable.
        for path in fs::read_dir(dir).unwrap() {
            let path = path.unwrap().path();
            if path.file_name().unwrap().to_string_lossy().starts_with("cache") {
                fs::remove_file(path).unwrap();
            }
        }
        stage(0);
        link(false);
        stage(count);
        let log = link(false);
        let expected = if count == 0 {
            "null-link"
        } else if input_count > limit && count > 8 {
            "fast relink declined"
        } else {
            "patch-link"
        };
        assert!(log.contains(expected), "count={count}: {log}");
        let output = linked_output(dir);
        link(true);
        assert_eq!(output, fs::read(dir.join("fresh")).unwrap(), "count={count}");
        assert!(link(false).contains("null-link"), "count={count}");
        fs::copy(dir.join("next.o"), dir.join(inputs.last().unwrap())).unwrap();
        let local = link(false);
        assert!(local.contains("patch-link"), "count={count}: {local}");
        let output = linked_output(dir);
        link(true);
        assert_eq!(output, fs::read(dir.join("fresh")).unwrap());
    }
}
