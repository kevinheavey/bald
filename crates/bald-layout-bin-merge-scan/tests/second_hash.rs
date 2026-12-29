use bald_input_cache_state::CacheHandles;
use bald_input_parse::parse_object;
use bald_input_storage::LinkStorage;
use bald_input_types::InputSectionId;
use bald_layout_bin_merge_core::{FragScan, ScannedSectionsAny, merge_hash2};
use bald_layout_bin_merge_scan::scan_merge_sections_dispatch;
use bald_layout_bin_names::OrphanNaming;
use std::{fs, process::Command};

#[test]
fn only_dense_small_merges_hash_again_during_the_scan() {
    if Command::new("clang").arg("--version").output().is_err() {
        eprintln!("skipping: clang required for merge fixtures");
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    // Exactly 1 MiB in each case. The denser one reaches 65,536 strings.
    fs::write(dir.path().join("input.s"), ".section .debug_str,\"MS\",@progbits,1\n.incbin \"strings\"\n").unwrap();
    for width in [16, 32] {
        let mut string = vec![b'x'; width];
        string[width - 1] = 0;
        fs::write(dir.path().join("strings"), string.repeat((1 << 20) / width)).unwrap();
        let result = Command::new("clang")
            .current_dir(dir.path())
            .args(["--target=x86_64-linux-gnu", "-x", "assembler", "-c", "-o", "input.o", "input.s"])
            .output()
            .unwrap();
        assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
        let data = fs::read(dir.path().join("input.o")).unwrap();
        let storage = LinkStorage::new();
        let file = bald_test_support_par::par(|par| parse_object(par, &storage, "input", &data)).unwrap();
        let section = file.sections.iter().position(|s| file.section_name(s) == b".debug_str").unwrap();
        let input = InputSectionId::from_usize_unchecked(0, section);
        let cache = CacheHandles::new(None).recorder().read();
        let scans = bald_test_support_par::par(|par| {
            scan_merge_sections_dispatch(par, &storage, cache, &[file], &[input], OrphanNaming::of(false, None, false))
        })
        .unwrap();
        let ScannedSectionsAny::Small(scans) = scans else { panic!("expected a small merge") };
        let [(scan, hit, hashed)] = scans.sections.as_slice() else { panic!("expected a single scan") };
        assert!(!hit);
        let expected = cfg!(target_arch = "x86_64") && width == 16;
        assert_eq!(*hashed, expected);
        let second = if expected { merge_hash2(&string) } else { 0 };
        assert_eq!(scan.frags.len(), (1 << 20) / width);
        for fragment in scan.frags {
            let len = fragment.len(scan.long);
            assert_eq!(len as usize, width);
            assert_eq!(fragment.id(), FragScan::identity(second, len));
        }
    }
}
