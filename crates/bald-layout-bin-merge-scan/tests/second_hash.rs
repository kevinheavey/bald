use bald_input_cache_state::CacheHandles;
use bald_input_parse::parse_object;
use bald_input_storage::LinkStorage;
use bald_input_types::{FileRef, InputSectionId};
use bald_layout_bin_merge_core::{FragScan, ScannedSectionsAny, merge_hash2};
use bald_layout_bin_merge_scan::{MergePipeline, scan_merge_sections_dispatch, scan_merge_sections_dispatch_pipelined};
use bald_layout_bin_names::{DebugOutput, OrphanNaming};
use std::{fs, process::Command};

fn strings(dir: &tempfile::TempDir, width: usize, bytes: usize) -> Vec<u8> {
    fs::write(dir.path().join("input.s"), ".section .debug_str,\"MS\",@progbits,1\n.incbin \"strings\"\n").unwrap();
    let mut string = vec![b'x'; width];
    string[width - 1] = 0;
    fs::write(dir.path().join("strings"), string.repeat(bytes / width)).unwrap();
    let result = Command::new("clang")
        .current_dir(dir.path())
        .args(["--target=x86_64-linux-gnu", "-x", "assembler", "-c", "-o", "input.o", "input.s"])
        .output()
        .unwrap();
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    fs::read(dir.path().join("input.o")).unwrap()
}

#[test]
fn only_dense_small_merges_hash_again_during_the_scan() {
    if Command::new("clang").arg("--version").output().is_err() {
        eprintln!("skipping: clang required for merge fixtures");
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    // Exactly 1 MiB in each case. The denser one reaches 65,536 strings.
    for width in [16, 32] {
        let data = strings(&dir, width, 1 << 20);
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
        let bytes = file.section_bytes(section).unwrap();
        let second = if expected { merge_hash2(&bytes[..width]) } else { 0 };
        assert_eq!(scan.frags.len(), (1 << 20) / width);
        for fragment in scan.frags {
            let len = fragment.len(scan.long);
            assert_eq!(len as usize, width);
            assert_eq!(fragment.id(), FragScan::identity(second, len));
        }
    }
}

#[test]
fn dense_loose_strings_can_upgrade_a_small_share_of_archive_scans() {
    if Command::new("clang").arg("--version").output().is_err() {
        eprintln!("skipping: clang required for merge fixtures");
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    // With a 1 MiB loose object, 528 strings of 64 bytes fit inside
    // 1/32 of the total bytes. One more crosses that boundary.
    // Vary the density and whether the member already has a scan.
    for (width, member_width, count, upgrade) in [
        (8, 8, 4095, true),
        (8, 8, 4096, true),
        (8, 8, 4097, true),
        (8, 64, 528, true),
        (8, 64, 529, false),
        (64, 8, 4096, false),
        (8, 8, 131072, false),
    ] {
        let archive_bytes = member_width * count;
        let loose = strings(&dir, width, 1 << 20);
        let archive = strings(&dir, member_width, archive_bytes);
        let storage = LinkStorage::new();
        let eager = bald_test_support_par::par(|par| parse_object(par, &storage, "eager", &loose)).unwrap();
        let lazy = bald_test_support_par::par(|par| parse_object(par, &storage, "lib.a(member.o)", &archive)).unwrap();
        lazy.origin = lazy.origin.try_with_load_order(1, true).unwrap();
        let files: [FileRef<'_>; 2] = [eager, lazy];
        let inputs: Vec<InputSectionId> = files
            .iter()
            .enumerate()
            .map(|(i, file)| {
                let at = file.sections.iter().position(|s| file.section_name(s) == b".debug_str").unwrap();
                InputSectionId::from_usize_unchecked(i, at)
            })
            .collect();
        let cache = CacheHandles::new(None).recorder().read();
        let pipeline = MergePipeline::new(2, DebugOutput::Keep, 8 << 20);
        bald_test_support_par::par(|par| pipeline.fill(par, &storage, cache, 1, files[1]));
        for filled in [true, false] {
            let scanned = bald_test_support_par::par(|par| {
                if !filled {
                    return scan_merge_sections_dispatch(
                        par,
                        &storage,
                        cache,
                        &files,
                        &inputs,
                        OrphanNaming::of(false, None, false),
                    );
                }
                scan_merge_sections_dispatch_pipelined(
                    par,
                    &storage,
                    cache,
                    &files,
                    &inputs,
                    OrphanNaming::of(false, None, false),
                    &[0, 1],
                    &pipeline,
                )
            })
            .unwrap();
            let ScannedSectionsAny::Large(scans) = scanned else { panic!("expected large shards") };
            assert_eq!(scans.sections.len(), inputs.len());
            for (input, (scan, hit, hashed)) in inputs.iter().zip(scans.sections) {
                assert!(!hit);
                let expected = cfg!(target_arch = "x86_64") && if filled { upgrade } else { width == 8 };
                assert_eq!(
                    hashed, expected,
                    "loose width {width}, member width {member_width} count {count} filled {filled}"
                );
                let bytes = files[input.file().index()].section_bytes(input.section().index()).unwrap();
                let len = if input.file().index() == 0 { width } else { member_width };
                let second = if expected { merge_hash2(&bytes[..len]) } else { 0 };
                assert_eq!(scan.frags.len(), bytes.len() / len);
                assert!(scan.frags.iter().all(|frag| frag.id() == FragScan::identity(second, len as u32)));
            }
        }
    }
}
