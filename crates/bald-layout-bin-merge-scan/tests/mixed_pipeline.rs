use bald_input_cache_state::CacheHandles;
use bald_input_parse::parse_object;
use bald_input_storage::LinkStorage;
use bald_input_types::{FileRef, InputSectionId};
use bald_layout_bin_merge_core::{FragScan, ScannedSectionsAny, merge_hash2};
use bald_layout_bin_merge_scan::{MergePipeline, scan_merge_sections_dispatch_pipelined};
use bald_layout_bin_names::{DebugOutput, OrphanNaming};
use std::{fs, process::Command};

#[test]
fn giant_eager_strings_upgrade_small_archive_scans() {
    if Command::new("clang").arg("--version").output().is_err() {
        eprintln!("skipping: clang required for merge fixtures");
        return;
    }
    let temp = tempfile::tempdir().unwrap();
    for giant in [false, true] {
        let repeats = if giant { 131_072 } else { 1 };
        let mut data = Vec::new();
        for (index, count) in [1, repeats].into_iter().enumerate() {
            let source = temp.path().join(format!("{index}.s"));
            let object = temp.path().join(format!("{index}.o"));
            fs::write(
                &source,
                format!(
                    ".section .debug_str,\"MS\",@progbits,1\n.rept {count}\n\
                     .asciz \"a debug string longer than sixty-four bytes to cross the merge-byte threshold\"\n.endr\n"
                ),
            )
            .unwrap();
            let result = Command::new("clang")
                .args(["--target=x86_64-linux-gnu", "-x", "assembler", "-c", "-o"])
                .arg(&object)
                .arg(&source)
                .output()
                .unwrap();
            assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
            data.push(fs::read(object).unwrap());
        }
        let storage = LinkStorage::new();
        let lazy = bald_test_support_par::par(|par| parse_object(par, &storage, "archive member", &data[0])).unwrap();
        lazy.origin = lazy.origin.try_with_load_order(1, true).unwrap();
        let eager = bald_test_support_par::par(|par| parse_object(par, &storage, "eager object", &data[1])).unwrap();
        let files: [FileRef<'_>; 2] = [lazy, eager];
        let inputs: Vec<InputSectionId> = files
            .iter()
            .enumerate()
            .map(|(file, object)| {
                let section = object.sections.iter().position(|s| object.section_name(s) == b".debug_str").unwrap();
                InputSectionId::from_usize_unchecked(file, section)
            })
            .collect();
        let cache = CacheHandles::new(None).recorder().read();
        // This estimate enables archive pipelining, but not second hashes.
        let pipeline = MergePipeline::new(2, DebugOutput::Keep, 8 << 20);
        bald_test_support_par::par(|par| pipeline.fill(par, &storage, cache, 0, files[0]));
        let scans = bald_test_support_par::par(|par| {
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
        let ScannedSectionsAny::Large(scans) = scans else {
            panic!("an extracted archive member must retain the large shard regime");
        };
        for (input, (scan, _, hashed2)) in inputs.iter().zip(scans.sections) {
            assert_eq!(hashed2, giant, "all participating scans must agree");
            let object = files[input.file().index()];
            let bytes = object.section_bytes(input.section().index()).unwrap();
            for fragment in scan.frags {
                let (start, len) = (fragment.in_off as usize, fragment.len(scan.long));
                let second_hash = if giant { merge_hash2(&bytes[start..start + len as usize]) } else { 0 };
                assert_eq!(fragment.id(), FragScan::identity(second_hash, len));
            }
        }
    }
}

/// The shard regime decides merge order, so a layout that rescans without the
/// archive pipeline must pick the regime the pipelined scan used.
#[test]
fn scratch_scans_pick_the_pipelined_shard_regime() {
    use bald_layout_bin_merge_scan::scan_merge_sections_dispatch;
    if Command::new("clang").arg("--version").output().is_err() {
        eprintln!("skipping: clang required for merge fixtures");
        return;
    }
    let temp = tempfile::tempdir().unwrap();
    let source = temp.path().join("small.s");
    let object = temp.path().join("small.o");
    fs::write(&source, ".section .rodata.str1.1,\"aMS\",@progbits,1\n.asciz \"one small string\"\n").unwrap();
    let result = Command::new("clang")
        .args(["--target=x86_64-linux-gnu", "-x", "assembler", "-c", "-o"])
        .arg(&object)
        .arg(&source)
        .output()
        .unwrap();
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    let data = fs::read(object).unwrap();
    for extracted in [false, true] {
        let storage = LinkStorage::new();
        let member = bald_test_support_par::par(|par| parse_object(par, &storage, "input", &data)).unwrap();
        if extracted {
            member.origin = member.origin.try_with_load_order(1, true).unwrap();
        }
        let files: [FileRef<'_>; 1] = [member];
        let section = files[0].sections.iter().position(|s| files[0].section_name(s) == b".rodata.str1.1").unwrap();
        let inputs = [InputSectionId::from_usize_unchecked(0, section)];
        let cache = CacheHandles::new(None).recorder().read();
        let pipeline = MergePipeline::new(1, DebugOutput::Keep, 8 << 20);
        bald_test_support_par::par(|par| pipeline.fill(par, &storage, cache, 0, files[0]));
        let large = |scans: ScannedSectionsAny<'_>| matches!(scans, ScannedSectionsAny::Large(_));
        let pipelined = large(
            bald_test_support_par::par(|par| {
                scan_merge_sections_dispatch_pipelined(
                    par,
                    &storage,
                    cache,
                    &files,
                    &inputs,
                    OrphanNaming::of(false, None, false),
                    &[0],
                    &pipeline,
                )
            })
            .unwrap(),
        );
        let scratch = large(
            bald_test_support_par::par(|par| {
                scan_merge_sections_dispatch(
                    par,
                    &storage,
                    cache,
                    &files,
                    &inputs,
                    OrphanNaming::of(false, None, false),
                )
            })
            .unwrap(),
        );
        assert_eq!(pipelined, extracted, "only an extracted member keeps a small input in the large regime");
        assert_eq!(scratch, pipelined, "scratch and pipelined scans must agree (extracted: {extracted})");
    }
}

#[test]
fn whole_section_representatives_keep_their_archive_scans() {
    if Command::new("clang").arg("--version").output().is_err() {
        eprintln!("skipping: clang required for merge fixtures");
        return;
    }
    use std::fmt::Write as _;
    let temp = tempfile::tempdir().unwrap();
    let source = temp.path().join("many.s");
    let object = temp.path().join("many.o");
    // More than 256 sections select whole-section dedup. Some names
    // repeat, and non-merge sections leave gaps in the header indices.
    let mut assembly = String::new();
    for at in 0..300 {
        writeln!(assembly, ".section .rodata.str1.1,\"aMS\",@progbits,1,unique,{at}\n.asciz \"str{}\"", at % 257)
            .unwrap();
        if at % 10 == 0 {
            writeln!(assembly, ".section .rodata.gap{at},\"a\",@progbits\n.byte 0").unwrap();
        }
    }
    fs::write(&source, assembly).unwrap();
    let result = Command::new("clang")
        .args(["--target=x86_64-linux-gnu", "-c", "-o"])
        .arg(&object)
        .arg(&source)
        .output()
        .unwrap();
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    let bytes = fs::read(object).unwrap();
    let storage = LinkStorage::new();
    let member = bald_test_support_par::par(|par| parse_object(par, &storage, "member", &bytes)).unwrap();
    member.origin = member.origin.try_with_load_order(1, true).unwrap();
    let files: [FileRef<'_>; 1] = [member];
    let inputs: Vec<_> = files[0]
        .sections
        .iter()
        .enumerate()
        .filter(|(_, sh)| files[0].section_name(sh) == b".rodata.str1.1")
        .map(|(i, _)| InputSectionId::from_usize_unchecked(0, i))
        .collect();
    assert_eq!(inputs.len(), 300);
    let cache = CacheHandles::new(None).recorder().read();
    for archive_bytes in [8 << 20, 32 << 20] {
        let pipeline = MergePipeline::new(2, DebugOutput::Keep, archive_bytes);
        bald_test_support_par::par(|par| pipeline.fill(par, &storage, cache, 1, files[0]));
        let collect = |loaded| {
            let scanned = bald_test_support_par::par(|par| {
                scan_merge_sections_dispatch_pipelined(
                    par,
                    &storage,
                    cache,
                    &files,
                    &inputs,
                    OrphanNaming::of(false, None, false),
                    &[loaded],
                    &pipeline,
                )
            })
            .unwrap();
            let ScannedSectionsAny::Large(scans) = scanned else { panic!("expected archive shards") };
            scans
        };
        let ready = collect(1);
        let again = collect(1);
        let missing = collect(0);
        for at in 0..inputs.len() {
            let rep = at % 257;
            assert_eq!(ready.representatives[at].index(), rep);
            let (scan, hit, hash2) = ready.sections[at];
            assert!(!hit);
            assert_eq!(hash2, archive_bytes == 32 << 20);
            assert_eq!(scan.frags.len(), 1);
            assert_eq!(scan.frags[0].id(), missing.sections[at].0.frags[0].id());
            assert!(std::ptr::eq(scan.frags, again.sections[rep].0.frags));
            assert!(!std::ptr::eq(scan.frags, missing.sections[at].0.frags));
        }
    }
}
