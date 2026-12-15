//! Exercise clone-style replay even on Linux, where retention normally keeps
//! the same inode. No PE compiler, runner, SDK or reflink filesystem is needed.
use super::{Proof, Update, capture, encode, proof_path};
use bald_args_common::{CommonArgs, EntryPoint};
use bald_args_diagnostics::Diagnostics;
use bald_args_pe::PeArgs;
use bald_env::CacheMode;
use bald_input_cache_format::CacheHeader;
use bald_input_cache_state::{CacheHandles, args_identity, note_input, open_for_output};
use bald_input_name::NoteTime;
use bald_input_storage::LinkStorage;
use bald_output_io::OutputTransaction;
use bald_output_side::{output_proof, save_bytes};
use bald_pe_driver_types::LinkRequest;
use std::path::Path;

fn common(output: &Path) -> CommonArgs<'static> {
    CommonArgs {
        output: output.to_owned(),
        output_name: output.to_owned(),
        entry: EntryPoint::CommandLine("entry".into()),
        ..Default::default()
    }
}

fn request<'a>(
    common: &'a CommonArgs<'a>,
    transaction: &'a OutputTransaction,
    options: &'a PeArgs,
    diagnostics: &'a Diagnostics,
) -> LinkRequest<'a, 'a> {
    LinkRequest {
        common,
        section_starts: &[],
        script_sections: None,
        script_machines: Vec::new(),
        ignore_ir_undefined: false,
        retry_archive_selection: false,
        ld_lld: false,
        worker_route: None,
        output_transaction: transaction,
        noinhibit_exec: false,
        gc_sections: false,
        icf: Default::default(),
        incremental: true,
        options,
        print_map: false,
        diagnostics,
        undefined: &[],
        require_defined: &[],
        version_script: None,
        wrap: &[],
        defsyms: &[],
        defsym_aliases: &[],
        gnu_build_id: None,
        retain_symbols: None,
        omagic: false,
    }
}

#[test]
fn pdb_replay_refreshes_a_new_inode_only_after_verifying_its_bytes() {
    for (tamper, fail_publish) in [(false, false), (true, false), (false, true)] {
        let dir = tempfile::tempdir().unwrap();
        let output = dir.path().join("app.exe");
        let pdb = dir.path().join("app.pdb");
        let cache_path = dir.path().join("cache");
        std::fs::write(&output, b"sealed image generation").unwrap();
        std::fs::write(&pdb, b"sealed pdb generation").unwrap();
        let original = std::fs::metadata(&pdb).unwrap();
        let storage = LinkStorage::new();
        let recorded = bald_output_stat::stat_output(&output).unwrap().cache_identity();
        let open = || open_for_output(&storage, &CacheMode::Path(cache_path.clone()), &output, 7, 8, 0, true).unwrap();
        let initial = open();
        let arguments = args_identity(CacheHandles::new(Some(&initial)).recorder().read()).unwrap();
        let mut header = vec![0; CacheHeader::data_offset(0).unwrap()];
        CacheHeader {
            elf_state: None,
            code_root: bald_input_cache_format::CodeRoot::state_map([0; 16]),
            generation: bald_input_cache_format::Generation([0x19; 16]),
            entry_count: 0,
            args_hash: arguments.args_hash(),
            rename_args_hash: arguments.rename_args_hash(),
            strict_churn: Default::default(),
            output: recorded,
            notes_offset: 0,
            notes_len: 0,
            build_id_offset: 0,
            build_id_len: 0,
            build_id_kind: 0,
            incremental: true,
            recent_relink: false,
            size_relocations: false,
        }
        .encode_into(storage.name_hash().keys(), &mut header);
        std::fs::write(&cache_path, header).unwrap();
        let session = open();
        let handles = CacheHandles::new(Some(&session));
        note_input::<false>(handles.recorder(), "input.o", b"input generation", NoteTime { mtime_ns: 10, stamp: 1 });
        let cache = handles.recorder().read();
        let mut pending = super::PendingPayload {
            cache: cache_path.clone(),
            output: output.clone(),
            generation: cache.loaded().map(|loaded| loaded.generation),
            payload: vec![],
        };
        assert!(pending.belongs_to(cache));
        assert!(!pending.belongs_to(CacheHandles::new(Some(&initial)).recorder().read()));
        pending.cache = dir.path().join("different-cache");
        assert!(!pending.belongs_to(cache));
        let paths = vec![pdb.clone()];
        let proof_file = proof_path(cache).unwrap();
        let old_proof = output_proof(&paths).unwrap();
        save_bytes(&proof_file, &old_proof).unwrap();
        let captured = capture(&paths, &cache_path, &[]).unwrap();
        let payload = encode(&captured, arguments.args_hash()).unwrap();
        bald_test_support_par::par(|par| {
            bald_relink_artifact::save_payload(
                par,
                &cache_path,
                &output,
                &payload,
                bald_relink_artifact::input_manifest(cache).unwrap(),
            )
        })
        .unwrap();
        // Preserve the old inode so the filesystem cannot recycle its number.
        std::fs::rename(&pdb, dir.path().join("old.pdb")).unwrap();
        let transaction = OutputTransaction::default().with_artifact_check(Box::new(move |_, _, publishing| {
            anyhow::ensure!(!publishing || !fail_publish, "refuse replay publication");
            Ok(())
        }));
        let diagnostics = Diagnostics::default();
        let options = PeArgs { pdb: Some(pdb.clone()), ..Default::default() };
        let common = common(&output);
        let request = request(&common, &transaction, &options, &diagnostics);
        // Raw argv identities cannot authorize replay in a bound namespace.
        let unbound = encode(&captured, 7).unwrap();
        bald_test_support_par::par(|par| {
            bald_relink_artifact::save_payload(
                par,
                &cache_path,
                &output,
                &unbound,
                bald_relink_artifact::input_manifest(cache).unwrap(),
            )
        })
        .unwrap();
        assert!(bald_test_support_par::par(|par| Proof::read(par, cache, &request)).is_none());
        bald_test_support_par::par(|par| {
            bald_relink_artifact::save_payload(
                par,
                &cache_path,
                &output,
                &payload,
                bald_relink_artifact::input_manifest(cache).unwrap(),
            )
        })
        .unwrap();
        let proof = bald_test_support_par::par(|par| Proof::read(par, cache, &request))
            .expect("missing PDB has sealed replay bytes");
        let context = bald_input_load::InputContext::new(&storage, handles.recorder(), false, false, None);
        let result = bald_test_support_par::par(|par| proof.stage(par, &request).unwrap().publish(par));
        super::forget(&context);
        if fail_publish {
            assert!(result.is_err());
            bald_test_support_par::par(|par| {
                context.run_before_cache(par);
                assert!(bald_relink_artifact::load(par, cache).is_none());
            });
            assert_eq!(std::fs::read(&proof_file).unwrap(), old_proof);
            continue;
        }
        let published = result.unwrap();
        std::fs::File::options().write(true).open(&pdb).unwrap().set_modified(original.modified().unwrap()).unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt as _;
            assert_ne!(original.ino(), std::fs::metadata(&pdb).unwrap().ino());
        }
        assert_ne!(old_proof, output_proof(&paths).unwrap());
        if tamper {
            std::fs::write(&pdb, b"edited pdb generation").unwrap();
        }
        assert_eq!(published.finish_deferred(&context, Update::Null), !tamper);
        bald_test_support_par::par(|par| {
            assert!(bald_relink_artifact::load(par, cache).is_none());
            context.run_before_cache(par);
            assert_eq!(bald_relink_artifact::load(par, cache).is_some(), !tamper);
            super::forget(&context);
            context.run_before_cache(par);
            assert!(bald_relink_artifact::load(par, cache).is_none());
        });
        if tamper {
            assert_eq!(std::fs::read(&proof_file).unwrap(), old_proof);
            assert!(bald_test_support_par::par(|par| Proof::read(par, cache, &request)).is_none());
        } else {
            assert_eq!(std::fs::read(&proof_file).unwrap(), output_proof(&paths).unwrap());
            let next = bald_test_support_par::par(|par| Proof::read(par, cache, &request))
                .expect("refreshed identity must support the next null link");
            let finished = bald_test_support_par::par(|par| {
                next.stage(par, &request).unwrap().publish(par).unwrap().finish_deferred(&context, Update::Null)
            });
            assert!(finished);
        }
    }
}

#[test]
fn a_deleted_implicit_manifest_requires_its_sealed_generation() {
    for sealed in [false, true] {
        let directory = tempfile::tempdir().unwrap();
        let output = directory.path().join("app.exe");
        let manifest = directory.path().join("app.exe.manifest");
        let cache_path = directory.path().join("cache");
        std::fs::write(&output, b"image generation").unwrap();
        std::fs::write(&manifest, b"dependency generation").unwrap();
        let storage = LinkStorage::new();
        let recorded = bald_output_stat::stat_output(&output).unwrap().cache_identity();
        let open = || open_for_output(&storage, &CacheMode::Path(cache_path.clone()), &output, 7, 8, 0, true).unwrap();
        let initial = open();
        let arguments = args_identity(CacheHandles::new(Some(&initial)).recorder().read()).unwrap();
        let mut bytes = vec![0; CacheHeader::data_offset(0).unwrap()];
        CacheHeader {
            elf_state: None,
            code_root: bald_input_cache_format::CodeRoot::state_map([0; 16]),
            generation: bald_input_cache_format::Generation([0x31; 16]),
            entry_count: 0,
            args_hash: arguments.args_hash(),
            rename_args_hash: arguments.rename_args_hash(),
            strict_churn: Default::default(),
            output: recorded,
            notes_offset: 0,
            notes_len: 0,
            build_id_offset: 0,
            build_id_len: 0,
            build_id_kind: 0,
            incremental: true,
            recent_relink: false,
            size_relocations: false,
        }
        .encode_into(storage.name_hash().keys(), &mut bytes);
        std::fs::write(&cache_path, bytes).unwrap();
        let session = open();
        let handles = CacheHandles::new(Some(&session));
        note_input::<false>(handles.recorder(), "input.obj", b"input generation", NoteTime { mtime_ns: 10, stamp: 1 });
        let cache = handles.recorder().read();
        let paths = vec![manifest.clone()];
        save_bytes(&proof_path(cache).unwrap(), &output_proof(&paths).unwrap()).unwrap();
        if sealed {
            let payload = encode(&capture(&paths, &cache_path, &[]).unwrap(), arguments.args_hash()).unwrap();
            bald_test_support_par::par(|par| {
                bald_relink_artifact::save_payload(
                    par,
                    &cache_path,
                    &output,
                    &payload,
                    bald_relink_artifact::input_manifest(cache).unwrap(),
                )
            })
            .unwrap();
        }
        std::fs::remove_file(&manifest).unwrap();
        let transaction = OutputTransaction::default();
        let diagnostics = Diagnostics::default();
        // Without /noimplib the EXE's default import library is cached too.
        let options = PeArgs { lld_link: true, no_implib: true, ..Default::default() };
        let common = common(&output);
        let request = request(&common, &transaction, &options, &diagnostics);
        assert_eq!(request.cache_side_outputs(), paths);
        let proof = bald_test_support_par::par(|par| Proof::read(par, cache, &request));
        assert_eq!(proof.is_some(), sealed);
        if let Some(proof) = proof {
            assert!(matches!(proof.status, super::SideOutputProof::Restore(_)));
            let published = bald_test_support_par::par(|par| proof.stage(par, &request).unwrap().publish(par).unwrap());
            assert_eq!(std::fs::read(&manifest).unwrap(), b"dependency generation");
            let context = bald_input_load::InputContext::new(&storage, handles.recorder(), false, false, None);
            let finished = published.finish_deferred(&context, Update::Null);
            bald_test_support_par::par(|par| context.run_before_cache(par));
            assert!(finished);
        }
    }
}

#[cfg(unix)]
#[test]
fn unavailable_cache_proof_reports_the_pdb_hard_link() {
    use std::os::unix::fs::MetadataExt as _;

    let dir = tempfile::tempdir().unwrap();
    let output = dir.path().join("app.exe");
    let pdb = dir.path().join("app.pdb");
    std::fs::write(&output, b"image").unwrap();
    std::fs::write(&pdb, b"symbols").unwrap();
    let storage = LinkStorage::new();
    let mode = CacheMode::Path(dir.path().join("cache"));
    let session = open_for_output(&storage, &mode, &output, 7, 8, 0, true).unwrap();
    let handles = CacheHandles::new(Some(&session));
    let cache = handles.recorder();
    let path = proof_path(cache.read()).unwrap();
    let common = common(&output);
    let options = PeArgs { pdb: Some(pdb.clone()), ..Default::default() };
    let transaction = OutputTransaction::default();
    let diagnostics = Diagnostics::default();
    let request = &request(&common, &transaction, &options, &diagnostics);
    assert!(request.cache_side_outputs().contains(&pdb));
    let check = |expected: &str| {
        let stats = true;
        let mut diagnostic = None;
        macro_rules! eprintln {
            ($message:literal) => {
                assert!(diagnostic.replace($message).is_none())
            };
        }
        let proof = bald_test_support_par::par(|par| {
            let proof = include!("../../bald-pe-driver-relink/src/side_proof.rs");
            Some(proof)
        });
        assert!(proof.is_none());
        assert_eq!(diagnostic, Some(expected));
    };
    assert!(!path.exists());
    check("bald: fast relink declined: PE side outputs changed or proof unavailable");
    std::fs::hard_link(&pdb, dir.path().join("uplift.pdb")).unwrap();
    let linked = "bald: fast relink declined: the output or PDB has other hard links";
    check(linked);
    std::fs::File::create(&path).unwrap().set_len((1 << 20) + 1).unwrap();
    check(linked);
}

#[test]
fn an_lld_link_exe_caches_its_default_import_library() {
    let output = Path::new("dir/app.exe");
    let (transaction, diagnostics) = (OutputTransaction::default(), Diagnostics::default());
    let exe = common(output);
    let dll = CommonArgs { shared: true, ..common(output) };
    let implib = std::path::PathBuf::from("dir/app.lib");
    let caches = |common: &CommonArgs<'_>, options: PeArgs| {
        request(common, &transaction, &options, &diagnostics).cache_side_outputs().contains(&implib)
    };
    assert!(caches(&exe, PeArgs { lld_link: true, ..Default::default() }));
    assert!(!caches(&exe, PeArgs { lld_link: true, no_implib: true, ..Default::default() }));
    assert!(!caches(&exe, PeArgs { lld_link: true, out_implib: Some("x.lib".into()), ..Default::default() }));
    assert!(!caches(&exe, PeArgs { lld_link: true, lld_mingw: true, ..Default::default() }));
    // A DLL's default import library is its parsed out_implib.
    assert!(!caches(&dll, PeArgs { lld_link: true, ..Default::default() }));
}
