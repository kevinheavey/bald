//! Clone-style replay, even on Linux, where retention normally keeps the same inode, and without a PE toolchain.
use super::{Proof, Update, capture, encode, proof_path};
use bald_args_common::{CommonArgs, EntryPoint};
use bald_args_diagnostics::Diagnostics;
use bald_args_pe::PeArgs;
use bald_env::CacheMode;
use bald_input_cache_format::CacheHeader;
use bald_input_cache_state::{CacheHandles, CacheRead, args_identity, note_input, open_for_output};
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
        incremental_requested: true,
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
        command_line: None,
        omagic: false,
    }
}

/// A cache of `output` as it is, with no entries.
fn write_header(storage: &LinkStorage, path: &Path, output: &Path, cache: CacheRead<'_>) {
    let arguments = args_identity(cache).unwrap();
    let mut header = vec![0; CacheHeader::data_offset(0).unwrap()];
    CacheHeader {
        elf_state: None,
        code_root: bald_input_cache_format::CodeRoot::state_map([0; 16]),
        generation: bald_input_cache_format::Generation([0x19; 16]),
        entry_count: 0,
        args_hash: arguments.args_hash(),
        rename_args_hash: arguments.rename_args_hash(),
        strict_churn: Default::default(),
        output: bald_output_stat::stat_output(output).unwrap().cache_identity(),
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
    std::fs::write(path, header).unwrap();
}

fn save_payload(cache: CacheRead<'_>, path: &Path, output: &Path, payload: &[u8]) {
    bald_test_support_par::par(|par| {
        let manifest = bald_relink_artifact::input_manifest(par, cache).unwrap();
        bald_relink_artifact::save_payload(par, path, output, payload, manifest)
    })
    .unwrap();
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
        let open = || open_for_output(&storage, &CacheMode::Path(cache_path.clone()), &output, 7, 8, 0, true).unwrap();
        let initial = open();
        let arguments = args_identity(CacheHandles::new(Some(&initial)).recorder().read()).unwrap();
        write_header(&storage, &cache_path, &output, CacheHandles::new(Some(&initial)).recorder().read());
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
        let captured = capture(&paths, &cache_path, &[], &[]).unwrap();
        let payload = encode(&captured, arguments.args_hash()).unwrap();
        save_payload(cache, &cache_path, &output, &payload);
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
        save_payload(cache, &cache_path, &output, &unbound);
        assert!(bald_test_support_par::par(|par| Proof::read(par, cache, &request)).is_none());
        save_payload(cache, &cache_path, &output, &payload);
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
        let open = || open_for_output(&storage, &CacheMode::Path(cache_path.clone()), &output, 7, 8, 0, true).unwrap();
        let initial = open();
        let arguments = args_identity(CacheHandles::new(Some(&initial)).recorder().read()).unwrap();
        write_header(&storage, &cache_path, &output, CacheHandles::new(Some(&initial)).recorder().read());
        let session = open();
        let handles = CacheHandles::new(Some(&session));
        note_input::<false>(handles.recorder(), "input.obj", b"input generation", NoteTime { mtime_ns: 10, stamp: 1 });
        let cache = handles.recorder().read();
        let paths = vec![manifest.clone()];
        save_bytes(&proof_path(cache).unwrap(), &output_proof(&paths).unwrap()).unwrap();
        if sealed {
            let payload = encode(&capture(&paths, &cache_path, &[], &[]).unwrap(), arguments.args_hash()).unwrap();
            save_payload(cache, &cache_path, &output, &payload);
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

/// A build step can overwrite the PDB as soon as the link has published it. The
/// patch must not record that file as its own: the next link would keep it.
#[cfg(target_os = "linux")]
#[test]
fn a_pdb_overwritten_after_its_patch_leaves_no_proof() {
    for overwritten in [false, true] {
        let dir = tempfile::tempdir().unwrap();
        let output = dir.path().join("app.exe");
        let pdb = dir.path().join("app.pdb");
        std::fs::write(&output, b"image").unwrap();
        std::fs::write(&pdb, b"symbols of the first link").unwrap();
        let storage = LinkStorage::new();
        let mode = CacheMode::Path(dir.path().join("cache"));
        let session = open_for_output(&storage, &mode, &output, 7, 8, 0, true).unwrap();
        let handles = CacheHandles::new(Some(&session));
        let common = common(&output);
        let options = PeArgs { pdb: Some(pdb.clone()), ..Default::default() };
        let transaction = OutputTransaction::default();
        let diagnostics = Diagnostics::default();
        let request = request(&common, &transaction, &options, &diagnostics);
        let sides = bald_output_side::SideOutputs::read(std::slice::from_ref(&pdb)).unwrap();
        let proof =
            Proof { status: super::SideOutputProof::Captured, sides, maps: Vec::new(), args_hash: 0, rewritten: false };
        let context = bald_input_load::InputContext::new(&storage, handles.recorder(), false, false, None);
        let published = bald_test_support_par::par(|par| {
            let staged = proof.stage(par, &request).unwrap();
            bald_output_io::write_artifact(par, &pdb, b"symbols of the patched link", &transaction).unwrap();
            staged.publish(par).unwrap()
        });
        let _ = overwritten.then(|| std::fs::write(&pdb, b"what another program wrote.").unwrap());
        assert_eq!(published.finish_deferred(&context, Update::Pdb), !overwritten);
    }
}

#[cfg(unix)]
#[test]
fn unavailable_cache_proof_reports_the_pdb_hard_link() {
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
        let proof = bald_test_support_par::par(|par| Proof::read(par, cache.read(), request));
        assert!(proof.is_none());
        assert_eq!(super::declined(cache.read(), request), expected);
    };
    assert!(!path.exists());
    check("bald: fast relink declined: no link has recorded the PE side outputs, or one is still recording them");
    std::fs::write(&path, b"of other files").unwrap();
    check("bald: fast relink declined: PE side outputs changed since the last link");
    std::fs::hard_link(&pdb, dir.path().join("uplift.pdb")).unwrap();
    let linked = "bald: fast relink declined: the output or PDB has other hard links";
    check(linked);
    std::fs::File::create(&path).unwrap().set_len((1 << 20) + 1).unwrap();
    check(linked);
}
