use bald_args_common::{CommonArgs, EntryPoint};
use bald_args_diagnostics::Diagnostics;
use bald_args_pe::PeArgs;
use bald_env::CacheMode;
use bald_input_cache_state::{CacheHandles, open_for_output};
use bald_input_storage::LinkStorage;
use bald_output_io::OutputTransaction;
use bald_pe_driver_types::LinkRequest;
use bald_pe_relink_artifact::record;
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

/// The proof is recorded once the build is released, which may delete or
/// change a side output first: that file is not what the link wrote.
#[test]
fn a_side_output_changed_before_its_record_leaves_no_proof() {
    type Change = fn(&Path);
    let changes: [(Change, bool); 3] = [
        (|_| {}, true),
        (|pdb| std::fs::remove_file(pdb).unwrap(), false),
        (|pdb| std::fs::write(pdb, b"another tool's").unwrap(), false),
    ];
    for (change, recorded) in changes {
        let dir = tempfile::tempdir().unwrap();
        let output = dir.path().join("app.exe");
        let pdb = dir.path().join("app.pdb");
        std::fs::write(&output, b"image").unwrap();
        std::fs::write(&pdb, b"symbols").unwrap();
        let storage = LinkStorage::new();
        let mode = CacheMode::Path(dir.path().join("cache"));
        let session = open_for_output(&storage, &mode, &output, 7, 8, 0, true).unwrap();
        let handles = CacheHandles::new(Some(&session));
        let common = common(&output);
        let options = PeArgs { pdb: Some(pdb.clone()), ..Default::default() };
        let transaction = OutputTransaction::default();
        let diagnostics = Diagnostics::default();
        let context = bald_input_load::InputContext::new(&storage, handles.recorder(), false, false, None);
        record(&context, handles.commit(), &request(&common, &transaction, &options, &diagnostics));
        change(&pdb);
        bald_test_support_par::par(|par| context.run_before_cache(par));
        assert_eq!(dir.path().join("cache.pe-outputs").exists(), recorded);
    }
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
