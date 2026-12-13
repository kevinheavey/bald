use bald_pe_guid_policy::fingerprint;
use bald_pe_write_plan::PeOptions;
#[test]
fn values_with_equal_coff_low_words_have_distinct_image_policies() {
    let mut opts = PeOptions { command_absolute_values: vec![0x140002000], ..PeOptions::default() };
    let first = fingerprint(&opts);
    opts.command_absolute_values[0] = 0x240002000;
    assert_ne!(first, fingerprint(&opts));
    opts.command_absolute_values[0] = u64::MAX;
    assert_ne!(first, fingerprint(&opts));
}

#[test]
fn output_directory_does_not_change_debug_identity() {
    let mut opts =
        PeOptions { type_server_dir: Some("live".into()), pdb_path: Some("prog.pdb".into()), ..PeOptions::default() };
    let first = fingerprint(&opts);
    opts.type_server_dir = Some("scratch".into());
    assert_eq!(first, fingerprint(&opts));
    opts.pdb_path = Some("different.pdb".into());
    assert_ne!(first, fingerprint(&opts));
}

#[test]
fn gnu_identity_ignores_pdb_module_paths_but_keeps_the_recorded_pdb_path() {
    let mut opts = PeOptions {
        gnu_ld: true,
        pdb_path: Some("app.pdb".into()),
        pdb_names: Some(vec![("/one/m.o".into(), "/one/m.o".into())]),
        ..PeOptions::default()
    };
    let before = bald_pe_guid_policy::fingerprint(&opts);
    opts.pdb_names = Some(vec![("/two/deeper/m.o".into(), "/two/deeper/m.o".into())]);
    assert_eq!(before, bald_pe_guid_policy::fingerprint(&opts));
    opts.pdb_path = Some("other.pdb".into());
    assert_ne!(before, bald_pe_guid_policy::fingerprint(&opts));
    opts.gnu_ld = false;
    let before = bald_pe_guid_policy::fingerprint(&opts);
    opts.pdb_names = None;
    assert_ne!(before, bald_pe_guid_policy::fingerprint(&opts));
}

#[test]
fn image_flags_affect_identity_but_side_outputs_do_not() {
    let mut opts = PeOptions::default();
    let default = fingerprint(&opts);
    opts.no_map_demangle = true;
    opts.skip_export_metadata = true;
    assert_eq!(default, fingerprint(&opts));

    opts.disable_runtime_pseudo_reloc = true;
    assert_ne!(default, fingerprint(&opts));
    opts.disable_runtime_pseudo_reloc = false;
    opts.no_call_graph_profile_sort = true;
    assert_ne!(default, fingerprint(&opts));
    opts.no_call_graph_profile_sort = false;
    opts.image.large_address_aware = false;
    assert_ne!(default, fingerprint(&opts));
}

#[test]
fn build_id_policy_preserves_full_and_incremental_fingerprints() {
    use bald_pe_guid::codec::{PolicyDigest, split_policy};
    use bald_pe_write_types::BuildId;
    // Recorded before merging the presence flag and optional GUID.
    for (build_id, bytes) in [
        (BuildId::Disabled, [213, 59, 79, 7, 153, 2, 94, 223, 191, 27, 151, 121, 26, 68, 10, 96]),
        (BuildId::Hashed, [15, 30, 151, 176, 220, 11, 45, 230, 94, 178, 170, 241, 207, 215, 156, 202]),
        (BuildId::Fixed([0xa5; 16]), [236, 133, 54, 152, 50, 68, 166, 4, 93, 227, 141, 174, 186, 107, 72, 34]),
    ] {
        let opts = PeOptions { build_id, ..Default::default() };
        let digest = fingerprint(&opts);
        assert_eq!(digest, PolicyDigest(bytes));
        let records = bald_pe_guid_policy::records(Some(&[]), &opts).unwrap();
        let (_, decoded) = split_policy(&records).unwrap();
        assert_eq!(decoded, Some(digest));
    }
}
