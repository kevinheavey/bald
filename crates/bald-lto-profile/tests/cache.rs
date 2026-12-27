use bald_llvm_lto_types::Profiles;
use bald_lto_profile::namespace;

#[test]
fn profile_contents_and_generation_mode_change_the_codegen_cache() {
    let root = tempfile::tempdir().unwrap();
    let path = root.path().join("same.profdata");
    std::fs::write(&path, b"one profile").unwrap();
    let profile = Profiles { sample: Some(path.clone()), ..Default::default() };
    let first = namespace(root.path(), &profile).unwrap();
    assert_eq!(first, namespace(root.path(), &profile).unwrap());
    std::fs::write(&path, b"two profile").unwrap();
    assert_ne!(first, namespace(root.path(), &profile).unwrap());
    let cs = Profiles { cs_profile: Some(path.clone()), ..Default::default() };
    assert_ne!(first, namespace(root.path(), &cs).unwrap());
    let generation =
        Profiles { generate_cs: true, cs_profile: Some(root.path().join("not-created.profraw")), ..Default::default() };
    assert!(namespace(root.path(), &generation).is_ok());
    assert_ne!(namespace(root.path(), &cs).unwrap(), namespace(root.path(), &generation).unwrap());
}

#[test]
fn prepared_profiles_track_changed_inputs_but_leave_runtime_outputs_alone() {
    let root = tempfile::tempdir().unwrap();
    let prepare = |bytes: &'static [u8]| {
        let mut profile = Profiles {
            sample: Some("sample".into()),
            generate_cs: true,
            cs_profile: Some("run.profraw".into()),
            ..Default::default()
        };
        bald_lto_profile::prepare(
            &mut profile,
            |p| root.path().join(p),
            |p| {
                assert_eq!(p, root.path().join("sample"));
                Ok(bytes)
            },
        )
        .unwrap();
        assert_eq!(profile.cs_profile.as_deref(), Some(std::path::Path::new("run.profraw")));
        namespace(root.path(), &profile).unwrap()
    };
    assert_eq!(prepare(b"one"), prepare(b"one"));
    assert_ne!(prepare(b"one"), prepare(b"two"));
}
