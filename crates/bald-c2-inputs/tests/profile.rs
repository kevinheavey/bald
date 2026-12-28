use bald_c2_inputs::Inputs;

#[test]
fn profiles_are_typed_singleton_records_in_full_bc26_links() {
    let good = b"BC26\x64\x86\0\0QiC:\\Training Data.pgd\0!";
    assert_eq!(
        Inputs::parse(good).unwrap().profile.map(|(m, p)| (m.tag(), p)),
        Some((b'i', "C:\\Training Data.pgd".into()))
    );
    for bad in [
        b"BC25\x64\x86\0\0QiP\0!".as_slice(),
        b"BC26\x64\x86\0\x02QiP\0!",
        b"BC26\x64\x86\x04\0QiP\0!",
        b"BC26\x64\x86\x06\0QiP\0!",
        b"BC26\x64\x86\0\0Qi\xff\0!",
        b"BC26\x64\x86\0\0QiP\0QoP\0!",
        b"BC26\x64\x86\0\0QxP\0!",
        b"BC26\x64\x86\0\0Qf\0!",
        b"BC26\x64\x86\0\0QoP!",
    ] {
        assert!(Inputs::parse(bad).is_err());
    }
}

#[test]
fn incremental_profile_use_excludes_training() {
    for tag in b"oauif" {
        let mut input = *b"BC26\x64\x86\0\x22QoP\0!";
        input[9] = *tag;
        if matches!(tag, b'i' | b'f') {
            assert!(Inputs::parse(&input).is_err());
        } else {
            let args = Inputs::parse(&input).unwrap();
            assert!(args.incremental && args.omit_types);
            assert_eq!(args.profile.unwrap().0.tag(), *tag);
        }
    }
}
