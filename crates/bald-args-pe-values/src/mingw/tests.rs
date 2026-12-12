use super::{VersionComponent, set_version};

#[test]
fn component_selection_and_forwarding() {
    for lld in [false, true] {
        let mut pe = bald_args_pe::PeArgs::default();
        let image = pe.header.image_version;
        for (i, option) in [
            "--major-os-version",
            "--minor-os-version",
            "--major-image-version",
            "--minor-image-version",
            "--major-subsystem-version",
            "--minor-subsystem-version",
        ]
        .into_iter()
        .enumerate()
        {
            let component = VersionComponent::parse(option).unwrap();
            assert_eq!(component.option(), option);
            assert_eq!(component.explicit(), 1 << i);
            component.apply(&mut pe, &(i + 10).to_string(), lld).unwrap();
        }
        assert_eq!(pe.header.os_version, (10, 11));
        assert_eq!(pe.header.image_version, if lld { image } else { (12, 13) });
        assert_eq!(pe.header.subsystem_version, (14, 15));
        if lld {
            pe.header.subsystem_version = (7, 1);
            VersionComponent::OsMinor.apply(&mut pe, "", true).unwrap();
            assert_eq!(pe.header.os_version, (10, 0));
            assert_eq!(pe.header.subsystem_version, (7, 1));
            VersionComponent::SubsystemMinor.apply(&mut pe, "", true).unwrap();
            assert_eq!(pe.header.subsystem_version, (7, 0));
        }
        assert!(set_version(&mut pe, "--minor-other-version", "1", lld).is_err());
    }
}
