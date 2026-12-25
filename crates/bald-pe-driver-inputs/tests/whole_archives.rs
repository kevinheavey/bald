use bald_pe_driver_inputs::{InputMode, expand_whole_archives};
use bald_test_support_codecs::fixtures::archive_member;
use std::path::{Path, PathBuf};

/// `/LTCG` splits a library with `/GL` members into the members C2 chose,
/// loaded whole, and the rest, which must still be searched. A library named
/// twice with the same contents has nothing left to offer.
#[test]
fn a_library_is_loaded_whole_only_if_nothing_else_has_its_name() {
    let library = |name: &str| {
        let mut bytes = b"!<arch>\n".to_vec();
        archive_member(&mut bytes, name, &[0x64, 0x86, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
        bytes
    };
    let (chosen, rest) = (library("chosen.obj/"), library("rest.obj/"));
    for (other, searched) in [(&rest, true), (&chosen, false)] {
        let mut paths = vec![PathBuf::from("mixed.lib"); 2];
        let mut datas = vec![other.as_slice(), chosen.as_slice()];
        let modes = vec![InputMode::default(), InputMode { whole: true, ..InputMode::default() }];
        let mut origins = Default::default();
        bald_test_support_par::par(|par| {
            expand_whole_archives(
                par,
                &mut paths,
                &mut datas,
                modes,
                (&mut origins, &mut Default::default(), &mut Default::default()),
                &mut Vec::new(),
                |_| unreachable!(),
            )
        })
        .unwrap();
        assert_eq!(datas.len(), 3);
        assert_eq!(origins.contains_key(Path::new("mixed.lib")), !searched);
        assert!(origins.contains_key(Path::new("mixed.lib(chosen.obj)")));
    }
}
