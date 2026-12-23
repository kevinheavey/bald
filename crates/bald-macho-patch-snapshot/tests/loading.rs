use bald_binary_read::endian::{ByteOrder, Le};
use bald_macho_patch_snapshot::loading::Loading;
use bald_macho_types::{CPU_TYPE_ARM64, LC_SEGMENT_64, MH_MAGIC_64, MH_OBJECT};

fn object() -> Vec<u8> {
    let mut data = vec![0; 32 + 72 + 80 + 16];
    for (at, word) in [
        (0, MH_MAGIC_64),
        (4, CPU_TYPE_ARM64 as u32),
        (12, MH_OBJECT),
        (16, 1),
        (20, 152),
        (32, LC_SEGMENT_64),
        (36, 152),
        (96, 1),
    ] {
        Le::put_at::<u32>(&mut data, at, word);
    }
    data[104..110].copy_from_slice(b"__data");
    data
}

#[test]
fn loading_proof_ignores_body_and_geometry_but_observes_forced_roots() {
    let mut data = object();
    let ordinary = Loading::of(&data).unwrap();
    data[184] = 42;
    Le::put_at(&mut data, 136, 100u64); // input address
    Le::put_at(&mut data, 144, 200u64); // input size
    assert_eq!(Loading::of(&data), Some(ordinary));
    data[104..120].fill(0);
    data[104..114].copy_from_slice(b"__cfstring");
    let cfstring = Loading::of(&data).unwrap();
    assert!(cfstring.objc);
    assert_ne!(cfstring, ordinary);
    data[4] ^= 1;
    assert_ne!(Loading::of(&data), Some(cfstring));
}

#[test]
fn only_classes_categories_and_swift_code_force_a_member() {
    let mut data = object();
    for (segment, section, forced) in [
        ("__DATA", "__objc_imageinfo", false),
        ("__DATA", "__cfstring", false),
        ("__DATA", "__swift5_types", false),
        ("__DATA", "__objc_classlist", true),
        ("__DATA_CONST", "__objc_catlist", true),
        ("__TEXT", "__swift5_types", true),
    ] {
        data[104..136].fill(0);
        data[104..104 + section.len()].copy_from_slice(section.as_bytes());
        data[120..120 + segment.len()].copy_from_slice(segment.as_bytes());
        let loading = Loading::of(&data).unwrap();
        assert_eq!(loading.forced, forced, "{segment},{section}");
        let mut other = loading;
        other.forced = !forced;
        assert!(loading.same_loose(other));
    }
}

#[test]
fn malformed_loading_commands_do_not_certify_a_patch() {
    let data = object();
    for end in 0..184 {
        assert_eq!(Loading::of(&data[..end]), None, "truncated at {end}");
    }
    for (at, value) in [(16, 2), (36, 0), (36, u32::MAX), (96, 2)] {
        let mut bad = data.clone();
        Le::put_at::<u32>(&mut bad, at, value);
        assert_eq!(Loading::of(&bad), None, "field {at} = {value}");
    }
}
