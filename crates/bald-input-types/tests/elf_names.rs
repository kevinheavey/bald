use bald_input_types::{is_eh_frame_section, split_default_version};

#[test]
fn default_versions_split_at_the_first_double_marker() {
    for name in [b"".as_slice(), b"base", b"base@", b"base@V", b"base@older@V"] {
        assert_eq!(split_default_version(name), None);
    }
    for (name, base, version) in [
        (b"base@@V".as_slice(), b"base".as_slice(), b"V".as_slice()),
        (b"base@part@@V", b"base@part", b"V"),
        (b"base@@V@@later", b"base", b"V@@later"),
        (b"@@", b"", b""),
        (b"base@@@V", b"base", b"@V"),
    ] {
        assert_eq!(split_default_version(name), Some((base, version)));
    }
}

#[test]
fn unwind_inputs_accept_a_dot_suffix_only() {
    for name in [b".eh_frame".as_slice(), b".eh_frame.", b".eh_frame.v2"] {
        assert!(is_eh_frame_section(name));
    }
    for name in [b".eh_frame_hdr".as_slice(), b".eh_frame2", b".debug_frame", b".eh_fram"] {
        assert!(!is_eh_frame_section(name));
    }
}
