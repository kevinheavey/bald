#![cfg(kani)]

use bald_args_build_id::{Request, Selection, StyleError};
use bald_args_elf::BuildId;
use bald_args_elf_formats::BuildIdHash;

// Supply every previous selection class, including owned payloads that must be discarded.
fn previous() -> Selection {
    match kani::any_where(|i: &u8| *i < 6) {
        0 => Selection::Disabled,
        1 => Selection::Selected(BuildId::Hash(BuildIdHash::Fast)),
        2 => Selection::Selected(BuildId::Hex(vec![kani::any()])),
        3 => Selection::Selected(BuildId::Uuid(Box::new(kani::any()))),
        4 => Selection::IgnoredStyle,
        _ => Selection::Invalid(StyleError::Unknown("old".into())),
    }
}

#[kani::proof]
#[kani::unwind(24)]
fn build_id_replacement() {
    let mut selected = previous();
    let lld = kani::any();
    let option = kani::any_where(|i: &u8| *i < 9);
    match option {
        0 => selected.apply(Request::Disable, lld),
        1 => selected.apply(Request::DefaultStyle, lld),
        2 => selected.apply(Request::Style("none"), lld),
        3 => selected.apply(Request::Style("tree"), lld),
        4 => selected.apply(Request::Style("md5"), lld),
        5 => selected.apply(Request::Style("fast"), lld),
        6 => selected.apply(Request::Style("sha256"), lld),
        7 => selected.apply(Request::Style("bad"), lld),
        _ => selected.apply(Request::Style("sha1"), lld),
    }
    assert_eq!(matches!(selected, Selection::IgnoredStyle), option == 7 && !lld);
    let resolved = selected.resolve();
    if option == 7 && lld {
        assert!(matches!(resolved, Err(StyleError::Unknown(s)) if &*s == "bad"));
    } else {
        let length = match option {
            1 | 3 | 8 => Some(20),
            4 => Some(16),
            5 => Some(8),
            6 => Some(32),
            _ => None,
        };
        assert!(resolved.is_ok());
        let selected_hash = match resolved.ok().flatten() {
            Some(BuildId::Hash(style)) => Some(style as usize),
            None => None,
            _ => panic!("expected a hash descriptor"),
        };
        assert_eq!(selected_hash, length);
    }
}

#[kani::proof]
#[kani::unwind(8)]
fn build_id_hex_replacement() {
    let mut selected = previous();
    let lld = kani::any();
    selected.apply(Request::Style("0xabc"), lld);
    assert_eq!(matches!(selected, Selection::IgnoredStyle), !lld);
    match (lld, selected.resolve()) {
        (false, Ok(None)) => {}
        (true, Ok(Some(BuildId::Hex(bytes)))) => {
            assert!(matches!(&bytes[..], [0xab, 0x0c]));
        }
        _ => panic!("unexpected outcome for odd-length hex"),
    }
    let mut selected = previous();
    selected.apply(Request::Style("0xab:cd"), lld);
    match (lld, selected.resolve()) {
        (false, Ok(Some(BuildId::Hex(bytes)))) => {
            assert!(matches!(&bytes[..], [0xab, 0xcd]));
        }
        (true, Err(StyleError::InvalidHex(_))) => {}
        _ => panic!("unexpected outcome for separated hex"),
    }
}

#[allow(dead_code, reason = "called through kani::stub")]
fn entropy(bytes: &mut [u8]) -> Result<(), getrandom::Error> {
    if kani::any() {
        bytes.copy_from_slice(&kani::any::<[u8; 16]>());
        Ok(())
    } else {
        Err(getrandom::Error::UNSUPPORTED)
    }
}

#[kani::proof]
#[kani::stub(getrandom::fill, entropy)]
#[kani::unwind(24)]
fn build_id_uuid_replacement() {
    let mut selected = previous();
    selected.apply(Request::Style("uuid"), kani::any());
    match selected.resolve() {
        Ok(Some(BuildId::Uuid(_))) => {
            kani::cover!(true, "UUID descriptor selected");
        }
        Err(StyleError::Entropy(_)) => {
            kani::cover!(true, "entropy failure reported");
        }
        _ => panic!("a UUID request retained another outcome"),
    }
}
