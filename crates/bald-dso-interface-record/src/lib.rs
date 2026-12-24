//! How a relink cache keeps the interface of each shared library a link read: one reserved
//! missing-path record a library, beside the notes that hold its size, times and content hash.
//!
//! A link says first which facts about its libraries it may have used ([`says`]). A cache without that
//! word keeps no interface, and any change to a library is then a full link.
use bald_dso_interface::Detail;
use bald_input_cache_notes::null_only::{self, INTERFACE_RAW, INTERFACE_RECORD};

/// The link's word on `detail`, as a raw name for `note_miss`.
pub fn says(detail: Detail) -> Vec<u8> {
    [INTERFACE_RAW, letter(detail).as_bytes()].concat()
}

/// The raw name by which a link says that it read a shared library's bytes as something else, such as
/// `-b binary` data: no interface of any library may stand for them.
pub fn refuses() -> Vec<u8> {
    [INTERFACE_RAW, b"x"].concat()
}

fn letter(detail: Detail) -> &'static str {
    match detail {
        Detail::All => "a",
        Detail::Ordinary => "o",
    }
}

/// The detail that a link's records allow, which are taken out of `misses`. None if they allow none, or
/// if an LTO plugin read the inputs too.
pub fn take_word(misses: &mut Vec<String>) -> Option<Detail> {
    let (mut refused, mut detail) = (false, None);
    misses.retain(|miss| {
        refused |= null_only::is_marker(miss);
        let Some(word) = miss.strip_prefix(INTERFACE_RECORD) else { return true };
        // `note_miss` spells what it is given in hexadecimal digits.
        match word {
            "61" => detail = Some(Detail::All),
            "6f" if detail != Some(Detail::All) => detail = Some(Detail::Ordinary),
            "6f" => {}
            _ => refused = true,
        }
        false
    });
    detail.filter(|_| !refused)
}

/// The record of the library that the notes call `path`.
pub fn record(path: &str, detail: Detail, hash: u128) -> String {
    format!("{INTERFACE_RECORD}{}{hash:032x}{path}", letter(detail))
}

/// The library a record names, and its interface.
pub fn parse(record: &str) -> Option<(&str, Detail, u128)> {
    let rest = record.strip_prefix(INTERFACE_RECORD)?;
    let detail = match rest.get(..1)? {
        "a" => Detail::All,
        "o" => Detail::Ordinary,
        _ => return None,
    };
    let digits = rest.get(1..33).filter(|digits| digits.bytes().all(|digit| digit.is_ascii_hexdigit()))?;
    Some((rest.get(33..).filter(|path| !path.is_empty())?, detail, u128::from_str_radix(digits, 16).ok()?))
}

/// Whether a library at `path` is the system's rather than the build's. Those change with the system,
/// not with an edit: hashing them in each link that writes a cache would not pay.
pub fn is_system(path: &str) -> bool {
    ["/usr/", "/lib/", "/lib32/", "/lib64/", "/libx32/", "/nix/store/", "/gnu/store/"]
        .iter()
        .any(|directory| path.starts_with(directory))
        && !path.contains("/../")
}

/// Whether `data` starts as an ELF shared object of either byte order does.
pub fn is_shared_object(data: &[u8]) -> bool {
    data.starts_with(b"\x7fELF")
        && matches!((data.get(5), data.get(16..18)), (Some(1), Some([3, 0])) | (Some(2), Some([0, 3])))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn noted(raw: &[u8]) -> String {
        format!("\0{}", raw.iter().map(|byte| format!("{byte:02x}")).collect::<String>())
    }

    #[test]
    fn a_record_gives_back_what_it_was_made_of() {
        for (path, detail, hash) in [("libé.so", Detail::All, 0), ("/a/b.so", Detail::Ordinary, u128::MAX)] {
            let record = record(path, detail, hash);
            assert!(null_only::is_reserved(&record));
            assert_eq!(parse(&record), Some((path, detail, hash)));
        }
        let whole = record("a.so", Detail::All, 7);
        for cut in 0..INTERFACE_RECORD.len() + 34 {
            assert_eq!(parse(&whole[..cut]), None, "{cut}");
        }
        assert_eq!(parse(&whole.replace("000", "00+")), None);
    }

    #[test]
    fn a_link_allows_the_most_careful_detail_it_named() {
        let word = |raw: &[&[u8]]| {
            let mut misses: Vec<String> = raw.iter().map(|raw| noted(raw)).chain(["lost.a".into()]).collect();
            let detail = take_word(&mut misses);
            assert_eq!(misses.last().unwrap(), "lost.a");
            assert!(!misses.iter().any(|miss| miss.starts_with(INTERFACE_RECORD)));
            detail
        };
        let (all, ordinary, refuses) = (says(Detail::All), says(Detail::Ordinary), refuses());
        assert_eq!(word(&[]), None);
        assert_eq!(word(&[&ordinary]), Some(Detail::Ordinary));
        assert_eq!(word(&[&ordinary, &all]), Some(Detail::All));
        assert_eq!(word(&[&all, &ordinary]), Some(Detail::All));
        assert_eq!(word(&[&refuses, &ordinary]), None);
        assert_eq!(word(&[&ordinary, null_only::RAW]), None);
    }

    #[test]
    fn only_shared_objects_and_only_the_builds_count() {
        assert!(is_shared_object(b"\x7fELF\x02\x01\x01\0\0\0\0\0\0\0\0\0\x03\0"));
        assert!(is_shared_object(b"\x7fELF\x01\x02\x01\0\0\0\0\0\0\0\0\0\0\x03"));
        assert!(!is_shared_object(b"\x7fELF\x02\x01\x01\0\0\0\0\0\0\0\0\0\x01\0"));
        assert!(!is_shared_object(b"\x7fELF"));
        assert!(is_system("/usr/lib/libc.so.6") && is_system("/lib64/ld.so"));
        assert!(!is_system("/usr/../work/a.so") && !is_system("lib/a.so") && !is_system("/library/a.so"));
    }
}
