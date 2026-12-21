use bald_input_fingerprint::archive::{member_hash, members};
use bald_input_fingerprint::{WIDE, probe_hash, probe_hash_in};

#[test]
fn an_archive_is_told_from_one_that_differs_anywhere() {
    let member = |name: &str, size: usize, fill: u8| {
        let mut bytes = format!("{name:<16}{:<12}{:<6}{:<6}{:<8}{size:<10}`\n", 0, 0, 0, 644).into_bytes();
        bytes.extend(std::iter::repeat_n(fill, size));
        bytes.extend(std::iter::repeat_n(b'\n', size & 1));
        bytes
    };
    let mut bytes = b"!<arch>\n".to_vec();
    bytes.extend(member("/", 4097, 1));
    bytes.extend(member("small.o/", 300, 2));
    bytes.extend(member("large.o/", WIDE + 9, 3));
    bytes.extend(member("last.o/", 16 << 20, 4));
    let hash = probe_hash(&bytes);
    let noted = members(&bytes, hash).unwrap();
    assert_eq!(noted.len(), 4);
    let owner = std::thread::current().id();
    bald_execution::set_explicit_workers(Some(1));
    let serial = bald_input_fingerprint::probe_hash_with_members(&bytes, &|_| {
        assert_eq!(std::thread::current().id(), owner);
        None
    });
    bald_execution::set_explicit_workers(None);
    assert_eq!(serial, hash);
    assert_eq!(members(&bytes, serial).as_deref(), Some(noted.as_ref()));
    for workers in [1, 4] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        let other = bytes.clone();
        let pooled = bald_test_support_par::install(&pool, |par| probe_hash_in(par, &other));
        assert_eq!(pooled, hash);
        assert_eq!(members(&other, pooled).as_deref(), Some(noted.as_ref()));
    }
    for &(start, size, of) in noted.iter() {
        assert_eq!(of, probe_hash(&bytes[start..start + size]));
    }
    assert!(members(&bytes, hash ^ 1).is_none());
    {
        let member = member_hash(&bytes, hash);
        for &(start, size, of) in noted.iter() {
            assert_eq!(member(&bytes[start..start + size]), of);
        }
        assert_eq!(member(&bytes[9..20]), probe_hash(&bytes[9..20]));
    }
    assert_eq!(hash, probe_hash(&bytes.clone()));
    // A header's byte, a member's, the padding after one, the last.
    let padding = 8 + 60 + 4097;
    for at in [3, 20, 8 + 60, padding, padding + 61 + 300 + 60 + WIDE, bytes.len() - 1] {
        bytes[at] ^= 0x40;
        assert_ne!(probe_hash(&bytes), hash, "{at}");
        bytes[at] ^= 0x40;
    }
    assert_ne!(probe_hash(&bytes[..bytes.len() - 1]), hash);
    // Bytes that are no archive's hash as any wide input's do.
    bytes[8 + 58] = b'?';
    assert_ne!(probe_hash(&bytes), hash);
    assert!(members(&bytes, probe_hash(&bytes)).is_none());
}
