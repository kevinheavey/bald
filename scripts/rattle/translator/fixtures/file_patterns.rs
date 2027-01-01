//! Compare archive splitting, exact native identities and exclusion
//! wildcards. Two inputs can have identical lossy names but different bytes.
use bald_input_origin::{Origin, Source, native};
use bald_script_file_match::FilePattern;

fn sample(text: &[u8], names: &[Source<'_>]) -> usize {
    let mut rejected = 0;
    for lld in [false, true] {
        for quoted in [false, true] {
            for exclusion in [false, true] {
                let parsed = if exclusion {
                    FilePattern::parse_exclusion(text, lld, quoted)
                } else {
                    FilePattern::parse_bytes_for(text, lld, quoted)
                };
                match parsed {
                    Ok(pattern) => {
                        let mut selected = 0u64;
                        for &name in names {
                            selected = selected * 4
                                + 2 * u64::from(pattern.matches(name))
                                + u64::from(pattern.matches_exclusion(name));
                        }
                        let literal = pattern.named_file_bytes();
                        let identity = pattern.named_identity();
                        println!("{selected:x} {} {literal:?} {identity:?}", pattern.is_any());
                    }
                    Err(error) => {
                        println!("error {error:?}");
                        rejected += 1;
                    }
                }
            }
        }
    }
    rejected
}

fn main() {
    let base = Origin::default();
    let raw = String::from("�.o");
    let decoy = raw.clone();
    let archive = String::from("d/�.a(�.o)");
    let thin = archive.clone();
    let bytes = b"d/\xff.a(\xfe.o)";
    let a = native::register(&raw, b"\xff.o".to_vec(), 0);
    let b = native::register(&archive, bytes.to_vec(), 5);
    let c = native::register_thin_member(&thin, bytes.to_vec(), 5, b"other/\xfe.o".to_vec());
    let names = [
        base.source(""),
        base.source("a.o"),
        base.source("dir/a.o"),
        base.source("*.o"),
        base.source("x.a(a.o)"),
        base.with_archive_name_len(3).source("x.a(a.o)"),
        base.with_archive_name_len(3).source("x.a(dir/a.o)"),
        base.source("x.a:a.o"),
        base.with_archive_name_len(3).source("x.a(truncated"),
        base.source("c:\\a.o"),
        base.with_native(true).source(&raw),
        base.with_native(true).source(&decoy),
        base.with_native(true).with_archive_name_len(7).source(&archive),
        base.with_native(true).with_archive_name_len(7).source(&thin),
    ];
    let mut exact = FilePattern::parse_bytes(b"\xff.o");
    assert!(exact.matches(names[10]));
    assert!(!exact.matches(names[11]));
    exact.bind_registration(vec![names[11].buffer_key()].into());
    assert!(!exact.matches(names[10]));
    assert!(exact.matches(names[11]));
    let mut errors = 0;
    let patterns: &[&[u8]] = &[
        b"",
        b"*",
        b"*.o",
        b"a.o",
        b"*/a.o",
        b"\\*.o",
        b"[a-z].o",
        b"[!x]*",
        b"[[:alpha:]].o",
        b"[",
        b"x[",
        b"[z-a]",
        b"\\",
        b":",
        b":*.o",
        b"*.a:",
        b"x.a:a.o",
        b"x.a:*/a.o",
        b"x.a\\:a.o",
        b"d/\xff.a:\xfe.o",
        b"*.a:\xfe.o",
        b"other/\xfe.o",
        b"\x00*.o",
        "�.o".as_bytes(),
    ];
    for &pat in patterns {
        errors += sample(pat, &names);
    }
    for byte in 0..=255 {
        errors += sample(&[byte, b'.', b'o'], &names);
    }
    assert_eq!(errors, 10);
    drop((a, b, c));
    assert!(native::get(&raw).is_none());
    assert!(native::get(&archive).is_none());
    assert!(native::get(&thin).is_none());
}
