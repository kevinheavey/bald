//! The two frontends deliberately disagree on malformed escapes and
//! scalar values. Check both emitted bytes and retained diagnostics.
use bald_args_diagnostics::Diagnostics;
use bald_args_package_metadata::{check_package_metadata, descriptor, parse_package_metadata};

fn main() {
    let mut cases = 0;
    for digits in [b"0123456789abcdef".as_slice(), b"0123456789ABCDEF".as_slice()] {
        for value in 0..256usize {
            let token = [b'%', digits[value >> 4], digits[value & 15]];
            let text = std::str::from_utf8(&token).unwrap();
            let raw = descriptor(text, true).unwrap();
            assert_eq!(raw.len(), 1);
            assert_eq!(raw[0], value as u8);
            assert_eq!(descriptor(text, false).unwrap().as_slice(), text.as_bytes());
            cases += 1;
        }
    }
    assert_eq!(descriptor("α%00ß%ff%2f", true).unwrap().as_slice(), b"\xce\xb1\0\xc3\x9f\xff/".as_slice());
    for (bad, pos) in
        [("%", 0), ("%1", 0), ("%ga", 0), ("%0g", 0), ("%C3%z1", 3), ("é%a", 2), ("x%%1", 1), ("a%80%", 4)]
    {
        let reason = descriptor(bad, true).unwrap_err().to_string();
        assert_eq!(reason, format!("--package-metadata: invalid percent escape at byte {pos}"));
    }
    for good in ["{}", "[]", " \t null\r\n", r#"{"s":"\uD83D\uDE00","t":false,"u":[-2.3e-8,true]}"#, "\"Ω\""] {
        assert!(check_package_metadata(good).is_ok());
    }
    for bad in ["", "{}[]", "[1,]", "{\"s\":}", "01", "1.", "-", "1e+", "\"line\nbreak\"", "\"\\uD800\""] {
        assert!(check_package_metadata(bad).is_err());
    }
    let nested = format!("{}0{}", "[".repeat(256), "]".repeat(256));
    assert!(check_package_metadata(&nested).is_ok());
    assert!(check_package_metadata(&format!("[{nested}]")).is_err());
    let d = Diagnostics::default();
    d.retain_warnings();
    assert!(parse_package_metadata("", true, &d).unwrap().is_none());
    assert!(parse_package_metadata("%", true, &d).is_err());
    assert_eq!(parse_package_metadata("%ff", true, &d).unwrap().as_deref(), Some("%ff"));
    assert_eq!(parse_package_metadata("%7b%7D%00junk", false, &d).unwrap().as_deref(), Some("{}"));
    let gnu = "%[lbrace]%[quot]x%[quot]:1%[comma]%[space]%[quot]y%[quot]:2%[rbrace]";
    assert_eq!(parse_package_metadata(gnu, false, &d).unwrap().as_deref(), Some(r#"{"x":1, "y":2}"#));
    assert_eq!(d.warnings(), 0);
    for bad in ["%ff", "[1,]", "4"] {
        assert!(parse_package_metadata(bad, false, &d).unwrap().is_none());
    }
    let warnings = d.take_retained_warnings();
    assert_eq!(d.warnings(), 3);
    assert_eq!(warnings.len(), 3);
    assert_eq!(warnings[0], "--package-metadata is not valid UTF-8; ignoring");
    assert_eq!(warnings[1], "--package-metadata is not valid JSON; ignoring");
    assert_eq!(warnings[2], "--package-metadata needs an object/array; ignoring");
    println!("metadata escapes={cases} malformed=8 json=17 warnings=3");
}
