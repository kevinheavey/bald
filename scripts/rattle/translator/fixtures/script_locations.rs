//! Follow a raw symbol from the parser through the location cache
//! and the command-line alias tables. The latter accept UTF-8 only.
use bald_args_script_aliases::implicit_assignments;
use bald_script_locations::{gnu_sectioned, is_location};

fn sample(lld: bool, quoted: bool, byte: u8) -> bool {
    let name = [b's', b'_', byte, b'X'];
    let mut key = Vec::new();
    if quoted {
        key.push(b'"');
    }
    key.extend_from_slice(&name);
    if quoted {
        key.push(b'"');
    }
    let mut src = b"SECTIONS { .s : { *(.text) INSIDE = .; } ".to_vec();
    src.extend_from_slice(&key);
    src.extend_from_slice(b" = .; FOLLOW = ");
    src.extend_from_slice(&key);
    src.extend_from_slice(b" + 4; DISTANCE = FOLLOW - INSIDE; INDIRECT = CLI_ARG + 2; }");
    let parsed = match bald_script_parse::parse_linking_bytes_for(&src, None, false, lld) {
        Err(error) => {
            if quoted {
                assert_eq!(byte, b'"');
            }
            println!("reject {lld} {quoted} {byte} {:?}", error.to_string());
            return false;
        }
        Ok(v) => v,
    };
    drop(src);
    let sections = parsed.sections.unwrap();
    // Trigger either lookup first, then repeat with the cache populated.
    if byte & 1 == 0 {
        assert_eq!(gnu_sectioned(&sections, b"INSIDE"), !lld);
    }
    assert!(is_location(&sections, &name));
    assert!(!gnu_sectioned(&sections, &name));
    assert_eq!(gnu_sectioned(&sections, b"INSIDE"), !lld);
    assert!(!is_location(&sections, b"INSIDE"));
    assert!(!is_location(&sections, b"DISTANCE"));
    let follows = is_location(&sections, b"FOLLOW");
    // An unquoted name may be one token on the left of an assignment
    // but split at an arithmetic operator inside an expression.
    let operator = matches!(byte, b'+' | b'-') || lld && matches!(byte, b'*' | b'/' | b'^');
    assert_eq!(follows, quoted || !operator);

    let text = String::from_utf8_lossy(&name).into_owned();
    let exact = byte < 128;
    assert_eq!(is_location(&sections, text.as_bytes()), exact);
    let mut one = vec![("CLI_ARG".to_owned(), text.clone())];
    let direct = implicit_assignments(Some(&sections), &mut one);
    assert_eq!(direct.len(), exact as usize);
    assert_eq!(one.is_empty(), exact);
    let mut chain = vec![
        ("CLI_ARG".to_owned(), "HOP".to_owned()),
        ("HOP".to_owned(), text),
        ("UNREAD".to_owned(), "INSIDE".to_owned()),
    ];
    let promoted = implicit_assignments(Some(&sections), &mut chain);
    assert_eq!(promoted.len(), if exact { 2 } else { 0 });
    assert_eq!(chain.len() + promoted.len(), 3);
    if exact {
        assert_eq!(promoted[0].name.as_bytes(), b"HOP");
        assert_eq!(promoted[1].name.as_bytes(), b"CLI_ARG");
        assert_eq!(chain[0].0, "UNREAD");
    }
    let mut cycle = vec![("CLI_ARG".to_owned(), "BACK".to_owned()), ("BACK".to_owned(), "CLI_ARG".to_owned())];
    let before = cycle.clone();
    assert!(implicit_assignments(Some(&sections), &mut cycle).is_empty());
    assert_eq!(cycle, before);
    assert!(is_location(&sections, &name));
    println!("symbol {lld} {quoted} {name:?} {follows} {} {}", direct.len(), promoted.len());
    true
}

fn main() {
    for lld in [false, true] {
        for quoted in [false, true] {
            let mut count = 0;
            for byte in 0..=255u8 {
                count += sample(lld, quoted, byte) as usize;
            }
            assert_eq!(
                count,
                if quoted {
                    255
                } else if lld {
                    71
                } else {
                    70
                }
            );
        }
    }
}
