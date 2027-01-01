//! Exercise the public byte API on actual lexer-owned buffers. A parsed
//! node must survive later edits of the tokens that supplied its names.
use bald_version_script_exact::ExactWords;
use bald_version_script_lex::{Tok, tokenize_bytes_for};
use bald_version_script_parse::{ParseError, Parser};
use bstr::{BStr, BString};

fn view(text: &BString) -> &BStr {
    text.as_ref()
}

fn edit(word: &mut BString, old: u8, byte: u8) -> *const u8 {
    let ptr = view(word).as_ptr();
    let bytes: &mut BStr = word.as_mut();
    assert_eq!(bytes.len(), 3);
    assert_eq!(bytes[1], old);
    bytes[1] = byte;
    assert_eq!(view(word).as_ptr(), ptr);
    assert_eq!(view(word)[1], byte);
    ptr
}

fn replace(tok: &mut Tok, old: u8, byte: u8) -> *const u8 {
    match tok {
        Tok::Literal(word) => edit(word, old, byte),
        Tok::Word(text) => {
            let ptr = text.as_ptr();
            let mut word = BString::from(std::mem::take(text).into_vec());
            assert_eq!(edit(&mut word, old, byte), ptr);
            *text = Vec::<u8>::from(word).into();
            assert_eq!(text.as_ptr(), ptr);
            ptr
        }
        _ => panic!("missing lexer word"),
    }
}

fn take(word: BString, want: &[u8]) {
    let ptr = view(&word).as_ptr();
    let bytes: Vec<u8> = word.into();
    assert_eq!(bytes.as_ptr(), ptr);
    assert_eq!(bytes, want);
}

fn sample(lld: bool, named: bool, byte: u8) {
    let mut src =
        if named { b"\"nXz\" { \"aXz\"; } \"pXz\"; Next {};".to_vec() } else { b"V { \"aXz\"; } P; Next {};".to_vec() };
    let mut tokens = tokenize_bytes_for(&src, lld).unwrap();
    src.fill(0);
    drop(src);
    // Inject the whole byte range at the parser boundary. In particular
    // a quote in a token is data here, not another lexical delimiter.
    let indices: &[usize] = if named { &[0, 5] } else { &[2] };
    let mut slots = Vec::new();
    for &index in indices {
        // Outside the braces GNU skips the quotes and reads a tag.
        assert_eq!(matches!(&tokens[index], Tok::Word(_)), named && !lld);
        slots.push(replace(&mut tokens[index], b'X', byte));
    }
    let result = {
        let words = ExactWords::new(&mut tokens, lld);
        let mut parser = Parser::new(words, false, lld);
        let result = parser.node();
        if result.is_ok() {
            assert!(matches!(parser.peek(), Some(Tok::Word(t)) if t.as_slice() == b"Next"));
        }
        result
    };
    for (pos, &index) in indices.iter().enumerate() {
        assert_eq!(replace(&mut tokens[index], byte, !byte), slots[pos]);
    }
    let fails = !named && lld && byte == b'[';
    assert_eq!(result.is_err(), fails);
    let node = match result {
        Err(ParseError::Malformed(msg)) => {
            println!("malformed {lld} {named} {byte} {msg:?}");
            return;
        }
        Err(ParseError::Unsupported(msg)) => {
            println!("unsupported {lld} {named} {byte} {msg:?}");
            return;
        }
        Ok(node) => node,
    };
    let name = node.name.unwrap();
    let mut parents = node.parents;
    assert_eq!(parents.len(), 1);
    let parent = parents.pop().unwrap();
    if named {
        assert_ne!(view(&name).as_ptr(), slots[0]);
        assert_ne!(view(&parent).as_ptr(), slots[1]);
    }
    drop(tokens);
    if named && lld {
        take(name, &[b'"', b'n', byte, b'z', b'"']);
        take(parent, &[b'"', b'p', byte, b'z', b'"']);
    } else if named {
        take(name, &[b'n', byte, b'z']);
        take(parent, &[b'p', byte, b'z']);
    } else {
        take(name, b"V");
        take(parent, b"P");
    }
    assert_eq!(node.globals.len(), 1);
    let pattern = &node.globals[0];
    let raw = [b'a', if named { b'X' } else { byte }, b'z'];
    if named || !lld || byte >= 128 {
        assert_eq!(pattern.exact_name(), Some(raw.as_slice()));
        assert!(pattern.matches(&raw));
    }
    println!("node {lld} {named} {byte} {:?} {}", pattern.exact_name(), pattern.matches(&raw));
}

fn main() {
    for lld in [false, true] {
        for named in [false, true] {
            for byte in 0..=255u8 {
                sample(lld, named, byte);
            }
        }
    }
}
