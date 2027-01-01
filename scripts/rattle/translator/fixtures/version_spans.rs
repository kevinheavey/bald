//! Compare kept and owned scripts after the caller drops the input.
//! The export-list fast path must actually retain the mapped names.
use bald_script_bytes::ScriptText;
use bald_symbol_pattern::text::{Name, Segment, Text};
use bald_version_script::VersionScript;
use bald_version_script_lex::{export_list, tokenize_bytes_for, tokenize_shared};
use memmap2::MmapMut;
use std::sync::Arc;

fn check(input: &[u8], lld: bool, expected: Option<usize>) {
    let mut map = MmapMut::map_anon(input.len()).unwrap();
    map.copy_from_slice(input);
    let mapping = Arc::new(map.make_read_only().unwrap());
    let base = mapping.as_ptr();
    let weak = Arc::downgrade(&mapping);
    let segment = Segment::new(mapping.clone());
    let kept = export_list::parse(&segment, lld);
    assert_eq!(kept.as_ref().map(|(names, _)| names.len()), expected);
    let owned = tokenize_bytes_for(input, lld);
    let shared = tokenize_shared(&segment, lld);
    assert_eq!(shared, owned);
    let tokens = shared.as_ref().map_or(0, Vec::len);
    drop(kept);
    drop(shared);
    drop(segment);
    let by_copy = VersionScript::check_syntax_owned(input.to_vec(), lld);
    let by_span = VersionScript::check_syntax_owned(ScriptText::Mapped(mapping), lld);
    let (first, second) = match (by_copy, by_span) {
        (Ok(first), Ok(second)) => (first, second),
        (Err(a), Err(b)) => {
            assert_eq!(a.to_string(), b.to_string());
            assert!(weak.upgrade().is_none());
            println!("syntax {lld} {tokens} {a}");
            return;
        }
        _ => panic!("different script syntax"),
    };
    assert_eq!(first.bytes(), input);
    assert_eq!(second.bytes().as_ptr(), base);
    match (first.into_script(lld), second.into_script(lld)) {
        (Ok(copy), Ok(span)) => {
            assert_eq!(copy.nodes().len(), span.nodes().len());
            assert!(copy.exact_globals().eq(span.exact_globals()));
            let count = span.exact_globals().count();
            if let Some(expected) = expected {
                assert_eq!(count, expected);
                let live = weak.upgrade().expect("map released with names still live");
                let range = live.as_ptr_range();
                for (name, _, _) in span.exact_globals() {
                    assert!(range.contains(&name.as_ptr()));
                    assert!(name.as_ptr_range().end <= range.end);
                }
            }
            for name in [b"foo".as_slice(), b"x\xff", b"missing", b"_ZN0", b""] {
                assert_eq!(copy.classify_full(name), span.classify_full(name));
            }
            println!("kept {lld} {tokens} {count} {:?} {:?}", span.classify(b"foo"), span.classify(b"x\xff"));
        }
        (Err(a), Err(b)) => {
            assert_eq!(a.to_string(), b.to_string());
            println!("policy {lld} {tokens} {a}");
        }
        _ => panic!("different script validation"),
    }
    assert!(weak.upgrade().is_none());
}

fn spans() {
    let mut map = MmapMut::map_anon(256).unwrap();
    for i in 0..=255u8 {
        map[usize::from(i)] = i;
    }
    let mapping = Arc::new(map.make_read_only().unwrap());
    let weak = Arc::downgrade(&mapping);
    let segment = Arc::new(Segment::new(mapping));
    let mut names = Vec::new();
    for i in 0..=255u8 {
        let at = usize::from(i);
        let text = Text::shared(&segment, at, 1);
        let name = Name::from_mangled(&segment, at, 1);
        assert_eq!(name.is_some(), i.is_ascii_alphanumeric() || b"_$.".contains(&i));
        assert_eq!(Name::from_ascii(text.clone()).is_some(), i.is_ascii());
        assert_eq!(text.as_ptr(), segment.bytes()[at..].as_ptr());
        names.push(text);
    }
    drop(segment);
    for (i, text) in names.into_iter().enumerate() {
        assert!(weak.upgrade().is_some());
        let expected = [i as u8];
        assert_eq!(text.into_vec(), expected);
    }
    assert!(weak.upgrade().is_none());
}

fn main() {
    spans();
    let mut large = b"{ global:\n".to_vec();
    let count = 32768;
    for i in 0..count {
        large.extend_from_slice(format!("_ZN{i}_abcdefghijklmnopqrstuvwxy;\n").as_bytes());
    }
    large.extend_from_slice(b"local: *; };");
    assert!(large.len() >= 1 << 20);
    for lld in [false, true] {
        check(b"{ global: foo; bar; local: *; };", lld, Some(2));
        check(b"{ global: _ZN0; a$b; foo; };", lld, Some(3));
        check(b"{ global: /* comment */ foo; };", lld, None);
        check(b"{ global: f*; x?; };", lld, None);
        check(b"{ global: \"foo*\"; \"x\xff\"; };", lld, None);
        check(b"V1 { global: foo; }; V2 { global: bar; } V1;", lld, None);
        check(b"V1 {}; V1 {};", lld, None);
        check(b"{ global: [a-; };", lld, None);
        check(b"{ global: \"foo; };", lld, None);
        check(&large, lld, Some(count));
    }
}
