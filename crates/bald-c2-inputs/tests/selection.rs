use bald_c2_inputs::{Graph, Inputs, Unit};
use std::rc::Rc;

fn parse(records: &[u8]) -> anyhow::Result<Inputs> {
    Inputs::parse(&[b"BC25\x64\x86\x00\x03".as_slice(), records].concat())
}

#[test]
fn reject_invalid_or_truncated_manifests() {
    for data in [b"".as_slice(), b"!extra", b"Wname\0\x05!", b"N\x00!", b"R\0!", b"Aunterminated!", b"?!"] {
        assert!(parse(data).is_err());
    }
    assert!(Inputs::parse(b"BC24\x64\x86\x00\x03!").is_err());
    assert!(Inputs::parse(b"BC25\x64\x86\x00\x04!").is_err());
}

#[test]
fn archive_selection_drains_new_references_before_fallbacks() {
    let mut inputs = parse(b"Rfirst\0Afirst=second\0!").unwrap();
    for name in ["first", "second", "third"] {
        let mut unit = Unit::default();
        unit.ir = true;
        unit.defines.push(Rc::from(name.as_bytes()));
        inputs.units.push(unit);
    }
    let mut graph = Graph::new(&inputs, false).unwrap();
    assert_eq!(graph.next_member(&inputs.units), Some(0));
    graph.select(0, &inputs.units[0]).unwrap();
    graph.directives(br#" /INCLUDE:"third" "#).unwrap();
    assert_eq!(graph.next_member(&inputs.units), Some(2));
    graph.select(2, &inputs.units[2]).unwrap();
    assert!(graph.next_member(&inputs.units).is_none());
    assert!(graph.selection(&inputs.units).unwrap().is_empty());
}

#[test]
fn search_selected_directives_before_applying_weak_fallbacks() {
    let mut inputs = Inputs::parse(b"BC26\x64\x86\x00\x01Rfoo\0Afoo=alternate\0!").unwrap();
    let mut graph = Graph::new(&inputs, false).unwrap();
    graph.directives(br#" /DEFAULTLIB:"foo lib" "#).unwrap();
    assert!(graph.next_member(&inputs.units).is_none());
    assert_eq!(&graph.take_libraries().unwrap()[9..], b"/DEFAULTLIB:foo lib\0foo\0");
    let extra = parse(b"G\0\x01\0\0\0\x40\0\0\0\x30\0\0\0Dfoo\0!").unwrap();
    graph.extend(&extra.units);
    inputs.units.extend(extra.units);
    assert_eq!(graph.next_member(&inputs.units), Some(0));
    graph.select(0, &inputs.units[0]).unwrap();
    assert!(graph.next_member(&inputs.units).is_none());
    assert!(!graph.external.contains(b"alternate".as_slice()));
}

#[test]
fn only_legacy_link_searches_after_a_late_strong_reference() {
    let inputs = parse(b"Whook\0\x01Ihook\0G\x00\x01\0\0\0\x40\0\0\0\x30\0\0\0Dhook\0!").unwrap();
    assert!(inputs.incremental && inputs.gc && !inputs.dll);
    assert_eq!(inputs.units[0].offset, 64);
    let mut old = Graph::new(&inputs, true).unwrap();
    assert_eq!(old.next_member(&inputs.units), Some(0));
    let mut new = Graph::new(&inputs, false).unwrap();
    assert_eq!(new.next_member(&inputs.units), None);
    assert_eq!(new.selection(&inputs.units).unwrap(), b"\xff\xff\xff\xff\x04\0\0\0hook");
}
