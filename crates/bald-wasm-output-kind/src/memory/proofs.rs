use super::{Binding, Name, OutputRequests, Requests};

// The transition only moves references. Use distinguishable provenance and
// compare the selected slice itself, including the distinction from a bare flag.
fn arbitrary_slot(text: &'static str) -> Option<Name<&'static str>> {
    match kani::any::<u8>() {
        0 => None,
        1 => Some(Name::Standard),
        _ => Some(Name::Named(text)),
    }
}

fn identity(slot: Option<Name<&str>>) -> Option<Option<(*const u8, usize)>> {
    slot.map(|name| match name {
        Name::Standard => None,
        Name::Named(s) => Some((s.as_ptr(), s.len())),
    })
}

#[kani::proof]
fn memory_name_transition() {
    let empty = Requests::default();
    assert!(empty.import.is_none() && empty.export.is_none());
    let mut requests = Requests { import: arbitrary_slot("old-source"), export: arbitrary_slot("old-export") };
    let before = [identity(requests.import), identity(requests.export)];
    let import: bool = kani::any();
    let named: bool = kani::any();
    let name = "new";
    if import {
        requests.import(named.then_some(name));
    } else {
        requests.export(named.then_some(name));
    }
    let after = [identity(requests.import), identity(requests.export)];
    let changed = usize::from(!import);
    assert_eq!(after[1 - changed], before[1 - changed]);
    let expected = if named { Some(Some((name.as_ptr(), name.len()))) } else { before[changed].or(Some(None)) };
    assert_eq!(after[changed], expected);
}

#[kani::proof]
fn memory_interface_across_output_kinds() {
    let requests = Requests { import: arbitrary_slot("source"), export: arbitrary_slot("public") };
    let output = OutputRequests { relocatable: kani::any(), shared: kani::any(), pie: kani::any() };
    let result = requests.resolve(output);
    assert_eq!(result.is_none(), output.shared && requests.export.is_some());
    if let Some(interface) = result {
        let (import, export) = match interface.0 {
            Binding::PrivateDefinition => (None, None),
            Binding::ExportedDefinition(name) => (None, Some(name)),
            Binding::Imported { source, export } => (Some(source), export),
        };
        let expected_import = identity(requests.import).or(output.shared.then_some(None));
        let expected_export = if output.relocatable {
            None
        } else {
            identity(requests.export).or(expected_import.is_none().then_some(None))
        };
        assert_eq!(identity(import), expected_import);
        assert_eq!(identity(export), expected_export);
        kani::cover!(expected_import.is_some() && expected_export.is_some(), "an imported memory can be re-exported");
        kani::cover!(
            output.relocatable && requests.export.is_some() && export.is_none(),
            "partial output omits explicit memory exports"
        );
    }
}

fn same_bytes(actual: &str, expected: &[u8]) {
    assert_eq!(actual.len(), expected.len());
    let at: usize = kani::any();
    if at < expected.len() {
        assert_eq!(actual.as_bytes()[at], expected[at]);
    }
}

#[kani::proof]
#[kani::unwind(5)]
fn named_memory_bytes_reach_the_owned_interface() {
    // This ASCII string contains all sixteen four-byte comma/x words as
    // substrings, so all their shorter prefixes are also reachable.
    const NAMES: &str = "xxxx,xx,,x,x,,,,xxx";
    let start = usize::from(kani::any::<u8>() & 15);
    let length = usize::from(kani::any::<u8>());
    kani::assume(length <= 4);
    let text = &NAMES[start..start + length];
    let bytes = text.as_bytes();
    let mut requests = Requests::default();
    requests.import(Some(text));
    requests.export(Some("pub"));
    let interface = requests.resolve(OutputRequests::default()).unwrap();
    let (module, field) = interface.import().unwrap();
    // Independent first-comma oracle. Compare every byte at an arbitrary index.
    let comma = (0..length).find(|&i| bytes[i] == b',');
    same_bytes(module, comma.map_or(&b"env"[..], |at| &bytes[..at]));
    same_bytes(field, &bytes[comma.map_or(0, |at| at + 1)..]);
    kani::cover!(length == 0 && field.is_empty(), "an empty name remains an explicit operand");

    let owned = interface.into_owned();
    let Binding::Imported { source, .. } = &owned.0 else { panic!("missing owned import") };
    same_bytes(source.text(), bytes);
    same_bytes(owned.export().unwrap(), b"pub");
}
