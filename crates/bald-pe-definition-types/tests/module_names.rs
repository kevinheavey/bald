#![cfg(kani)]

use bald_pe_definition_types::ModuleDefinition;

#[kani::proof]
#[kani::unwind(10)]
fn definition_destination_and_embedded_module_name_follow_their_own_grammars() {
    let raw: [u8; 4] = kani::any();
    let name = raw.as_slice();
    let (present, library, gnu, dll): (bool, bool, bool, bool) = kani::any();
    let definition = ModuleDefinition { name: present.then(|| name.into()), library, ..Default::default() };
    let output = definition.output_name();
    let embedded = definition.image_name(gnu, dll);
    if !present {
        assert!(output.is_none() && embedded.is_none());
        return;
    }

    // A dot in a directory has no effect. GNU accepts both slash styles,
    // while lld-link follows the host even when producing a Windows image.
    let mut output_has_dot = false;
    let mut embedded_has_dot = false;
    let mut basename = 0;
    for (i, &byte) in name.iter().enumerate() {
        let host_separator = byte == b'/' || cfg!(windows) && byte == b'\\';
        if host_separator {
            output_has_dot = false;
        }
        if host_separator || gnu && byte == b'\\' {
            basename = i + 1;
            embedded_has_dot = false;
        }
        if byte == b'.' {
            output_has_dot = true;
            embedded_has_dot = true;
        }
    }

    let output = output.unwrap();
    let embedded = embedded.unwrap();
    let suffix = |skip: bool, use_dll: bool| -> &[u8] {
        if skip {
            b""
        } else if use_dll {
            b".dll"
        } else {
            b".exe"
        }
    };
    let at: usize = kani::any();
    let expected_byte = |base: &[u8], ending: &[u8]| {
        if at < base.len() { Some(base[at]) } else { ending.get(at - base.len()).copied() }
    };
    assert_eq!(output.get(at).copied(), expected_byte(name, suffix(output_has_dot, library)));
    assert_eq!(
        embedded.get(at).copied(),
        expected_byte(&name[basename..], suffix(embedded_has_dot, if gnu { library } else { dll }))
    );
    kani::cover!(name == b"./\xffx" && gnu && !library && dll);
    kani::cover!(name == b"a\\.b" && !gnu && !library && dll);
    kani::cover!(name == b"d/nn" && !gnu && library && !dll);
}
