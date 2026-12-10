#![cfg(kani)]

use bald_args_state::ParseState;
use std::mem::ManuallyDrop;

#[kani::proof]
#[kani::unwind(6)]
fn explicit_elf_entry_overrides_script_entry_and_script_defaults() {
    let mut state = ManuallyDrop::new(ParseState::default());
    let lld = kani::any();
    state.set_lld(lld, Vec::new());
    let explicit = kani::any();
    if explicit {
        state.common.entry = "cli".into();
        state.common.entry_explicit = true;
    }

    let has_script_entry = kani::any();
    if has_script_entry {
        state.script.script_entry = Some("file".into());
    }
    let replaces_sections = kani::any();
    if replaces_sections {
        state.script.script_sections = Some(Default::default());
    }
    state.take_script_entry();

    let expected = if explicit {
        "cli"
    } else if has_script_entry {
        "file"
    } else if replaces_sections && !lld {
        "start"
    } else {
        "_start"
    };
    assert_eq!(state.common.entry_explicit, explicit);
    assert_eq!(state.common.entry_from_script, has_script_entry && !explicit);
    assert!(state.common.entry_native.is_none());
    assert_eq!(state.common.entry.len(), expected.len());
    let index = usize::from(kani::any::<u8>());
    if index < expected.len() {
        assert_eq!(state.common.entry.as_bytes()[index], expected.as_bytes()[index]);
    }
    kani::cover!(explicit && has_script_entry && replaces_sections);
    kani::cover!(!explicit && !has_script_entry && replaces_sections && !lld);
}

#[kani::proof]
#[kani::unwind(8)]
fn an_augmenting_script_preserves_the_gnu_builtin_entry_when_no_script_replaces_it() {
    let mut state = ManuallyDrop::new(ParseState::default());
    let (lld, replaces, cli): (bool, bool, bool) = kani::any();
    state.set_lld(lld, Vec::new());
    state.script.search_dirs.1 = replaces;
    state.script.script_entry = Some("file".into());
    state.script.script_sections.get_or_insert_with(Default::default).inserts.push(bald_script_decls::Insert {
        after: kani::any(),
        section: ".text".into(),
        start: 0,
        end: 1,
    });
    if cli {
        state.common.entry = "cli".into();
        state.common.entry_explicit = true;
    }
    state.take_script_entry();
    let from_script = !cli && (lld || replaces);
    assert_eq!(state.common.entry_from_script, from_script);
    assert_eq!(
        state.common.entry.as_str(),
        if cli {
            "cli"
        } else if from_script {
            "file"
        } else {
            "_start"
        }
    );
    kani::cover!(!cli && !lld && !replaces);
    kani::cover!(!cli && !lld && replaces);
    kani::cover!(!cli && lld && !replaces);
}

#[kani::proof]
#[kani::unwind(5)]
fn elf_script_entry_preserves_symbol_bytes() {
    let mut state = ManuallyDrop::new(ParseState::default());
    let bytes: [u8; 4] = kani::any();
    let len = usize::from(kani::any::<u8>());
    kani::assume(len <= bytes.len());
    let mut name = bytes.to_vec();
    name.truncate(len);
    state.script.script_entry = Some(name.into());
    state.take_script_entry();
    let actual = state.common.entry_native.as_deref().unwrap_or(state.common.entry.as_bytes());
    assert!(state.common.entry_from_script);
    assert_eq!(actual.len(), len);
    let index = usize::from(kani::any::<u8>());
    if index < len {
        assert_eq!(actual[index], bytes[index]);
    }
    kani::cover!(state.common.entry_native.is_some());
}
