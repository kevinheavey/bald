#![cfg(kani)]

use bald_wasm_output_kind::{Flag, Requests, link::LinkOptions, table};
use std::borrow::Cow;

fn same_name(actual: &str, expected: &str) {
    assert_eq!(actual.len(), expected.len());
    let index = usize::from(kani::any::<u8>());
    if index < expected.len() {
        assert_eq!(actual.as_bytes()[index], expected.as_bytes()[index]);
    }
}

#[kani::proof]
#[kani::unwind(5)]
fn entry_after_output_mode_changes() {
    let shared: bool = kani::any();
    let reloc: bool = kani::any();
    let initial_pie: bool = kani::any();
    let final_pie: Option<bool> = kani::any();
    let explicit: bool = kani::any();
    let bytes: [u8; 4] = kani::any();
    let len = usize::from(kani::any::<u8>());
    kani::assume(len <= bytes.len());
    let Ok(name) = std::str::from_utf8(&bytes[..len]) else { return };
    let mut output = Requests::default();
    if initial_pie {
        output.apply(Flag::Pie);
    }
    if shared {
        output.apply(Flag::Shared);
    }
    if reloc {
        output.apply(Flag::Relocatable);
    }
    if let Some(pie) = final_pie {
        output.apply(if pie { Flag::Pie } else { Flag::NoPie });
    }
    let options = LinkOptions { entry: explicit.then_some(name), ..Default::default() };
    let result = options.validate(output, table::Configured::Ready(table::Policy::default()));
    let mode_conflict = final_pie.unwrap_or(initial_pie) && (reloc || shared);
    let entry_conflict = reloc && explicit && len != 0;
    assert_eq!(result.is_err(), mode_conflict || entry_conflict);
    if let Ok(link) = result {
        if explicit && len != 0 {
            same_name(link.entry.as_deref().unwrap(), name);
        } else if explicit || reloc {
            assert!(link.entry.is_none());
        } else {
            let Some(Cow::Borrowed(actual)) = link.entry else { panic!("missing static default") };
            same_name(actual, if shared { "__wasm_call_ctors" } else { "_start" });
        }
    }
    kani::cover!(entry_conflict && mode_conflict);
    kani::cover!(shared && reloc && !mode_conflict && explicit && len == 0);
    kani::cover!(explicit && len == 4 && bytes[0] >= 0x80 && !entry_conflict && !mode_conflict);
}
