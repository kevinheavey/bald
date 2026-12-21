use super::{Name, Requests};

fn identity(name: Option<Name<&str>>) -> Option<Option<(*const u8, usize)>> {
    name.map(|name| match name {
        Name::Standard => None,
        Name::Named(text) => Some((text.as_ptr(), text.len())),
    })
}

// Lean models a str by its bytes. Check the actual addresses separately,
// using three allocations with identical contents.
#[test]
fn bare_flags_and_opposite_slots_keep_the_original_slice() {
    let old = String::from("name");
    let other = old.clone();
    let replacement = old.clone();
    for import in [false, true] {
        for previous in [None, Some(Name::Standard), Some(Name::Named(old.as_str()))] {
            for new in [None, Some(replacement.as_str()), Some(&replacement[1..1])] {
                let opposite = Some(Name::Named(other.as_str()));
                let (mut requests, index) = if import {
                    (Requests { import: previous, export: opposite }, 0)
                } else {
                    (Requests { import: opposite, export: previous }, 1)
                };
                if import {
                    requests.import(new);
                } else {
                    requests.export(new);
                }
                let slots = [requests.import, requests.export];
                let expected = new.map(Name::Named).or(previous).or(Some(Name::Standard));
                assert_eq!(identity(slots[index]), identity(expected));
                assert_eq!(identity(slots[1 - index]), identity(opposite));
            }
        }
    }
}
