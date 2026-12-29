//! Custom sections of the inputs with one name become one section.
use bald_wasm_binary::binary::Custom;
use std::borrow::Cow;

/// Where an input's section goes in the section of the output, which has
/// `size` bytes before it. `None` if that is too large.
pub fn place(name: &str, size: &mut u32, len: usize) -> Option<u32> {
    let start = if name == "__llvm_covfun" { size.checked_next_multiple_of(8)? } else { *size };
    *size = start.checked_add(u32::try_from(len).ok()?)?;
    Some(start)
}

/// Append an input's section, after zeros up to its place.
pub fn join(section: &mut Custom<'_>, start: u32, bytes: Vec<u8>) {
    let gap = start as usize - section.size();
    if gap != 0 {
        section.push(Cow::Owned(vec![0; gap]));
    }
    section.push(Cow::Owned(bytes));
}

#[test]
fn coverage_records_start_at_multiples_of_eight() {
    for (name, second) in [("__llvm_covfun", 8), ("notes", 5)] {
        let (mut size, mut section) = (0, Custom::named(name));
        for (start, bytes) in [(0, b"AAAAA"), (second, b"BBBBB")] {
            assert_eq!(place(name, &mut size, bytes.len()), Some(start));
            join(&mut section, start, bytes.to_vec());
        }
        assert_eq!(section.into_pieces().concat().len(), second as usize + 5);
    }
    assert_eq!(place("notes", &mut { u32::MAX }, 1), None);
}
