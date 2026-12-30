//! Custom sections of the inputs with one name become one section.
use bald_wasm_binary::binary::Custom;
use hashbrown::HashMap;
use std::borrow::Cow;

/// Where an input's section goes in the section of the output, which has
/// `size` bytes before it. `None` if that is too large.
pub fn place(name: &str, size: &mut u32, len: usize) -> Option<u32> {
    let start = if name == "__llvm_covfun" { size.checked_next_multiple_of(8)? } else { *size };
    *size = start.checked_add(u32::try_from(len).ok()?)?;
    Some(start)
}

/// Where each input's section goes, from the names and lengths. For one that
/// was merged into a pool of strings, that has the place. `None` if a section
/// of the output is too large.
pub fn places<'a>(inputs: impl Iterator<Item = (&'a str, usize, Option<u32>)>) -> Option<Vec<u32>> {
    let mut sizes = HashMap::<&str, u32>::new();
    let mut starts = Vec::new();
    for (name, len, pooled) in inputs {
        if let Some(place) = pooled {
            starts.push(place);
            continue;
        }
        let mut size = match sizes.get(name) {
            Some(&size) => size,
            None => 0,
        };
        starts.push(place(name, &mut size, len)?);
        sizes.insert(name, size);
    }
    Some(starts)
}

/// The sections of the output, in the order in which the inputs first name
/// them. One without contents only sets this order.
pub fn gather<'a>(inputs: impl Iterator<Item = (&'a str, u32, Option<Vec<u8>>)>) -> Vec<Custom<'a>> {
    let mut sections = Vec::new();
    let mut index = HashMap::<&str, usize>::new();
    for (name, start, bytes) in inputs {
        let at = match index.get(name) {
            Some(&at) => at,
            None => {
                let at = sections.len();
                index.insert(name, at);
                sections.push(Custom::named(name));
                at
            }
        };
        if let Some(bytes) = bytes {
            join(&mut sections[at], start, bytes);
        }
    }
    sections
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
    let rows = [("__llvm_covfun", b"AAAAA"), ("notes", b"BBBBB"), ("__llvm_covfun", b"CCCCC"), ("notes", b"DDDDD")];
    let starts = places(rows.iter().map(|(name, bytes)| (*name, bytes.len(), None))).unwrap();
    assert_eq!(starts, [0, 0, 8, 5]);
    assert_eq!(
        places([("notes", 4, None), ("notes", 9, Some(7)), ("notes", 1, None)].into_iter()),
        Some(vec![0, 7, 4])
    );
    let parts = rows.iter().zip(starts).map(|((name, bytes), start)| (*name, start, Some(bytes.to_vec())));
    let sections = gather(parts.chain([("empty", 0, None)]));
    let sections: Vec<_> = sections.into_iter().map(|s| s.into_pieces().concat()).collect();
    assert_eq!(sections, [b"AAAAA\0\0\0CCCCC".as_slice(), b"BBBBBDDDDD", b""]);
    assert_eq!(places([("notes", u32::MAX as usize, None), ("notes", 1, None)].into_iter()), None);
}
