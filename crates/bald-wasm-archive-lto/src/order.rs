//! Apply replayed input order to live objects and selected native definitions.
use bald_wasm_object::object::Object;

pub fn extract_as_wasm_ld(active: &mut [bool], members: &[Option<usize>], unreached: &[usize]) {
    for &object in members.iter().flatten() {
        active[object] = true;
    }
    for &member in unreached {
        if let Some(object) = members[member] {
            active[object] = false;
        }
    }
}

/// COMDAT ownership and LLVM module submission use parse starts, including
/// extracted members immediately after the object that requested them.
pub fn parse_ranks(
    objects: &[Object<'_>],
    lto: &bald_wasm_lto::lto::Lto<'_>,
    parse: &[usize],
) -> hashbrown::HashMap<String, usize> {
    let bitcode: Vec<_> = lto.raw_inputs().map(|(name, _)| name).collect();
    parse
        .iter()
        .enumerate()
        .map(|(rank, &file)| {
            let name = if file < objects.len() { objects[file].name.as_str() } else { bitcode[file - objects.len()] };
            (name.to_owned(), rank)
        })
        .collect()
}
