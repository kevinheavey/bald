//! Which custom sections of the inputs go into the output.
use bald_wasm_object::object::Object;

/// These sections in the order of the link, each as the number of its object and its place in `Object::custom`. `active`
/// says which objects are in the link, and `keep` which names stay.
pub fn rows(objects: &[Object<'_>], active: &[bool], keep: impl Fn(&str) -> bool) -> Vec<(usize, usize)> {
    let mut rows = Vec::new();
    for (owner, object) in objects.iter().enumerate() {
        if active[owner] {
            for (place, custom) in object.custom.iter().enumerate() {
                // Another object can have the section's COMDAT group.
                if !custom.chunk.discarded && keep(&custom.name) {
                    rows.push((owner, place));
                }
            }
        }
    }
    rows
}
