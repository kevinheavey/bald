//! Where the link first meets the names that bitcode refers to.
use hashbrown::HashMap;

/// Each name that bitcode refers to without defining it, weakly or not, with
/// the first position of a file that does.
pub fn references(lto: &bald_wasm_lto::lto::Lto<'_>, position: impl Fn(usize) -> usize) -> HashMap<String, usize> {
    let mut references = HashMap::new();
    for (i, (_, symbols)) in lto.named_inputs().iter().enumerate() {
        let position = position(i);
        for (name, _) in symbols.iter().filter(|(_, flags)| flags & 0x600 == 0x400) {
            let first = references.entry(String::from_utf8_lossy(name).into_owned()).or_insert(position);
            *first = position.min(*first);
        }
    }
    references
}
