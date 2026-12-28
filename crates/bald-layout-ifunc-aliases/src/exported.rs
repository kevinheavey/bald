//! Data words naming exported IFUNCs resolve to the implementation, not the local stub.
use crate::origins::Origins;
use bald_got_key::GotTarget;
use bald_input_types::{FileRef, InputSymbolId};
use bald_iplt_table::IpltTable;
use rustc_hash::FxHashSet;

pub fn mark_words(files: &[FileRef<'_>], origins: &Origins<'_, '_>, exports: &[InputSymbolId], iplt: &mut IpltTable) {
    if exports.is_empty() {
        return;
    }
    // Names and symbol indices can differ across a symver alias; the resolver's
    // section and offset identify the same body in both accepted spellings.
    let mut exported = FxHashSet::default();
    exported.reserve(exports.len());
    for origin in exports {
        if let Some(place) = origins.place(files, GotTarget::Local(origin.file, origin.sym)) {
            exported.insert(place);
        }
    }
    for &target in iplt.slots.keys() {
        if let Some(place) = origins.place(files, target)
            && exported.contains(&place)
        {
            iplt.resolver_words.insert(target);
        }
    }
}
