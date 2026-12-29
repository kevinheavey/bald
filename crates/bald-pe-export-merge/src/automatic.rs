//! Exports that nobody named: a DLL can export every definition of its objects.

use bald_pe_export_request::{ExportNumbering, ExportRequest};
use bald_pe_write_types::ExportTarget;
use bstr::BString;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::hash_map::Entry;

/// The names that only the first `directives` requests export, which are those of objects.
pub fn only_objects(requests: &[ExportRequest], directives: usize) -> FxHashSet<BString> {
    let mut names = FxHashSet::default();
    for (index, request) in requests.iter().enumerate() {
        if index < directives {
            names.insert(request.name.clone());
        } else {
            names.remove(&request.name);
        }
    }
    names
}

/// Export `target` as `name`, unless something else already has that name. The names in `replaced` give way to
/// a definition.
pub fn add_automatic(
    requests: &mut FxHashMap<BString, ExportRequest>,
    replaced: &mut FxHashSet<BString>,
    name: BString,
    target: BString,
    data: bool,
) {
    // Many objects can define a name, such as an inline function of C++.
    if replaced.remove(&name) {
        requests.remove(&name);
    }
    if let Entry::Vacant(free) = requests.entry(name) {
        let mut request = ExportRequest::new(free.key().clone(), ExportTarget::Local(target), ExportNumbering::Auto);
        request.data = data;
        free.insert(request);
    }
}
