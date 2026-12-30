//! `--kill-at`: a DLL exports `name@8` as `name`.

use bald_pe_export_request::ExportRequest;
use bstr::BString;
use rustc_hash::FxHashMap;
use std::collections::hash_map::Entry;

/// What `--kill-at` leaves of a name. LLD cuts at the first `@`, and GNU ld at the `last`. The `@` in front of a
/// `__fastcall` function goes too, and names of C++ stay whole.
pub fn cut(name: &[u8], last: bool) -> &[u8] {
    if name.is_empty() || name[0] == b'?' {
        return name;
    }
    let from = if name[0] == b'@' { 1 } else { 0 };
    let mut end = name.len();
    let mut at = from;
    while at < name.len() {
        if name[at] == b'@' && (last || end == name.len()) {
            end = at;
        }
        at += 1;
    }
    if from == end { name } else { &name[from..end] }
}

/// LLD cuts the names before it merges the requests. A name that EXPORTAS gives stays.
pub fn cut_requests(requests: Vec<ExportRequest>) -> Vec<ExportRequest> {
    let mut left = Vec::with_capacity(requests.len());
    for mut request in requests {
        request.name = BString::from(cut(&request.name, false));
        left.push(request);
    }
    left
}

/// Cut the names of requests that are merged already. Of several that get one name, the first in the order of the names
/// before counts. GNU ld does this at the end, and LLD to definitions that nobody named.
pub fn cut_merged(requests: FxHashMap<BString, ExportRequest>, last: bool) -> FxHashMap<BString, ExportRequest> {
    let mut requests: Vec<_> = requests.into_values().collect();
    requests.sort_unstable_by(|left, right| left.name.cmp(&right.name));
    let mut left = FxHashMap::default();
    for mut request in requests {
        let name = BString::from(cut(&request.name, last));
        if let Entry::Vacant(free) = left.entry(name) {
            request.name = free.key().clone();
            free.insert(request);
        }
    }
    left
}
