//! Which export counts if several requests name one, by the rules of LLD and
//! of GNU ld, and the ordinal of each. `verification/aeneas/ChosenExports.lean`
//! proves these the same as the rules of the claim about PE links.

pub mod automatic;
pub mod kill_at;

use anyhow::{Result, anyhow};
use bald_pe_export as export;
use bald_pe_export_request::{AssignedExport, ExportNumbering, ExportRequest};
use bstr::{BStr, BString, ByteSlice};
use rustc_hash::FxHashMap;
use std::cmp::Ordering;

/// What the export table lists for each request.
pub fn table_entries(requests: &[AssignedExport]) -> Vec<export::Entry> {
    let mut entries = Vec::with_capacity(requests.len());
    for request in requests {
        let (name, target) = (request.table_name(), request.target_name());
        entries.push(export::Entry {
            name: BString::from(name.as_bytes()),
            target: if *target == name { None } else { Some(target.clone()) },
            ordinal: request.ordinal,
            noname: request.noname,
            forwarder: if request.is_forwarder() { Some(target.clone()) } else { None },
        });
    }
    entries
}

/// Merge the requests that name one export as lld-link 23's fixupExports()
/// does. A `.drectve` export identical to an earlier one is dropped, and an
/// ordinal requested twice is then an error even if both requests name one
/// export. A later request for another target, or identical to the kept one,
/// is ignored silently, except that a forwarder (`name=DLL.name`, as a `.def`
/// file gives) replaces a plain export, which link.exe keeps the forwarder
/// over in either order (LLD #247446 lets the plain one win). Otherwise a command-line or `.def` request of the
/// same target replaces a kept `.drectve` one silently, and anything else,
/// two directives included, keeps the first and warns, as link.exe documents
/// for LNK4197. (lld-link 22 and older let the last directive win.) A
/// specification is kept or replaced whole; its ordinal and flags never merge
/// with another's. `directives` counts the leading requests that came from
/// `.drectve`; `dropped` gets each ignored request's name and other target.
pub fn merge_requests(
    requests: Vec<ExportRequest>,
    directives: usize,
    warnings: &mut Vec<bald_pe_warning::Warning>,
    dropped: &mut Vec<(BString, BString)>,
) -> Result<FxHashMap<BString, ExportRequest>> {
    let requests = without_repeats(requests, directives);
    refuse_repeated_ordinals(&requests)?;
    let mut merged: FxHashMap<BString, (ExportRequest, bool)> = FxHashMap::default();
    for (request, directive) in requests {
        // lld-link merges by the name the table lists: EXPORTAS's.
        let Some(kept) = merged.get_mut(request.table_name()) else {
            merged.insert(BString::from(request.table_name().as_bytes()), (request, directive));
            continue;
        };
        match fate(kept, &request, directive) {
            Fate::Counts => *kept = (request, directive),
            Fate::Ignored => {}
            Fate::Dropped => dropped.push(request.into_names()),
            Fate::Warned => warnings.push(repeated(&kept.0, &request)),
        }
    }
    let mut requests = FxHashMap::with_capacity_and_hasher(merged.len(), Default::default());
    for (name, (request, _)) in merged {
        requests.insert(name, request);
    }
    Ok(requests)
}

/// The requests, each with whether it comes from `.drectve`, without the
/// `.drectve` ones that say the same as an earlier one.
fn without_repeats(requests: Vec<ExportRequest>, directives: usize) -> Vec<(ExportRequest, bool)> {
    let mut seen = rustc_hash::FxHashSet::default();
    let mut distinct = Vec::with_capacity(requests.len());
    for (index, request) in requests.into_iter().enumerate() {
        let directive = index < directives;
        if !directive || seen.insert(request.clone()) {
            distinct.push((request, directive));
        }
    }
    distinct
}

fn refuse_repeated_ordinals(requests: &[(ExportRequest, bool)]) -> Result<()> {
    let mut claimed = FxHashMap::default();
    for (request, _) in requests {
        if let Some(ordinal) = request.ordinal()
            && let Some(previous) = claimed.insert(ordinal, &request.name)
        {
            return Err(repeated_ordinal(previous, &request.name, ordinal));
        }
    }
    Ok(())
}

#[cold]
fn repeated_ordinal(previous: &BString, name: &BString, ordinal: u16) -> anyhow::Error {
    if previous == name {
        anyhow!("export `{previous}` requests ordinal {ordinal} more than once")
    } else {
        claimed_ordinal(previous, name, ordinal)
    }
}

/// What a request does if another one for its name was kept.
enum Fate {
    /// It counts instead of the kept one.
    Counts,
    Ignored,
    /// Its target must be defined all the same.
    Dropped,
    Warned,
}

fn fate((previous, previous_directive): &(ExportRequest, bool), request: &ExportRequest, directive: bool) -> Fate {
    let same_target = previous.target_name() == request.target_name();
    if request.is_forwarder() {
        if !previous.is_forwarder() {
            // The forwarder leaves the plain export's target unused.
            return Fate::Counts;
        }
        if !same_target {
            return Fate::Ignored;
        }
    } else if !same_target {
        return Fate::Dropped;
    }
    if previous == request {
        Fate::Ignored
    } else if *previous_directive && !directive {
        Fate::Counts
    } else {
        Fate::Warned
    }
}

#[cold]
fn repeated(previous: &ExportRequest, request: &ExportRequest) -> bald_pe_warning::Warning {
    format!(
        "export `{}` specified multiple times; using the first specification \
         (`{}`) and ignoring `{}`",
        request.table_name(),
        spec(previous),
        spec(request),
    )
    .into()
}

/// Merge the requests that name one export as GNU ld does: its export
/// list (deffilep.y def_file_add_export) holds one entry per name, target,
/// `== name` and ordinal, the first added of identical ones, and the `.def`
/// file's come before the `.drectve` ones. Sorted by those four, each
/// name's entries then merge into its first (pe-dll.c): the first target
/// and `== name`, the last explicit ordinal, and every flag. With
/// `--warn-duplicate-exports`, each merge warns as GNU ld's does, and one
/// of two explicit ordinals fails the link, as in GNU ld.
pub fn merge_gnu_requests(
    requests: Vec<ExportRequest>,
    directives: usize,
    mut warnings: Option<&mut Vec<bald_pe_warning::Warning>>,
) -> Result<FxHashMap<BString, ExportRequest>> {
    let mut requests = requests;
    // Put command-line/.def requests before directives, preserving each source
    // order so deduplication keeps the first request for an identical key.
    let prefix = directives.min(requests.len());
    requests.rotate_left(prefix);
    // Collapse already-adjacent duplicates before hashing long keys.
    requests.dedup_by(|left, right| key(left) == key(right));
    // Retain the first occurrences, then sort only distinct keys.
    let keep = first_ones(&requests);
    let mut at = 0;
    requests.retain(|_| {
        let first = keep[at];
        at += 1;
        first
    });
    // Most names differ, and then the rest of the key does not matter.
    requests.sort_unstable_by(|left, right| match left.name.cmp(&right.name) {
        Ordering::Equal => key(left).cmp(&key(right)),
        order @ (Ordering::Less | Ordering::Greater) => order,
    });
    let mut merged: FxHashMap<BString, ExportRequest> = FxHashMap::default();
    for request in requests {
        let Some(first) = merged.get_mut(&request.name) else {
            merged.insert(request.name.clone(), request);
            continue;
        };
        if let Some(warnings) = warnings.as_deref_mut() {
            if let (Some(a), Some(b)) = (first.ordinal(), request.ordinal())
                && a != b
            {
                return Err(other_ordinal(&first.name, a, b));
            }
            warnings.push(repeated_gnu(&first.name));
        }
        join(first, &request);
    }
    Ok(merged)
}

/// Whether each request is the first with its key.
fn first_ones(requests: &[ExportRequest]) -> Vec<bool> {
    let mut seen = rustc_hash::FxHashSet::default();
    let mut first = Vec::with_capacity(requests.len());
    for request in requests {
        first.push(seen.insert(key(request)));
    }
    first
}

/// Name and target, then `== name` and ordinal.
type Key<'a> = ((&'a BStr, &'a BStr), (Option<&'a BStr>, Option<u16>));

/// What makes two requests one for GNU ld, in the order of its list.
fn key(request: &ExportRequest) -> Key<'_> {
    ((request.name.as_bstr(), request.target_name().as_bstr()), (request.export_as(), request.ordinal()))
}

fn join(first: &mut ExportRequest, request: &ExportRequest) {
    first.numbering = ExportNumbering::gnu(
        request.numbering.number().or(first.numbering.number()),
        first.noname() || request.noname(),
    );
    first.data |= request.data;
    first.private |= request.private;
    first.constant |= request.constant;
}

#[cold]
fn other_ordinal(name: &BString, a: u16, b: u16) -> anyhow::Error {
    anyhow!("duplicate EXPORT with ordinals: {name} ({a} vs {b})")
}

#[cold]
fn repeated_gnu(name: &BString) -> bald_pe_warning::Warning {
    format!("duplicate EXPORT: {name}").into()
}

/// A request in `/EXPORT:` syntax, for diagnostics.
fn spec(request: &ExportRequest) -> String {
    let mut spec = if request.name == *request.target_name() {
        request.name.to_string()
    } else {
        format!("{}={}", request.name, request.target_name())
    };
    if let Some(ordinal) = request.ordinal() {
        spec.push_str(&format!(",@{ordinal}"));
    }
    for (set, flag) in [
        (request.noname(), ",NONAME"),
        (request.data, ",DATA"),
        (request.private, ",PRIVATE"),
        (request.constant, ",CONSTANT"),
    ] {
        if set {
            spec.push_str(flag);
        }
    }
    if let Some(name) = request.import_name() {
        spec.push_str(&format!(",=={name}"));
    }
    if let Some(name) = request.export_as() {
        spec.push_str(&format!(",EXPORTAS,{name}"));
    }
    spec
}

/// Both frontends assign implicit ordinals in export-table name order.
/// Source names break ties when GNU `name == other` repeats a listed name.
pub fn assign_ordinals(requests: FxHashMap<BString, ExportRequest>, gnu: bool) -> Result<Vec<AssignedExport>> {
    let mut requests: Vec<_> = requests.into_values().collect();
    // Each name, or each pair of a listed name and a name, is unique.
    if requests.iter().any(|request| request.export_as().is_some()) {
        requests
            .sort_unstable_by(|left, right| (left.table_name(), &left.name).cmp(&(right.table_name(), &right.name)));
    } else {
        requests.sort_unstable_by(|left, right| left.name.cmp(&right.name));
    }
    // Keep a request index for diagnostics, avoiding a name copy for every
    // explicit ordinal. The owned requests remain stable through this pass.
    let mut claimed: FxHashMap<u16, usize> = FxHashMap::default();
    let (mut lowest, mut highest) = (u16::MAX, 0u16);
    for (index, request) in requests.iter().enumerate() {
        let Some(ordinal) = request.ordinal() else {
            continue;
        };
        if let Some(previous) = claimed.insert(ordinal, index) {
            return Err(claimed_ordinal(&requests[previous].name, &request.name, ordinal));
        }
        (lowest, highest) = (lowest.min(ordinal), highest.max(ordinal));
    }
    // lld-link and link.exe number the implicit exports, in lexical order,
    // after the highest explicit ordinal. GNU ld (pe-dll.c generate_edata)
    // fills the free ordinals from the table's base: 1, or, when the
    // highest explicit ordinal exceeds the export count, the lower of the
    // lowest explicit one and the highest less the count plus one.
    let count = u16::try_from(requests.len()).unwrap_or(u16::MAX);
    let mut last = if !gnu {
        highest
    } else if highest > count {
        lowest.min(highest - count + 1) - 1
    } else {
        0
    };
    let mut assigned = Vec::with_capacity(requests.len());
    for request in requests {
        let ordinal = match request.ordinal() {
            Some(ordinal) => ordinal,
            None => {
                last = next_free(&claimed, last)?;
                last
            }
        };
        assigned.push(request.assign(ordinal));
    }
    Ok(assigned)
}

/// The first ordinal after `last` that no request claims.
fn next_free(claimed: &FxHashMap<u16, usize>, mut last: u16) -> Result<u16> {
    loop {
        let Some(next) = last.checked_add(1) else {
            return Err(no_ordinal());
        };
        if !claimed.contains_key(&next) {
            return Ok(next);
        }
        last = next;
    }
}

#[cold]
fn claimed_ordinal(previous: &BString, name: &BString, ordinal: u16) -> anyhow::Error {
    anyhow!("exported names `{previous}` and `{name}` both request ordinal {ordinal}")
}

#[cold]
fn no_ordinal() -> anyhow::Error {
    anyhow!("no PE export ordinals remain after explicit assignments")
}

#[cfg(test)]
mod tests;
