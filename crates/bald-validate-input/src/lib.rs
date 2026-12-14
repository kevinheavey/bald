//! Count the obligations advertised by selected object headers before
//! inspecting output bytes. Each nonordinary section must be assigned
//! to a dedicated checker, explicitly excluded, or rejected.
#![forbid(unsafe_code)]

pub mod plugin;
mod probes;
pub mod registry;

use bald_validate_bindings::{debug, gc};
use bald_validate_elf::{Elf, ReadError};
use bald_validate_placement::{
    Error,
    ordinary::{Layout, Prior},
};
use std::collections::BTreeMap;

pub fn objects<'a>(inputs: &[&'a [u8]]) -> Result<Vec<Elf<'a>>, Error> {
    inputs
        .iter()
        .enumerate()
        .map(|(file, bytes)| {
            bald_validate_elf::parse(bytes).map_err(|s| Error::Unsupported(format!("input {file}: {s}")))
        })
        .collect()
}

pub struct Policy {
    pub metadata: Option<(usize, usize)>,
    pub gc: bool,
    pub fold: bool,
    pub reserved: bool,
    pub driver: Option<bald_validate_invocation::Driver>,
    pub replaced: bool,
    pub header: bool,
}

#[derive(Default)]
pub struct Counts {
    pub sections: usize,
    pub bytes: u64,
    pub fields: usize,
}

pub fn inventory(
    objects: &[Elf<'_>],
    policy: Policy,
    dead: &gc::Discarded,
    common: u64,
    prior: &Prior,
) -> Result<(Layout, Counts), Error> {
    use bald_validate_invocation::Driver;
    // GNU static CRT links reserve the GOT but keep GNU text packing.
    let gnu = policy.driver == Some(Driver::Gnu) && !policy.replaced;
    let packed = policy.reserved && gnu && policy.header;
    if packed && !objects.iter().any(|obj| obj.sections.iter().any(|s| s.name == b".tm_clone_table")) {
        return Err(Error::Unsupported("incremental GNU CRT layout requires startup objects".into()));
    }
    let reserved = policy.reserved && !packed;
    let mut ordinary = Vec::new();
    let mut expected = Counts::default();
    for (file, obj) in objects.iter().enumerate() {
        if obj.kind != 1 || obj.sections.is_empty() || !obj.segments.is_empty() {
            return Err(Error::Unsupported("expected a direct ET_REL input".into()));
        }
        for (idx, s) in obj.sections.iter().enumerate() {
            if s.kind == 4
                && !debug::is_debug(&obj.sections[s.info])
                && obj.sections[s.info].name != b".eh_frame"
                && !dead.contains(&(file, s.info))
            {
                // Count advertised records independently from decoded rows.
                expected.fields += s.data.len() / 24;
            }
            if policy.fold
                && (matches!(s.name, b".init" | b".fini" | b".tm_clone_table")
                    || bald_validate_startup::is_array(s)
                    || bald_validate_merge::is_merge(s))
            {
                return Err(Error::Unsupported("folding requires ordinary code and data".into()));
            }
            if s.name == b".note.stapsdt" {
                if reserved || policy.fold {
                    return Err(Error::Unsupported("SystemTap probes need ordinary placement".into()));
                }
                probes::check(obj, idx).map_err(|why| Error::Unsupported(format!("input {file}: {why}")))?;
            } else if s.flags & 2 == 0 && policy.metadata != Some((file, idx)) {
                if s.name == b".llvm_addrsig" {
                    if !policy.fold {
                        bald_validate_icf::check_addrsig(obj).map_err(|e| match e {
                            ReadError::Malformed(msg) => Error::Contradiction(msg),
                            ReadError::Unsupported(msg) => Error::Unsupported(msg),
                        })?;
                    }
                    continue;
                }
                if debug::is_debug(s)
                    || s.name == b".note.gnu.property"
                    || bald_validate_archive::excluded_metadata(obj, idx)
                    || bald_validate_bindings::is_warning(obj, idx)
                    || matches!(s.kind, 0 | 2 | 3 | 4 | 17)
                    || matches!(s.name, b".note.GNU-stack" | b".comment") && s.kind == 1
                {
                    continue;
                }
                return Err(Error::Unsupported(format!("metadata section {idx}")));
            }
            if matches!(s.name, b".eh_frame" | b".note.gnu.property" | b".tm_clone_table") {
                continue; // Checked separately below.
            }
            let discarded = dead.contains(&(file, idx));
            if policy.metadata != Some((file, idx))
                && !bald_validate_tls::is_tls(s)
                && !bald_validate_startup::is_array(s)
                && !bald_validate_merge::is_merge(s)
                && !(policy.fold && bald_validate_icf::code(s))
            {
                if bald_validate_elf::is_identifier(s.name) {
                    if policy.fold
                        || policy.replaced
                        || policy.reserved
                        || (policy.gc || discarded) && s.name != bald_validate_groups::PATCHABLE
                    {
                        return Err(Error::Unsupported("registry requires full uncollected placement".into()));
                    }
                } else {
                    ordinary.push(((file, idx), s, discarded));
                }
            }
            if !discarded && s.size != 0 {
                expected.sections += 1;
                expected.bytes = expected
                    .bytes
                    .checked_add(s.size)
                    .ok_or_else(|| Error::Unsupported("input byte count overflow".into()))?;
            }
        }
    }
    if !prior.order.is_empty() {
        let rank: BTreeMap<_, _> = prior.order.iter().copied().enumerate().map(|(i, f)| (f, i)).collect();
        if policy.gc || prior.order.len() != objects.len() || !rank.keys().copied().eq(0..objects.len()) {
            return Err(Error::Unsupported("expected a permutation of all uncollected inputs".into()));
        }
        ordinary.sort_by_key(|(id, _, _)| rank[&id.0]);
    }
    // Coverage and current field locations keep current sizes. Reconstruct
    // old slot capacities solely for the ordinary placement proposal.
    let mut previous = BTreeMap::new();
    for (&id, &size) in &prior.text {
        let s = objects
            .get(id.0)
            .and_then(|obj| obj.sections.get(id.1))
            .ok_or_else(|| Error::Unsupported("unknown prior code slot".into()))?;
        if policy.gc
            || dead.contains(&id)
            || size == 0
            || s.size == 0
            || s.flags != 6
            || s.kind != 1
            || !(s.name == b".text" || s.name.starts_with(b".text."))
        {
            return Err(Error::Unsupported("invalid prior code slot".into()));
        }
        let mut old = *s;
        old.size = size;
        previous.insert(id, old);
    }
    if let Some((id, bytes)) = &prior.data {
        let mut s = *objects
            .get(id.0)
            .and_then(|o| o.sections.get(id.1))
            .ok_or_else(|| Error::Unsupported("unknown prior data slot".into()))?;
        if policy.gc
            || dead.contains(id)
            || (s.kind, s.flags, s.name) != (1, 3, b".data")
            || bytes.is_empty()
            || bytes.len() as u64 >= s.size
        {
            return Err(Error::Unsupported("invalid prior data slot".into()));
        }
        s.size = bytes.len() as u64;
        previous.insert(*id, s);
    }
    if !previous.is_empty() {
        for (id, s, _) in &mut ordinary {
            if let Some(old) = previous.get(id) {
                *s = old;
            }
        }
    }
    let layout = Layout::from_inputs(
        ordinary,
        common,
        gnu && !reserved,
        policy.driver == Some(Driver::Lld),
        policy.gc,
        reserved,
    )?;
    Ok((layout, expected))
}

pub mod hosted;

pub mod library;
