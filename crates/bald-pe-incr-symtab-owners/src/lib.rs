#![forbid(unsafe_code)]
//! Which object a local of the COFF symbol table belongs to.

use bald_pe_incr_state::state::State;
use rustc_hash::FxHashMap;

/// The contributions of the image before the patch: (start, end, object).
pub fn old_owners(state: &State) -> Vec<(u64, u64, usize)> {
    let mut ranges = Vec::new();
    for (owner, object) in state.objects.iter().enumerate() {
        let mut add = |out: u32, off: u64, len: u64| {
            // dlltool members can have section symbols even for empty
            // contributions. They own just the start address.
            let start = state.outputs[(out & !bald_pe_incr_model::FIXED_RUN) as usize].rva + off;
            ranges.push((start, start + len.max(1), owner));
        };
        if let Some(detail) = &object.detail {
            for s in &detail.sections {
                add(s.out, s.off, s.capacity);
            }
        } else {
            for &(out, off, len) in &object.ranges {
                add(out, off, len);
            }
        }
    }
    ranges.sort_unstable();
    ranges
}
/// The object whose contribution covers `rva`.
pub fn old_owner(owners: &[(u64, u64, usize)], rva: u64) -> Option<usize> {
    let last = owners.partition_point(|r| r.0 <= rva).checked_sub(1)?;
    let first = owners[..last].partition_point(|r| r.0 < owners[last].0);
    owners[first..=last].iter().filter(|r| rva < r.1).map(|r| (r.1 - r.0 == 1, r.2)).min().map(|r| r.1)
}

/// The recorded locals at the end of a section, whose address the next
/// contribution covers, if any does.
pub struct Labels<'a> {
    state: &'a State<'a>,
    owners: FxHashMap<u128, Vec<usize>>,
}

impl<'a> Labels<'a> {
    pub fn new(state: &'a State<'a>, labels: &[(u32, u128)]) -> Self {
        let mut owners: FxHashMap<u128, Vec<usize>> = FxHashMap::default();
        for &(owner, key) in labels {
            owners.entry(key).or_default().push(owner as usize);
        }
        Self { state, owners }
    }

    /// The object whose label `key` lies at `rva`, once for each label.
    pub fn take(&mut self, key: u128, rva: u64) -> Option<usize> {
        let owners = self.owners.get_mut(&key)?;
        let at = owners.iter().position(|&owner| touches(self.state, owner, rva))?;
        Some(owners.swap_remove(at))
    }
}

/// Whether a contribution of the object covers `rva` or ends there.
fn touches(state: &State, owner: usize, rva: u64) -> bool {
    let Some(object) = state.objects.get(owner) else { return false };
    let covers = |out: u32, off: u64, len: u64| {
        let start = state.outputs[(out & !bald_pe_incr_model::FIXED_RUN) as usize].rva + off;
        start <= rva && rva <= start + len
    };
    match &object.detail {
        Some(detail) => detail.sections.iter().any(|s| covers(s.out, s.off, s.capacity)),
        None => object.ranges.iter().any(|&(out, off, len)| covers(out, off, len)),
    }
}
