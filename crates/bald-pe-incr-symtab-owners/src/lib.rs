#![forbid(unsafe_code)]
//! Which object a local of the COFF symbol table belongs to.

use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_SYM_CLASS_LABEL, IMAGE_SYM_CLASS_STATIC};
use bald_pe_incr_state::state::State;
use rustc_hash::{FxHashMap, FxHashSet};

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

/// Whether a contribution of `owner` starts at `rva`.
pub fn starts(owners: &[(u64, u64, usize)], owner: usize, rva: u64) -> bool {
    owners[owners.partition_point(|r| r.0 < rva)..].iter().take_while(|r| r.0 == rva).any(|r| r.2 == owner)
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

    /// The object whose label `key` lies at `rva` in an empty section, whose
    /// place is recorded only with an object's `detail`. A patched object's
    /// contribution can start there and seem to own `rva`, and past an output's
    /// last contribution, where an import member's labels can lie, none does.
    pub fn take_empty(&mut self, key: u128) -> Option<usize> {
        let owners = self.owners.get_mut(&key)?;
        let at = owners.iter().position(|&owner| self.state.objects.get(owner).is_some_and(|o| o.detail.is_none()))?;
        Some(owners.swap_remove(at))
    }
}

/// The names of the locals `object` defines at the starts of sections with
/// contents.
pub fn starting_locals<'a>(object: &'a CoffObject<'_>) -> FxHashSet<&'a [u8]> {
    let mut names = FxHashSet::default();
    let mut at = 0;
    while let Some(symbol) = object.symbols.get(at) {
        at += 1 + usize::from(symbol.aux_count);
        if matches!(symbol.storage_class, IMAGE_SYM_CLASS_STATIC | IMAGE_SYM_CLASS_LABEL)
            && symbol.value == 0
            && (symbol.aux_count == 0 || symbol.sym_type != 0)
            && object
                .sections
                .get((symbol.section_number as usize).wrapping_sub(1))
                .is_some_and(|s| s.size_of_raw_data.max(s.virtual_size) != 0)
        {
            names.insert(object.symbol_name(symbol));
        }
    }
    names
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
