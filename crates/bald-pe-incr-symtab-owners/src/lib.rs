#![forbid(unsafe_code)]
//! Which object a local of the COFF symbol table belongs to, which section an
//! address is in, and which names the inputs refer to.

use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_LABEL, IMAGE_SYM_CLASS_STATIC};
use bald_pe_incr_model::{OutputState, Resolved};
use bald_pe_incr_state::state::{State, name_key};
use bald_pe_incr_tables::headers::Headers;
use rustc_hash::{FxHashMap, FxHashSet};

/// Whether the output `section` holds a name besides `bounds`, its own. With no
/// contribution of an object, that is a common variable. An output merged into
/// another one holds none.
pub fn holds_common(state: &State, section: &[u8], bounds: [u128; 2]) -> bool {
    let out = state.outputs.iter().position(|o| o.name == section);
    let there = |key: u128, resolved: Resolved| {
        matches!(resolved, Resolved::Defined { out: at, .. } if Some(at as usize) == out) && !bounds.contains(&key)
    };
    let now = |key: u128| state.resolve_key(key).is_some_and(|resolved| there(key, resolved));
    !state.merges.iter().any(|(name, _)| name == section)
        && (state.names.iter().any(|(key, resolved)| there(key, resolved) && now(key))
            || state.added.to_vec().iter().any(|row| there(row.key, row.resolved())))
}

/// The contributions of the image before the patch: (start, end, object).
pub fn old_owners(state: &State) -> Vec<(u64, u64, usize)> {
    // Objects mostly contribute to an output in their order. Gathered by output, the ranges are a few long runs, which a
    // stable sort merges.
    let mut runs = vec![Vec::new(); state.outputs.len()];
    for (owner, object) in state.objects.iter().enumerate() {
        let mut add = |out: u32, off: u64, len: u64| {
            let out = (out & !bald_pe_incr_model::FIXED_RUN) as usize;
            let start = state.outputs[out].rva + off;
            runs[out].push((start, start + len, owner));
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
    let mut ranges = runs.concat();
    ranges.sort();
    ranges
}
/// The object whose contribution covers `rva`. dlltool members can have
/// section symbols even for empty contributions, which own just the start
/// address, where no other contribution covers it.
pub fn old_owner(owners: &[(u64, u64, usize)], rva: u64) -> Option<usize> {
    let last = owners.partition_point(|r| r.0 <= rva).checked_sub(1)?;
    let first = owners[..last].partition_point(|r| r.0 < owners[last].0);
    let empty = |r: &(u64, u64, usize)| r.0 == r.1;
    let covering = owners[first..=last].iter().filter(|r| rva < r.1 || empty(r) && rva == r.0);
    covering.map(|r| (empty(r), r.2)).min().map(|r| r.1)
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
    /// The contributions of each owner asked about: where each starts, and the last end of those up to it.
    spans: FxHashMap<usize, Vec<(u64, u64)>>,
}

impl<'a> Labels<'a> {
    pub fn new(state: &'a State<'a>, labels: &[(u32, u128)]) -> Self {
        let mut owners: FxHashMap<u128, Vec<usize>> = FxHashMap::default();
        for &(owner, key) in labels {
            owners.entry(key).or_default().push(owner as usize);
        }
        Self { state, owners, spans: FxHashMap::default() }
    }

    /// The object whose label `key` lies at `rva`, once for each label.
    pub fn take(&mut self, key: u128, rva: u64) -> Option<usize> {
        let owners = self.owners.get_mut(&key)?;
        let (state, spans) = (self.state, &mut self.spans);
        let at = owners.iter().position(|&owner| {
            let spans = spans.entry(owner).or_insert_with(|| contributions(state, owner));
            let before = &spans[..spans.partition_point(|&(start, _)| start <= rva)];
            before.last().is_some_and(|&(_, end)| rva <= end)
        })?;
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

    /// An object that defines the absolute local `key` (see
    /// `bald_pe_incr_symbol_policy::absolute_local`), once for each.
    pub fn take_absolute(&mut self, key: u128) -> Option<usize> {
        self.owners.get_mut(&key)?.pop()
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
            names.insert(object.symbol_name(&symbol));
        }
    }
    names
}

/// The contributions of `owner`, by where they start: each with the last end of those up to it.
fn contributions(state: &State, owner: usize) -> Vec<(u64, u64)> {
    let Some(object) = state.objects.get(owner) else { return Vec::new() };
    let span = |(out, off, len): (u32, u64, u64)| {
        let start = state.outputs[(out & !bald_pe_incr_model::FIXED_RUN) as usize].rva + off;
        (start, start + len)
    };
    let mut spans: Vec<(u64, u64)> = match &object.detail {
        Some(detail) => detail.sections.iter().map(|s| span((s.out, s.off, s.capacity))).collect(),
        None => object.ranges.iter().copied().map(span).collect(),
    };
    spans.sort_unstable();
    (1..spans.len()).for_each(|at| spans[at].1 = spans[at].1.max(spans[at - 1].1));
    spans
}

/// Whether an input refers to `name`: `undefined` are the names that the edited objects do not define.
pub fn referred(state: &State, undefined: &FxHashSet<&[u8]>, name: &[u8]) -> bool {
    // An import's slot is listed if only its jump is used, by the plain name.
    name.strip_prefix(b"__imp_").is_some_and(|plain| referred(state, undefined, plain))
        || !state.movable(name_key(name))
        || undefined.contains(name)
}

/// The image's sections by address, for the many symbols of a table: an image
/// can have thousands of sections, and to go through them all for each symbol
/// took minutes.
pub struct Places<'a> {
    outputs: &'a [OutputState],
    /// Each section's (address, size, number from one).
    sections: Vec<(u64, u64, i16)>,
    /// The addresses of the debug sections.
    debug: FxHashSet<u64>,
}

impl<'a> Places<'a> {
    pub fn new(headers: &Headers, outputs: &'a [OutputState]) -> Self {
        // The first output of an address counts.
        let sizes: FxHashMap<_, _> = outputs.iter().rev().map(|o| (o.rva, o.size)).collect();
        let sections = (1..=i16::MAX).zip(&headers.sections).map(|(number, s)| {
            let rva = u64::from(s.rva);
            (rva, sizes.get(&rva).copied().unwrap_or(u64::from(s.virtual_size)), number)
        });
        let mut sections: Vec<_> = sections.collect();
        sections.sort_by_key(|section| section.0);
        let debug = outputs.iter().filter(|o| bald_coff_types::section_family::is_dwarf(&o.name));
        Self { outputs, sections, debug: debug.map(|o| o.rva).collect() }
    }

    /// The place of `rva` in the image's sections: its offset and section number.
    pub fn locate(&self, rva: u64) -> Option<(u32, i16)> {
        let last = self.sections.partition_point(|section| section.0 <= rva).checked_sub(1)?;
        let (start, size, number) = self.sections[last];
        (rva - start < size.max(1)).then_some((u32::try_from(rva - start).ok()?, number))
    }

    /// [`Places::locate`] for a definition in the output section `out`.
    pub fn definition(&self, rva: u64, out: u32) -> Option<(u32, i16)> {
        let start = self.outputs.get(out as usize)?.rva;
        let at = self.sections.binary_search_by_key(&start, |section| section.0).ok()?;
        Some((u32::try_from(rva.checked_sub(start)?).ok()?, self.sections[at].2))
    }

    /// Whether `rva` is in a debug section.
    pub fn in_debug(&self, rva: u64) -> bool {
        let last = self.sections.partition_point(|section| section.0 <= rva).checked_sub(1);
        last.is_some_and(|last| self.debug.contains(&self.sections[last].0))
    }
}

/// Prove each symbol-bearing section of an edited object kept its old
/// slot and output. A symbol in sorted exception records needs a rebuild.
pub fn geometry_fixed(
    keys: &[Vec<u8>],
    old: Option<&bald_pe_incr_model::ObjectDetail>,
    object: &CoffObject<'_>,
    detail: &bald_pe_incr_model::ObjectDetail,
    pdata: &[usize],
) -> bool {
    let Some(old) = old else {
        return false;
    };
    let mut old_slot = bald_pe_incr_model::keys::first_by_key(&old.sections, |s| &s.key);
    let mut new_slot = bald_pe_incr_model::keys::first_by_key(&detail.sections, |s| &s.key);
    let mut previous = usize::MAX;
    object
        .symbols
        .iter()
        .filter(|s| {
            s.section_number > 0
                && matches!(s.storage_class, IMAGE_SYM_CLASS_EXTERNAL | IMAGE_SYM_CLASS_STATIC | IMAGE_SYM_CLASS_LABEL)
        })
        .all(|s| {
            let name = object.symbol_name(&s);
            if name.is_empty() || (s.storage_class == IMAGE_SYM_CLASS_STATIC && s.aux_count != 0 && s.sym_type == 0) {
                return true;
            }
            let si = s.section_number as usize - 1;
            // A successful section proof also covers its following symbols.
            if previous == si {
                return true;
            }
            previous = si;
            let Some(key) = keys.get(si) else {
                return false;
            };
            if pdata.binary_search(&si).is_ok() {
                return false;
            }
            let a = old_slot(key).map(|i| &old.sections[i]);
            let b = new_slot(key).map(|i| &detail.sections[i]);
            match (a, b) {
                (Some(a), Some(b)) => a.out == b.out && a.off == b.off,
                (None, None) => true,
                _ => false,
            }
        })
}

#[test]
fn an_address_is_in_the_section_that_holds_it() {
    let output = |name: &[u8], rva, size| OutputState {
        name: name.to_vec(),
        chars: 0,
        rva,
        file_off: 0,
        size,
        raw: size,
        reserve: (0, 0),
        cursor: 0,
    };
    let outputs = [
        output(b".text", 0x1000, 0x1800),
        output(b"unused", 0, 0),
        output(b".debug_info", 0x4000, 0x10),
        output(b".data", 0x3000, 0),
    ];
    let section = |rva, virtual_size| bald_pe_incr_tables::headers::SectionHeader {
        at: 0,
        name: [0; 8],
        virtual_size,
        rva,
        raw_size: 0,
        raw_offset: 0,
    };
    let headers = Headers {
        machine: 0,
        pe32: false,
        optional: 0,
        section_alignment: 0x1000,
        file_alignment: 0x200,
        dll_characteristics: 0,
        // A patch adds a section's header last; no output has the last one's address.
        sections: vec![section(0x1000, 1), section(0x4000, 1), section(0x3000, 1), section(0x5000, 8)],
    };
    let places = Places::new(&headers, &outputs);
    let located = [0xfff, 0x1000, 0x27ff, 0x2800, 0x3000, 0x3001, 0x400f, 0x5007, 0x5008].map(|rva| places.locate(rva));
    let expected = [None, Some((0, 1)), Some((0x17ff, 1)), None, Some((0, 3)), None, Some((15, 2)), Some((7, 4)), None];
    assert_eq!(located, expected);
    assert_eq!(places.definition(0x3004, 3), Some((4, 3)));
    assert_eq!((places.definition(0x10, 1), places.definition(0xfff, 0), places.definition(0, 9)), (None, None, None));
    assert_eq!([0x10, 0x1000, 0x4004].map(|rva| places.in_debug(rva)), [false, false, true]);
}
