//! Refresh COFF debugger records using the preceding contribution ownership;
//! preserve the table for fixed geometry and rebuild after section repairs.

use bald_binary_read::endian::{ByteOrder, Le};
use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_STATIC};
use bald_pe_incr_image::image::Image;
use bald_pe_incr_model::Resolved;
use bald_pe_incr_place::place::Layout;
use bald_pe_incr_state::state::{State, name_key};
use bald_pe_incr_symtab_owners::{
    Labels, holds_common, locate, locate_definition, old_owner, old_owners, referred, starting_locals, starts,
};
use bald_pe_incr_tables::headers::Headers;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

fn u32_at(bytes: &[u8], at: usize) -> Option<u32> {
    Some(u32::from_le_bytes(bytes.get(at..at.checked_add(4)?)?.try_into().ok()?))
}
fn string(bytes: &[u8], at: usize) -> Option<&[u8]> {
    Some(std::ffi::CStr::from_bytes_until_nul(bytes.get(at..)?).ok()?.to_bytes())
}
// A small overlay is cheaper to decode, compact and sort on one thread.
const PARALLEL_SYMBOLS: usize = 8192;

struct Row<'a> {
    name: &'a [u8],
    value: u32,
    section: i16,
    kind: u16,
    class: u8,
    owner: Option<usize>,
    source: bool,
    /// A local at the end of its owner's section, not inside it.
    label: bool,
}

impl<'a> Row<'a> {
    /// An external name that no object the patch read defines.
    fn linker(name: &'a [u8], value: u32, section: i16, kind: u16) -> Self {
        Self { name, value, section, kind, class: IMAGE_SYM_CLASS_EXTERNAL, owner: None, source: false, label: false }
    }
}
#[derive(Default)]
pub struct Overlay<'a> {
    rows: Vec<Row<'a>>,
    strings: &'a [u8],
    long_names: Vec<(usize, &'a [u8])>,
}

/// A rebuild can move values without changing the order of the strings.
/// Keep a matching prefix in the original image until the first difference.
struct Strings<'a> {
    old: &'a [u8],
    len: usize,
    bytes: Vec<u8>,
}

impl<'a> Strings<'a> {
    fn new(old: &'a [u8]) -> Self {
        let old = if old.is_empty() { &[4, 0, 0, 0] } else { old };
        Self { old, len: 4, bytes: Vec::new() }
    }

    fn push(&mut self, name: &[u8]) {
        let end = self.len + name.len();
        if self.bytes.is_empty() {
            if self.old.get(self.len..end).is_some_and(|s| std::ptr::eq(s, name) || s == name)
                && self.old.get(end) == Some(&0)
            {
                self.len = end + 1;
                return;
            }
            self.bytes.reserve(self.old.len());
            self.bytes.extend_from_slice(&self.old[..self.len]);
        }
        self.bytes.extend_from_slice(name);
        self.bytes.push(0);
        self.len = end + 1;
    }

    fn finish(mut self) -> Result<std::borrow::Cow<'a, [u8]>, String> {
        let size = u32::try_from(self.len).map_err(|_| "COFF strings exceed 4 GiB")?;
        if self.bytes.is_empty() {
            if self.len == self.old.len() {
                return Ok(std::borrow::Cow::Borrowed(self.old));
            }
            self.bytes.extend_from_slice(&self.old[..self.len]);
        }
        Le::put_at::<u32>(&mut self.bytes, 0, size);
        Ok(std::borrow::Cow::Owned(self.bytes))
    }
}

pub enum Plan<'a> {
    Absent,
    Fixed { at: usize, bytes: &'a [u8] },
    Rebuild(Option<Overlay<'a>>),
}

/// Avoid reading unrelated symbols when the edited objects preserve their
/// symbol coordinates, types, selected contributions and physical addresses.
pub fn prepare<'a>(
    par: &bald_par::Par,
    state: &State,
    headers: &Headers,
    objects: &[(usize, CoffObject<'_>)],
    layouts: &[Layout],
    image: &'a [u8],
    guard: bool,
) -> Result<Plan<'a>, String> {
    let at = u32_at(image, headers.optional - 12).ok_or("unreadable COFF symbol pointer")? as usize;
    let flags = state.symtab_policy.first().copied().unwrap_or(0);
    if at == 0 && flags & 1 == 0 {
        return Ok(Plan::Absent);
    }
    let gnu = flags & 8 != 0;
    let fixed = if flags & 1 == 0 {
        !gnu
    } else {
        !guard
            && (!gnu || gnu_fixed(state, headers, image))
            && objects.iter().zip(layouts).all(|((i, object), layout)| {
                let old = &state.objects[*i];
                if gnu
                    && (!layout.thunks.is_empty()
                        || old
                            .detail
                            .as_ref()
                            .is_none_or(|d| d.pinned != layout.detail.pinned || d.sections != layout.detail.sections))
                {
                    return false;
                }
                state.symbol_shapes.get(*i) == Some(&bald_pe_incr_symbol_policy::symbol_shape(object)) && {
                    let keys = state.section_keys.get(*i, object.data, || section_keys(par, object));
                    bald_pe_incr_symtab_owners::geometry_fixed(
                        &keys,
                        old.detail.as_ref(),
                        object,
                        &layout.detail,
                        &layout.pdata,
                    )
                }
            })
    };
    if fixed && at != 0 {
        let count = u32_at(image, headers.optional - 8).ok_or("unreadable COFF symbol count")? as usize;
        let strings = at
            .checked_add(count.checked_mul(18).ok_or("COFF record count overflows")?)
            .ok_or("COFF table overflows")?;
        let len = u32_at(image, strings).filter(|&n| n >= 4).ok_or("unreadable COFF string table")? as usize;
        let end = strings.checked_add(len).ok_or("COFF strings overflow")?;
        let bytes = image.get(at..end).ok_or("COFF overlay outside image")?;
        if end != image.len() {
            return Err("COFF overlay has an unrecognized trailer".into());
        }
        return Ok(Plan::Fixed { at, bytes });
    }
    Ok(Plan::Rebuild(capture(Some(par), state, headers, objects, image)?))
}

/// Used where placing the object noted none (a COMDAT it cannot read fails there).
fn section_keys(par: &bald_par::Par, object: &CoffObject<'_>) -> Vec<Vec<u8>> {
    let roles = bald_pe_comdat::comdat_info(object).unwrap_or_default();
    bald_pe_incr_model::keys::section_keys(par, object, &roles)
}

/// GNU script symbols can move without any change in the input symbol
/// tables. Require unchanged section numbers and extents, bindings (including
/// generated bounds), and the complete set of placed slots and pins.
fn gnu_fixed(state: &State, headers: &Headers, image: &[u8]) -> bool {
    if !state.moved.is_empty() || !state.added.unchanged(&state.names, |i| state.in_patch.contains(&(i as usize))) {
        return false;
    }
    let Some(previous) = Headers::parse(image) else { return false };
    let shape = |s: &bald_pe_incr_tables::headers::SectionHeader| (s.name, s.rva, s.virtual_size);
    let mut sizes = FxHashMap::default();
    previous.sections.iter().map(shape).eq(headers.sections.iter().map(shape))
        && previous.sections.iter().all(|s| sizes.insert(u64::from(s.rva), u64::from(s.virtual_size)).is_none())
        && state.outputs.iter().filter(|o| o.rva != 0).all(|o| sizes.get(&o.rva) == Some(&o.size))
}

fn raw_end(headers: &Headers, image: &Image<'_>) -> Result<usize, String> {
    let count = image.read(headers.optional - 18, 2).ok_or("unreadable section count")?;
    let count = u16::from_le_bytes(count[..].try_into().unwrap()) as usize;
    let first = headers.sections.first().ok_or("no section headers")?.at;
    let raw = image.read(first, count * 40).ok_or("unreadable section headers")?;
    let mut end = u32_at(image.base(), headers.optional + 60).ok_or("unreadable header size")? as usize;
    for row in raw.as_chunks::<40>().0 {
        end = end.max((u64::from(u32_at(row, 20).unwrap()) + u64::from(u32_at(row, 16).unwrap())) as usize);
    }
    Ok(end)
}

pub fn apply(
    plan: Plan<'_>,
    state: &State,
    headers: &Headers,
    objects: &[(usize, CoffObject<'_>)],
    layouts: &[Layout],
    imported: &[(Vec<u8>, u64, u32)],
    image: &mut Image<'_>,
) -> Result<(), String> {
    plan.apply(None, state, headers, objects, layouts, imported, image)
}

impl Plan<'_> {
    /// Apply a prepared COFF table, using the link's workers for a large rebuild.
    #[expect(clippy::too_many_arguments, reason = "the parallel-work token beside the patch's tables")]
    pub fn apply(
        self,
        par: Option<&bald_par::Par>,
        state: &State,
        headers: &Headers,
        objects: &[(usize, CoffObject<'_>)],
        layouts: &[Layout],
        imported: &[(Vec<u8>, u64, u32)],
        image: &mut Image<'_>,
    ) -> Result<(), String> {
        let overlay = match self {
            Plan::Absent => return Ok(()),
            Plan::Rebuild(overlay) => overlay,
            Plan::Fixed { at, bytes } if imported.is_empty() => {
                let end = raw_end(headers, image)?;
                let len = end.checked_add(bytes.len()).ok_or("COFF overlay size overflow")?;
                if at != end || image.len() != len || !image.matches(end, bytes) {
                    image.resize(len);
                    image.write(end, bytes)?;
                    image.write(
                        headers.optional - 12,
                        &u32::try_from(end).map_err(|_| "COFF overlay starts beyond 4 GiB")?.to_le_bytes(),
                    )?;
                }
                return Ok(());
            }
            Plan::Fixed { .. } => capture(par, state, headers, objects, image.base())?,
        };
        rewrite(par, overlay, state, headers, objects, layouts, imported, image)
    }
}

/// A zero-count overlay still owns the long section-name strings.
fn capture<'a>(
    par: Option<&bald_par::Par>,
    state: &State,
    headers: &Headers,
    objects: &[(usize, CoffObject<'_>)],
    image: &'a [u8],
) -> Result<Option<Overlay<'a>>, String> {
    let at = u32_at(image, headers.optional - 12).ok_or("unreadable COFF symbol pointer")? as usize;
    if at == 0 {
        return Ok((!state.symtab_policy.is_empty()).then(Overlay::default));
    }
    let count = u32_at(image, headers.optional - 8).ok_or("unreadable COFF symbol count")? as usize;
    let records_end = count.checked_mul(18).and_then(|n| at.checked_add(n)).ok_or("COFF symbol count overflows")?;
    let len = u32_at(image, records_end).filter(|&n| n >= 4).ok_or("unreadable COFF string table")? as usize;
    let strings = image
        .get(records_end..records_end.checked_add(len).ok_or("COFF strings overflow")?)
        .ok_or("COFF strings outside image")?;
    let metadata = bald_pe_incr_symbol_policy::decode(&state.symtab_policy)?;
    let linker_keys = &metadata.linker;
    let owners = old_owners(state);
    let mut labels = Labels::new(state, &metadata.labels);
    let mut starting = FxHashMap::default();
    let pins: FxHashMap<_, _> = state
        .objects
        .iter()
        .enumerate()
        .flat_map(|(i, o)| o.detail.iter().flat_map(move |d| d.pinned.iter().map(move |p| (p.key, i))))
        .collect();
    let records = image.get(at..records_end).ok_or("COFF record outside image")?.as_chunks::<18>().0;
    let read = |row: &'a [u8; 18]| -> Result<Row<'a>, &'static str> {
        if row[17] != 0 {
            return Err("COFF overlay has unsupported auxiliary records");
        }
        let name = if row[..4] == [0; 4] {
            string(strings, u32_at(row, 4).ok_or("bad COFF name")? as usize).ok_or("bad COFF string offset")?
        } else {
            row[..8].split(|&b| b == 0).next().unwrap()
        };
        let value = u32_at(row, 8).unwrap();
        let section = Le::get_at::<i16>(row, 12);
        let key = name_key(name);
        let source = row[16] == IMAGE_SYM_CLASS_STATIC
            || matches!(state.resolve_key(key), Some(Resolved::Defined { .. })) && !linker_keys.contains(&key)
            || pins.contains_key(&key);
        let owner = if section > 0 && source {
            let header = headers.sections.get(section as usize - 1).ok_or("bad COFF symbol section")?;
            if row[16] == IMAGE_SYM_CLASS_EXTERNAL {
                // A definition owns its name even when it shares an address.
                pins.get(&key).copied()
            } else {
                old_owner(&owners, u64::from(header.rva) + u64::from(value))
            }
        } else {
            None
        };
        Ok(Row { label: false, source, name, value, section, kind: Le::get_at::<u16>(row, 14), class: row[16], owner })
    };
    // End labels and absolute locals consume the recorded owners in
    // table order. Report the first bad record in that same order.
    let finish = |data: Result<Row<'a>, &'static str>| -> Result<Row<'a>, String> {
        let mut row = data?;
        let Row { name, value, section, source, class, .. } = row;
        if section > 0 && source && class != IMAGE_SYM_CLASS_EXTERNAL {
            let header = &headers.sections[section as usize - 1];
            let rva = u64::from(header.rva) + u64::from(value);
            let key = name_key(name);
            let edge = labels.take(key, rva);
            row.label = edge.is_some();
            let covering = row.owner;
            row.owner = edge.or_else(|| {
                let own = covering.filter(|&at| {
                    let mut lacks = |o| !starting.entry(at).or_insert_with(|| starting_locals(o)).contains(name);
                    !objects.iter().any(|(i, o)| *i == at && starts(&owners, at, rva) && lacks(o))
                });
                own.or_else(|| labels.take_empty(key)).or(covering)
            });
        } else if section == -1 && !metadata.absolute.contains(&name_key(name)) {
            row.owner = labels.take_absolute(name_key(&bald_pe_incr_symbol_policy::absolute_label(name, value)));
            row.label = row.owner.is_some();
        }
        // A jump is in the place its function had, which is no contribution now.
        if class == IMAGE_SYM_CLASS_STATIC && row.owner.is_none() && !bald_pe_incr_dwarf::names_jump(name) {
            return Err(format!("COFF local symbol `{}` has no contribution owner", String::from_utf8_lossy(name)));
        }
        Ok(row)
    };
    let rows = if let Some(par) = par.filter(|_| count >= PARALLEL_SYMBOLS) {
        par.iter(records).map(read).collect::<Vec<_>>().into_iter().map(finish).collect::<Result<_, _>>()?
    } else {
        records.iter().map(read).map(finish).collect::<Result<_, _>>()?
    };
    let mut long_names = Vec::new();
    for header in &headers.sections {
        if header.name[0] != b'/' {
            continue;
        }
        let text = header.name[1..].split(|&b| b == 0).next().unwrap();
        let offset =
            std::str::from_utf8(text).ok().and_then(|s| s.parse().ok()).ok_or("bad long section-name offset")?;
        long_names.push((header.at, string(strings, offset).ok_or("bad long section name")?));
    }
    Ok(Some(Overlay { rows, strings, long_names }))
}

/// New GNU sections acquire their linker-script bounds as well as storage.
/// The end of a section that changed its size (`.tls`) moves with it. Input
/// overrides keep their bindings.
pub fn refresh_bounds(state: &mut State) -> Result<(), String> {
    if state.symtab_policy.first().copied().unwrap_or(0) & 8 == 0 {
        return Ok(());
    }
    let policy = bald_pe_incr_symbol_policy::decode(&state.symtab_policy)?;
    let mut added = Vec::new();
    // Whether an object that patches laid out defines the name.
    let pinned =
        |key| state.objects.iter().filter_map(|o| o.detail.as_ref()).any(|d| d.pinned.iter().any(|p| p.key == key));
    for (section, start, end) in bounds() {
        if let Some((out, output)) = state.outputs.iter().enumerate().find(|(_, o)| o.name == section && o.rva != 0) {
            for (name, rva) in [(start, output.rva), (end, output.rva + output.size)] {
                let (key, now) = (name_key(name), Resolved::Defined { rva, out: out as u32 });
                let old = state.resolve(name);
                if old.is_none() {
                    added.push((key, now));
                } else if old != Some(now) && !source_defined(state, policy.flags, &policy.linker, key) && !pinned(key)
                {
                    if !state.movable(key) {
                        let name = String::from_utf8_lossy(name);
                        return Err(format!("`{name}`, which other objects refer to, moved with its section's end"));
                    }
                    added.push((key, now));
                }
            }
        }
    }
    drop(policy);
    for (key, resolved) in added {
        state.add(key, resolved);
    }
    Ok(())
}
/// Whether an input defines the bound `key` in the linker's place.
fn source_defined(state: &State, flags: u8, linker: &FxHashSet<u128>, key: u128) -> bool {
    if flags & 1 == 0 {
        return linker.contains(&key);
    }
    !linker.contains(&key)
        && state
            .names
            .search(key)
            .is_ok_and(|at| matches!(state.names.at(at).1, Resolved::Defined { .. } | Resolved::Absolute(_)))
}
/// Prove retirement against the recorded users and this patch's references.
#[inline(always)]
pub fn retire_bounds(
    state: &mut State,
    objects: &[(usize, CoffObject<'_>)],
    layouts: &[Layout],
    synthetic: &[u32],
) -> Result<(), String> {
    if state.symtab_policy.first().copied().unwrap_or(0) & 8 == 0 {
        return Ok(());
    }
    retire_bounds_present(state, objects, layouts, synthetic)
}

#[inline(never)]
fn retire_bounds_present(
    state: &mut State,
    objects: &[(usize, CoffObject<'_>)],
    layouts: &[Layout],
    synthetic: &[u32],
) -> Result<(), String> {
    let metadata = bald_pe_incr_symbol_policy::decode(&state.symtab_policy)?;
    let flags = metadata.flags;
    let identities = &metadata.linker;
    let mut live: FxHashSet<_> = synthetic.iter().copied().collect();
    for (_, object) in state.objects.iter().enumerate().filter(|(i, _)| !state.in_patch.contains(i)) {
        if let Some(detail) = &object.detail {
            live.extend(detail.sections.iter().map(|s| s.out & !bald_pe_incr_model::FIXED_RUN));
        } else {
            live.extend(object.ranges.iter().filter(|r| r.2 != 0).map(|r| r.0 & !bald_pe_incr_model::FIXED_RUN));
        }
    }
    for layout in layouts {
        live.extend(layout.detail.sections.iter().map(|s| s.out));
    }
    let pinned: FxHashSet<_> = state
        .objects
        .iter()
        .flat_map(|o| o.detail.iter().flat_map(|d| d.pinned.iter().map(|p| p.key)))
        .chain(layouts.iter().flat_map(|l| l.detail.pinned.iter().map(|p| p.key)))
        .collect();
    // Commons take room that no object's contributions list.
    let common = std::cell::OnceCell::new();
    for (section, start, end) in bounds() {
        if !state.outputs.iter().enumerate().any(|(i, o)| o.name == section && live.contains(&(i as u32))) {
            for name in [start, end] {
                let key = name_key(name);
                let source = source_defined(state, flags, identities, key);
                let absolute =
                    state.names.search(key).is_ok_and(|i| matches!(state.names.at(i).1, Resolved::Absolute(_)));
                if state.resolve(name).is_none()
                    || source
                    || absolute
                    || pinned.contains(&key)
                    || section == b".bss"
                        && *common.get_or_init(|| holds_common(state, section, [start, end].map(name_key)))
                {
                    continue;
                }
                let now_referred = objects.iter().any(|(_, object)| {
                    object.symbols.iter().any(|s| s.section_number == 0 && object.symbol_name(&s) == name)
                });
                if !state.movable(key) || now_referred {
                    return Err("an empty GNU output still has referenced section bounds".into());
                }
                state.add(key, Resolved::Gone);
            }
        }
    }
    Ok(())
}

fn bounds() -> [(&'static [u8], &'static [u8], &'static [u8]); 3] {
    [
        (b".data", b"__data_start__", b"__data_end__"),
        (b".bss", b"__bss_start__", b"__bss_end__"),
        (b".tls", b"___tls_start__", b"___tls_end__"),
    ]
}

/// Preserve unaffected rows and long-name offsets. Replaced owners provide
/// their selected source symbols anew; linker rows follow current resolution.
#[expect(clippy::too_many_arguments, reason = "the parallel-work token beside the patch's tables")]
fn rewrite(
    par: Option<&bald_par::Par>,
    overlay: Option<Overlay<'_>>,
    state: &State,
    headers: &Headers,
    objects: &[(usize, CoffObject<'_>)],
    layouts: &[Layout],
    imported: &[(Vec<u8>, u64, u32)],
    image: &mut Image<'_>,
) -> Result<(), String> {
    let Some(mut overlay) = overlay else { return Ok(()) };
    let metadata = bald_pe_incr_symbol_policy::decode(&state.symtab_policy)?;
    let policy = metadata.flags;
    let retain = &metadata.retain;
    let selected = |name: &[u8]| policy & 1 != 0 && (policy & 4 == 0 || retain.contains(name));
    let changed: FxHashMap<_, _> = objects.iter().zip(layouts).map(|((i, _), layout)| (*i, layout)).collect();
    // Only names the patch could add below need duplicate detection.
    // True marks definitions for which the old source row must also go.
    let reference = |s: &bald_coff_types::Symbol| {
        s.section_number <= 0
            && matches!(s.storage_class, IMAGE_SYM_CLASS_EXTERNAL | bald_coff_types::IMAGE_SYM_CLASS_WEAK_EXTERNAL)
    };
    let mut wanted = FxHashMap::<u128, bool>::default();
    for ((_, object), layout) in objects.iter().zip(layouts) {
        for (i, s) in object.symbols.iter().enumerate() {
            let definition = s.section_number > 0 && s.storage_class == IMAGE_SYM_CLASS_EXTERNAL;
            if definition || policy & 16 != 0 && reference(&s) {
                *wanted.entry(name_key(object.symbol_name(&s))).or_default() |=
                    definition && layout.actual[i] != bald_pe_write_plan::NO_RVA;
            }
        }
    }
    for (name, _, _) in imported {
        wanted.entry(name_key(name)).or_default();
    }
    if policy & 8 != 0 {
        for (_, start, end) in bounds() {
            for name in [start, end] {
                wanted.entry(name_key(name)).or_default();
            }
        }
    }
    let keep = |row: &mut Row, key, replaced| {
        // The object that now defines a replaced or moved name lists it anew.
        let external = row.class == IMAGE_SYM_CLASS_EXTERNAL;
        if row.source && (row.owner.is_none() && replaced || external && state.moved.contains_key(&key)) {
            return false;
        }
        let rva = headers.sections.get((row.section as usize).wrapping_sub(1));
        let rva = rva.map(|s| u64::from(s.rva) + u64::from(row.value));
        // Its jumps get their names again below.
        if !external && bald_pe_incr_dwarf::names_jump(row.name) {
            return !changed.values().any(|layout| layout.detail.pinned.iter().any(|pin| Some(pin.rva) == rva));
        }
        if let Some(layout) = row.owner.and_then(|i| changed.get(&i)) {
            // Shared COMDAT storage retained for untouched users remains live.
            return !row.label && rva.is_some_and(|rva| !layout.held(rva, || external.then(|| state.resolve_key(key))));
        }
        if !external || row.owner.is_some() {
            return true;
        }
        if !row.source && policy & 16 != 0 && !metadata.absolute.contains(&key) && !referred(state, objects, row.name) {
            return false;
        }
        match state.resolve_key(key) {
            Some(Resolved::Gone) => false,
            Some(Resolved::Absolute(value)) => {
                row.value = value as u32;
                row.section = -1;
                true
            }
            Some(Resolved::Defined { rva, out }) => {
                if let Some((value, section)) = locate_definition(headers, state, rva, out) {
                    row.value = value;
                    row.section = section;
                    true
                } else {
                    false
                }
            }
            Some(Resolved::Address(rva)) => {
                if let Some((value, section)) = locate(headers, state, rva) {
                    row.value = value;
                    row.section = section;
                    true
                } else {
                    false
                }
            }
            None => !state.added.get(key).is_some_and(|entry| entry.resolved() == Resolved::Gone),
        }
    };
    let decide = |row: &mut Row| {
        let key = name_key(row.name);
        let candidate = wanted.get(&key).copied();
        let check = candidate.is_some() && row.class == IMAGE_SYM_CLASS_EXTERNAL && !row.label;
        (keep(row, key, candidate.unwrap_or(false)), check)
    };
    // Classify and relocate independently, then compact in table order.
    // A key match only narrows the search. Compare complete spellings.
    let mut decisions = par
        .filter(|_| overlay.rows.len() >= PARALLEL_SYMBOLS)
        .map(|par| par.iter_mut(&mut overlay.rows).map(decide).collect::<Vec<_>>().into_iter());
    let mut listed = FxHashSet::default();
    overlay.rows.retain_mut(|row| {
        let (keep, check) = match &mut decisions {
            Some(d) => d.next().unwrap(),
            None => decide(row),
        };
        if keep && check {
            listed.insert(row.name);
        }
        keep
    });
    for ((owner, object), layout) in objects.iter().zip(layouts) {
        let mut at = 0;
        while at < object.symbols.len() {
            let index = at;
            let s = &object.symbols.at(index);
            at += 1 + usize::from(s.aux_count);
            let class = s.storage_class;
            let external = class == IMAGE_SYM_CLASS_EXTERNAL;
            if policy & 18 == 16
                && bald_pe_incr_symbol_policy::absolute_local(object, s).is_some()
                && selected(object.symbol_name(s))
            {
                overlay.rows.push(Row {
                    name: object.symbol_name(s),
                    value: s.value,
                    section: -1,
                    kind: s.sym_type,
                    class: IMAGE_SYM_CLASS_EXTERNAL,
                    owner: Some(*owner),
                    source: true,
                    label: true,
                });
            }
            if s.section_number <= 0
                || !(external || policy & 2 == 0 && bald_pe_incr_symbol_policy::lists_local(policy, s))
            {
                continue;
            }
            let class = if external { class } else { IMAGE_SYM_CLASS_STATIC };
            let name = object.symbol_name(s);
            if name.is_empty() || !selected(name) {
                continue;
            }
            let si = s.section_number as usize - 1;
            if !layout.is_placed(si) {
                continue;
            }
            if class == IMAGE_SYM_CLASS_EXTERNAL && listed.contains(name) {
                continue;
            }
            // `NO_RVA` is in no output. A name at the end of the last contribution
            // lies beyond its output.
            let rva = layout.actual[index];
            let end = || layout.outs[si].and_then(|out| locate_definition(headers, state, rva, out));
            let Some((value, section)) = locate(headers, state, rva).or_else(end) else {
                continue;
            };
            if state.outputs.iter().any(|o| {
                bald_coff_types::section_family::is_dwarf(&o.name)
                    && o.rva == u64::from(headers.sections[section as usize - 1].rva)
            }) {
                continue;
            }
            let row = Row::linker(name, value, section, s.sym_type);
            overlay.rows.push(Row { class, owner: Some(*owner), source: true, ..row });
            if class == IMAGE_SYM_CLASS_EXTERNAL {
                listed.insert(name);
            }
        }
    }
    // Only the generated jump names need storage of their own.
    let jumps: Vec<_> = objects
        .iter()
        .zip(layouts)
        .filter(|_| policy & 1 != 0)
        .flat_map(|((i, object), layout)| {
            bald_pe_incr_dwarf::named_jumps(state, object, layout).into_iter().map(move |(name, rva)| (*i, name, rva))
        })
        .collect();
    for (i, name, rva) in &jumps {
        let Some((value, section)) = locate(headers, state, *rva) else { continue };
        let (class, owner) = (IMAGE_SYM_CLASS_STATIC, Some(*i));
        overlay.rows.push(Row { class, owner, source: true, ..Row::linker(name, value, section, 0x20) });
    }
    // A direct-import/IAT alias transition can expose an already bound name;
    // it need not allocate a new directory entry to change the symbol table.
    if policy & 16 != 0 {
        for (_, object) in objects {
            for s in object.symbols.iter().filter(reference) {
                let name = object.symbol_name(&s);
                if !selected(name) || listed.contains(name) || bald_pe_incr_symbol_policy::unlisted(name) {
                    continue;
                }
                let key = name_key(name);
                let Some(resolved) = state.resolve(name) else {
                    continue;
                };
                let new_import = matches!(resolved, Resolved::Address(_))
                    && state.added.get(key).is_some_and(|entry| matches!(entry.resolved(), Resolved::Address(_)));
                if !metadata.linker.contains(&key)
                    && !new_import
                    && s.storage_class != bald_coff_types::IMAGE_SYM_CLASS_WEAK_EXTERNAL
                {
                    continue;
                }
                let (value, section) = match resolved {
                    Resolved::Defined { rva, out } => match locate_definition(headers, state, rva, out) {
                        Some(x) => x,
                        None => continue,
                    },
                    Resolved::Address(rva) => match locate(headers, state, rva) {
                        Some(x) => x,
                        None => continue,
                    },
                    Resolved::Absolute(value) => (value as u32, -1),
                    Resolved::Gone => continue,
                };
                let kind = if matches!(resolved, Resolved::Address(_)) {
                    state.importable.names.binary_search_by_key(&key, |entry| entry.0).ok().map_or(
                        if name.starts_with(b"__imp_") { 0 } else { 0x20 },
                        |i| {
                            if state.importable.entry(i).is_thunk() { 0x20 } else { 0 }
                        },
                    )
                } else {
                    0
                };
                overlay.rows.push(Row::linker(name, value, section, kind));
                listed.insert(name);
            }
        }
    }
    for (name, rva, _) in imported {
        if !selected(name) || listed.contains(name.as_slice()) || policy & 16 != 0 && !referred(state, objects, name) {
            continue;
        }
        if let Some((value, section)) = locate(headers, state, *rva) {
            let thunk = (state.importable.names.binary_search_by_key(&name_key(name), |entry| entry.0))
                .is_ok_and(|at| state.importable.entry(at).is_thunk())
                && matches!(state.resolve(name), Some(Resolved::Address(_)));
            overlay.rows.push(Row::linker(name, value, section, if thunk { 0x20 } else { 0 }));
            listed.insert(name.as_slice());
        }
    }
    if policy & 8 != 0 {
        for (_, start, end) in bounds() {
            for name in [start, end] {
                if !selected(name) || listed.contains(name) {
                    continue;
                }
                if let Some(Resolved::Defined { rva, out }) = state.resolve(name)
                    && let Some((value, section)) = locate_definition(headers, state, rva, out)
                {
                    overlay.rows.push(Row::linker(name, value, section, 0));
                    listed.insert(name);
                }
            }
        }
    }
    let compare = |a: &Row, b: &Row| {
        a.owner
            .unwrap_or(usize::MAX)
            .cmp(&b.owner.unwrap_or(usize::MAX))
            .then_with(|| if a.owner.is_none() { a.name.cmp(b.name) } else { std::cmp::Ordering::Equal })
    };
    // These are stable sorts: a single owner's labels and equal unowned
    // names remain in their original order.
    if let Some(par) = par.filter(|_| overlay.rows.len() >= PARALLEL_SYMBOLS) {
        par.sort_by(&mut overlay.rows, compare);
    } else {
        overlay.rows.sort_by(compare);
    }
    let mut strings = Strings::new(overlay.strings);
    for (at, name) in &overlay.long_names {
        let text = format!("/{}", strings.len);
        if text.len() > 8 {
            return Err("COFF section-name offset exceeds header field".into());
        }
        let mut bytes = [0u8; 8];
        bytes[..text.len()].copy_from_slice(text.as_bytes());
        image.write(*at, &bytes)?;
        strings.push(name);
    }
    let mut records = Vec::with_capacity(overlay.rows.len() * 18);
    for row in &overlay.rows {
        let mut bytes = [0u8; 18];
        if row.name.len() <= 8 {
            bytes[..row.name.len()].copy_from_slice(row.name);
        } else {
            let offset = u32::try_from(strings.len).map_err(|_| "COFF strings exceed 4 GiB")?;
            Le::put_at::<u32>(&mut bytes, 4, offset);
            strings.push(row.name);
        }
        Le::put_at::<u32>(&mut bytes, 8, row.value);
        Le::put_at(&mut bytes, 12, row.section);
        Le::put_at::<u16>(&mut bytes, 14, row.kind);
        bytes[16] = row.class;
        records.extend_from_slice(&bytes);
    }
    let strings = strings.finish()?;
    // Tables can have resized or retired .reloc since capture. Read the live
    // headers, keeping the overlay immediately after all current raw sections.
    let end = raw_end(headers, image)?;
    if overlay.rows.is_empty() && overlay.long_names.is_empty() {
        image.resize(end);
        image.write(headers.optional - 12, &[0; 8])?;
        return Ok(());
    }
    let pointer = u32::try_from(end).map_err(|_| "COFF overlay starts beyond 4 GiB")?;
    let count = u32::try_from(overlay.rows.len()).map_err(|_| "too many COFF symbols")?;
    image.resize(
        end.checked_add(records.len())
            .and_then(|n| n.checked_add(strings.len()))
            .ok_or("COFF overlay size overflow")?,
    );
    image.write(end, &records)?;
    let at = end + records.len();
    if !matches!(&strings, std::borrow::Cow::Borrowed(old) if image.matches(at, old)) {
        image.write(at, &strings)?;
    }
    image.write(headers.optional - 12, &pointer.to_le_bytes())?;
    image.write(headers.optional - 8, &count.to_le_bytes())?;
    Ok(())
}

/// GNU linker public names whose current membership follows generated storage.
pub fn public_names() -> [&'static [u8]; 24] {
    [
        b"__data_start__",
        b"__data_end__",
        b"__bss_start__",
        b"__bss_end__",
        b"___tls_start__",
        b"___tls_end__",
        b"__IAT_start__",
        b"__IAT_end__",
        b"__RUNTIME_PSEUDO_RELOC_LIST__",
        b"___RUNTIME_PSEUDO_RELOC_LIST__",
        b"__RUNTIME_PSEUDO_RELOC_LIST_END__",
        b"___RUNTIME_PSEUDO_RELOC_LIST_END__",
        b"__rt_psrelocs_start",
        b"__rt_psrelocs_end",
        b"__guard_fids_table",
        b"___guard_fids_table",
        b"__guard_iat_table",
        b"___guard_iat_table",
        b"__guard_longjmp_table",
        b"___guard_longjmp_table",
        b"__guard_eh_cont_table",
        b"___guard_eh_cont_table",
        b"__safe_se_handler_table",
        b"___safe_se_handler_table",
    ]
}
pub fn public_bounds(state: &State) -> Vec<(Vec<u8>, u64, u32)> {
    if state.symtab_policy.first().copied().unwrap_or(0) & 8 == 0 {
        return Vec::new();
    }
    public_names()
        .into_iter()
        .filter_map(|name| match state.resolve(name) {
            Some(Resolved::Defined { rva, out }) => Some((name.to_vec(), rva, out)),
            _ => None,
        })
        .collect()
}
/// Refresh GNU IAT bounds, including an empty retained `.idata`; input definitions win.
pub fn refresh_iat(state: &mut State, headers: &Headers, image: &Image<'_>) -> Result<Vec<u128>, String> {
    let policy = bald_pe_incr_symbol_policy::decode(&state.symtab_policy)?;
    if policy.flags & 8 == 0 {
        return Ok(Vec::new());
    }
    let (rva, size) = current_iat(headers, image)?;
    let empty = (size == 0)
        .then(|| state.outputs.iter().enumerate().find(|(_, out)| out.name == b".idata" && out.rva != 0))
        .flatten()
        .map(|(out, output)| Resolved::Defined { rva: output.rva + output.size, out: out as u32 });
    let mut changes = Vec::new();
    for (name, address) in [(b"__IAT_start__".as_slice(), rva), (b"__IAT_end__".as_slice(), rva + size)] {
        let key = name_key(name);
        let source = if policy.flags & 1 != 0 {
            !policy.linker.contains(&key) && state.names.search(key).is_ok()
        } else {
            policy.linker.contains(&key)
        };
        if source {
            continue;
        }
        let value = if size == 0 {
            empty.unwrap_or(Resolved::Gone)
        } else {
            let out = state
                .outputs
                .iter()
                .position(|o| o.rva <= rva && rva < o.rva + o.size)
                .ok_or("current IAT has no output section")?;
            Resolved::Defined { rva: address, out: out as u32 }
        };
        if state.resolve_key(key).unwrap_or(Resolved::Gone) != value {
            changes.push((key, value));
        }
    }
    drop(policy);
    let keys = changes.iter().map(|&(key, _)| key).collect();
    for (key, value) in changes {
        state.add(key, value);
    }
    Ok(keys)
}

// New incremental import tables may live outside the original IAT directory
// in writable reserves. Derive debugger bounds from the current descriptors.
fn current_iat(headers: &Headers, image: &Image<'_>) -> Result<(u64, u64), String> {
    let read = |rva, size| {
        let at = headers.file_offset(rva).ok_or("import table has no raw storage")?;
        image.read(at as usize, size).map(|b| b.into_owned()).ok_or("unreadable import table")
    };
    let dir = image.read(headers.directory_at(1), 8).ok_or("unreadable import directory")?;
    let rva = u64::from(u32_at(&dir, 0).ok_or("missing import RVA")?);
    let size = u32_at(&dir, 4).ok_or("missing import size")? as usize;
    if rva == 0 || size == 0 {
        return Ok((0, 0));
    }
    let directory = read(rva, size)?;
    let width = if headers.pe32 { 4 } else { 8 };
    let mut bounds = None::<(u64, u64)>;
    for row in bald_pe_incr_tables::imports::descriptors(&directory).as_chunks::<20>().0 {
        let address = u64::from(u32_at(row, 16).ok_or("missing IAT RVA")?);
        let lookup = u64::from(u32_at(row, 0).ok_or("missing import lookup RVA")?);
        let lookup = if lookup == 0 { address } else { lookup };
        let mut count = 0u64;
        loop {
            let entry = read(lookup.checked_add(count * width).ok_or("import lookup overflows")?, width as usize)?;
            count += 1;
            if entry.iter().all(|&byte| byte == 0) {
                break;
            }
        }
        let end = address.checked_add(count * width).ok_or("IAT extent overflows")?;
        bounds = Some(bounds.map_or((address, end), |(first, last)| (first.min(address), last.max(end))));
    }
    Ok(bounds.map_or((0, 0), |(first, end)| (first, end - first)))
}

#[test]
fn borrow_only_complete_unchanged_coff_strings() {
    fn encoded(names: &[&[u8]]) -> Vec<u8> {
        let mut bytes = vec![0; 4];
        for name in names {
            bytes.extend_from_slice(name);
            bytes.push(0);
        }
        let length = bytes.len() as u32;
        Le::put_at(&mut bytes, 0, length);
        bytes
    }
    let names: [&[u8]; 3] = [b".debug_str", b"first_global", b"last_global"];
    let old = encoded(&names);
    for input in [old.as_slice(), &[]] {
        for next in [
            &names[..],
            &[&old[4..14], names[1], names[2]],
            &names[..2],
            &[names[0], names[2], names[1]],
            &[names[0], b"first_glob", names[2]],
            &[names[0], names[1], b"next_global"],
            &[names[0], names[1], names[2], names[2]],
        ] {
            let mut table = Strings::new(input);
            for name in next {
                table.push(name);
            }
            let bytes = table.finish().unwrap();
            assert_eq!(matches!(bytes, std::borrow::Cow::Borrowed(_)), next == names && !input.is_empty());
            assert_eq!(bytes.as_ref(), encoded(next));
        }
    }
}
