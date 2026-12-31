//! Lay a changed object out again: each section in its old slot if it
//! fits, else at its output section's reserve, with every external
//! definition other objects may reference kept at its old address.
use bald_coff::CoffObject;
use bald_coff_types::{
    IMAGE_SCN_CNT_CODE, IMAGE_SCN_CNT_UNINITIALIZED_DATA, IMAGE_SYM_CLASS_EXTERNAL, align_of_characteristics,
};
use bald_pe_comdat::Comdat;
use bald_pe_incr_model::{ObjectDetail, Pinned, Resolved, SectionState, keys::keeps_copy, slots::furthest};
use bald_pe_incr_state::state::State;
use bald_pe_write_plan::NO_RVA;
use rustc_hash::FxHashMap;

/// A placed section of the changed object.
#[repr(transparent)]
pub struct Placed(Placement);

/// Read-only coordinates. A boundary can move only by giving up its bytes.
pub struct Placement {
    pub section: usize,
    pub out: u32,
    pub off: u64,
    pub capacity: u64,
    backing: Backing,
}

impl std::ops::Deref for Placed {
    type Target = Placement;

    fn deref(&self) -> &Placement {
        &self.0
    }
}

enum Backing {
    ZeroFill { code: bool },
    Initialized { code: bool },
}

/// Only initialized placements can supply bytes to the image writer.
pub struct FileBacked<'a>(&'a Placed);

impl Placed {
    pub fn move_boundary(&mut self, off: u64) {
        self.0.off = off;
        self.0.capacity = 0;
    }

    pub fn file_backed(&self) -> Option<FileBacked<'_>> {
        match self.backing {
            Backing::ZeroFill { .. } => None,
            Backing::Initialized { .. } => Some(FileBacked(self)),
        }
    }

    fn code(&self) -> bool {
        match self.backing {
            Backing::Initialized { code } | Backing::ZeroFill { code } => code,
        }
    }
}

impl FileBacked<'_> {
    pub fn padding(&self, raw: u64) -> (usize, u64, bool) {
        // A reused gap may extend into the loader's zero-filled tail.
        let p = self.0;
        (p.capacity.min(raw.saturating_sub(p.off)) as usize, p.off, p.code())
    }
}

pub struct Layout {
    /// Current @feat.00 bits, collected by the existing symbol pass.
    pub features: u32,
    pub placed: Vec<Placed>,
    /// Contributions with external definitions that can be retained as COMDATs.
    pub shared: Vec<bool>,
    /// `.pdata` sections in increasing input index order, searched by the symbol-table proof.
    pub pdata: Vec<usize>,
    /// Each input section's output section, if placed.
    pub outs: Vec<Option<u32>>,
    /// Each symbol's address in the new layout, or NO_RVA.
    pub actual: Vec<u64>,
    /// The address other code uses: a pinned definition's old one.
    pub public: Vec<u64>,
    /// A jump at each moved pinned function's old address: (old, new).
    pub thunks: Vec<(u64, u64)>,
    /// Old slots no section reuses: (output, offset, capacity, code).
    pub freed: Vec<(u32, u64, u64, bool)>,
    /// Every old slot, as sorted RVA ranges, none ending before an earlier one.
    pub old_ranges: Vec<(u64, u64)>,
    pub detail: ObjectDetail,
    /// External definitions new to the image, or moved because nothing
    /// else used them: (name, RVA, output, function type).
    pub new_names: Vec<(Vec<u8>, u64, u32, bool)>,
    /// Names the object stopped defining that nothing else used.
    pub gone_names: Vec<u128>,
    /// Its `discarded_comdats` and `contents_comdats` as this patch lays it out.
    pub comdats: (u64, u64),
}

impl Layout {
    /// Whether an old slot held a name at `rva`. One at its end, or in an empty
    /// slot, may be the next slot's: this one held it if the name resolves
    /// elsewhere `now` (`None`: not known).
    pub fn held(&self, rva: u64, now: impl Fn() -> Option<Option<Resolved>>) -> bool {
        let moved = || now().is_some_and(|now| !matches!(now, Some(Resolved::Defined { rva: now, .. }) if now == rva));
        let last = self.old_ranges.partition_point(|&(start, _)| start <= rva).checked_sub(1);
        last.map(|at| self.old_ranges[at].1).is_some_and(|end| rva < end || rva == end && moved())
    }

    /// Ordinary placements populate `outs`. Unwind records go directly to the exception table.
    pub fn is_placed(&self, section: usize) -> bool {
        self.outs.get(section).is_some_and(Option::is_some) || self.pdata.binary_search(&section).is_ok()
    }
}

/// The output section that receives `.pdata`, including an explicit merge.
pub fn pdata_output(state: &State) -> Option<u32> {
    bald_pe_incr_model::output_named(&state.outputs, &state.merges, b".pdata")
}

fn aligned_offset(base: u64, offset: u64, align: u64) -> u64 {
    (base + offset).next_multiple_of(align) - base
}

/// One exception-table record of the image.
pub struct Unwind {
    /// Its function's start.
    pub begin: u64,
    /// Where its unwind data lies, none when packed into the record.
    pub data: Option<u64>,
    /// Whether that data stands alone: no handler or language data, no chain.
    pub alone: bool,
}

/// The image's exception-table records for functions starting in
/// `start..end`, or none when the table cannot be read.
pub type Unwinds<'a> = &'a dyn Fn(u64, u64) -> Option<Vec<Unwind>>;
/// The bytes the image file holds at an offset, if it holds that many.
pub type ImageBytes<'a> = &'a dyn Fn(usize, usize) -> Option<std::borrow::Cow<'a, [u8]>>;

pub fn place(
    par: &bald_par::Par,
    state: &mut State,
    oi: usize,
    object: &CoffObject<'_>,
    invariants: Option<u64>,
    unwinds: Unwinds<'_>,
    image: ImageBytes<'_>,
) -> Result<Layout, crate::refusal::Refusal> {
    if object.header.machine != state.machine {
        return Err(format!("{} changes COFF machine", object.name).into());
    }
    let roles = bald_pe_comdat::comdat_info(object).map_err(|e| e.to_string())?;
    // Each COMDAT leader's name key (0 for other sections), hashed once:
    // selection and the discarded-copy checks below look them all up, and a
    // Debug object can hold tens of thousands.
    let leader_keys: Vec<u128> = {
        use rayon::prelude::*;
        let key = |role: &Option<Comdat>| match role {
            Some(Comdat::Leader { key, .. }) => bald_pe_incr_state::state::name_key(key.name(object)),
            _ => 0,
        };
        if roles.len() < 1024 { roles.iter().map(key).collect() } else { par.iter(&roles).map(key).collect() }
    };
    if roles
        .iter()
        .any(|role| matches!(role, Some(Comdat::Leader { selection: bald_pe_comdat::LeaderMode::AUTO_RTFM_ANY, .. })))
    {
        return Err(format!("{} has an AutoRTFM COMDAT that requires selection", object.name).into());
    }
    let keys = state.section_keys.get(oi, object.data, || bald_pe_incr_model::keys::section_keys(par, object, &roles));
    let detail = state.objects[oi].detail.as_ref().ok_or_else(|| format!("{} has no patch record yet", object.name))?;
    // The C runtime's control-flow guard pointers (`.00cfg`, merged into
    // `.rdata`), which the load config names and the loader writes, change
    // only in a full link. No object an edit loop changes contributes any;
    // one a changed table replays, unchanged, keeps them where they were.
    let cfg = |name: &[u8]| {
        let name = name.split(|&b| b == 0).next().unwrap_or_default();
        bald_pe_write_plan::canonical(name) == b".00cfg"
    };
    let pointers = detail.sections.iter().any(|s| cfg(&s.key))
        || (0..object.sections.len()).any(|si| cfg(object.section_name_at(si)));
    let moved_pointers = || format!("{} contributes to .00cfg, the loader's guard pointers", object.name);
    if pointers && bald_pe_write_plan::coff_bytes_digest(object.data) != Some(state.objects[oi].digest) {
        return Err(moved_pointers().into());
    }
    // A link without /ENTRY infers its entry point and subsystem from which
    // of these the image defines (`main_definitions`); a patch keeps both.
    let mains: [&[u8]; 4] = if state.machine == bald_coff_types::IMAGE_FILE_MACHINE_I386 {
        [b"_main", b"_wmain", b"_WinMain@16", b"_wWinMain@16"]
    } else {
        [b"main", b"wmain", b"WinMain", b"wWinMain"]
    };
    let mut defined = [false; 4];
    for s in object.symbols.iter() {
        if s.storage_class == IMAGE_SYM_CLASS_EXTERNAL && s.section_number > 0 {
            let name = object.symbol_name(&s);
            (mains.iter().zip(&mut defined)).for_each(|(m, d)| *d |= *m == name);
        }
    }
    for (name, now) in mains.into_iter().zip(defined) {
        // One an earlier patch moved is found by its jump, which no object owns.
        let before = matches!(state.resolve(name), Some(Resolved::Defined { rva, .. })
            if state.owner_of(rva) == Some(oi)
                || detail.pinned.iter().any(|p| p.rva == rva && p.key == bald_pe_incr_state::state::name_key(name)));
        if now != before {
            return Err(format!(
                "{} {} `{}`, which can choose the entry point and subsystem",
                object.name,
                if now { "now defines" } else { "no longer defines" },
                String::from_utf8_lossy(name)
            )
            .into());
        }
    }
    use rayon::prelude::*;
    let old: FxHashMap<&[u8], &SectionState> = detail.sections.iter().map(|s| (s.key.as_slice(), s)).collect();
    let key = bald_pe_incr_state::state::name_key;
    // Each external symbol's name key (0 for others): a Debug object has tens of thousands.
    let external = |s: bald_coff_types::Symbol| {
        if s.storage_class == IMAGE_SYM_CLASS_EXTERNAL { key(object.symbol_name(&s)) } else { 0 }
    };
    let symbol_keys: Vec<u128> = match object.symbols.len() {
        ..1024 => object.symbols.iter().map(external).collect(),
        _ => object.symbols.par_iter(par).map(external).collect(),
    };
    // Keeping a usable public entry avoids dirtying loader-table pages for
    // an ordinary code edit. Data and incompatible entries still move.
    let mut code_roots: FxHashMap<_, _> = detail
        .pinned
        .iter()
        .filter(|p| {
            p.thunk_room >= state.jump_len()
                && state.code.entry.is_empty()
                && state.roots.as_ref().is_some_and(|r| r.address_cell(p.key))
        })
        .map(|p| (p.key, p.rva))
        .collect();
    if !code_roots.is_empty() {
        let current: rustc_hash::FxHashSet<_> = object
            .symbols
            .iter()
            .zip(&symbol_keys)
            .filter_map(|(symbol, &key)| {
                if symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL || symbol.section_number <= 0 {
                    return None;
                }
                let section = &object.sections[symbol.section_number as usize - 1];
                if section.characteristics & IMAGE_SCN_CNT_CODE == 0 {
                    return None;
                }
                let &rva = code_roots.get(&key)?;
                (symbol.value != 0 || rva.is_multiple_of(align_of_characteristics(section.characteristics)))
                    .then_some(key)
            })
            .collect();
        code_roots.retain(|key, _| current.contains(key));
    }
    let goes = |p: &Pinned| (!code_roots.contains_key(&p.key) && state.movable(p.key)).then_some(p.key);
    let unused_names: rustc_hash::FxHashSet<u128> = match detail.pinned.len() {
        ..1024 => detail.pinned.iter().filter_map(goes).collect(),
        _ => par.iter(&detail.pinned).filter_map(goes).collect(),
    };
    let unused = |key: u128| unused_names.contains(&key);
    let pinned: FxHashMap<u128, &Pinned> =
        detail.pinned.iter().filter(|p| !unused(p.key)).map(|p| (p.key, p)).collect();
    let own: rustc_hash::FxHashSet<u128> = detail.pinned.iter().map(|p| p.key).collect();
    if let Some(name) = bald_pe_incr_chain_names::chain_change(state, oi, object, &symbol_keys) {
        return Err(format!(
            "{} changes whether {name}, which an /ALTERNATENAME names, is referenced or defined",
            object.name,
        )
        .into());
    }
    if let Some(name) = bald_pe_incr_place_aliases::alias_over_member(state, oi, object) {
        return Err(format!(
            "{} gives `{}` a weak alias, which an archive member defines",
            object.name,
            String::from_utf8_lossy(name)
        )
        .into());
    }
    // Exports, aliases and other directives are the full link's to apply.
    if invariants.unwrap_or_else(|| bald_pe_incr_refs::policy::invariants_digest(object))
        != state.objects[oi].invariants
    {
        return Err(format!("{}'s fixed bindings or directives changed", object.name).into());
    }
    // The invariants leave /FAILIFMISMATCH out: an object may keep, drop or
    // add one only where the image already agrees on that key and value.
    for argument in object.directive_values(bald_coff_directive_option::DirectiveOption::FailIfMismatch) {
        let agreed = bald_coff_directive_option::key_value(argument).is_some_and(|pair| {
            state.fail_if_mismatch.as_ref().is_some_and(|pairs| {
                pairs.binary_search_by(|(key, value)| (key.as_slice(), value.as_slice()).cmp(&pair)).is_ok()
            })
        });
        if !agreed {
            return Err(format!(
                "{} requires /FAILIFMISMATCH:{}, which the image does not already agree on",
                object.name,
                String::from_utf8_lossy(argument)
            )
            .into());
        }
    }
    if let Some(name) = (object.symbols.iter().zip(&symbol_keys)).find_map(|(s, &k)| {
        (s.section_number == 0
            && s.storage_class == IMAGE_SYM_CLASS_EXTERNAL
            && bald_pe_incr_model::LocalImportOwner::warns(&state.local_imports, k, oi))
        .then(|| object.symbol_name(&s))
    }) {
        return Err(format!(
            "{} newly refers to `{}`, a local import a full link warns of (LNK4217)",
            object.name,
            String::from_utf8_lossy(name)
        )
        .into());
    }
    if let Some(entry) = state.missing_entry
        && (object.symbols.iter().zip(&symbol_keys))
            .any(|(s, &k)| s.storage_class == IMAGE_SYM_CLASS_EXTERNAL && s.section_number > 0 && k == entry)
    {
        return Err(format!("{} defines the entry point the image lacks", object.name).into());
    }
    let born = state.objects[oi].is_unrecorded() && bald_rustc_unit_name::is_unit(&object.name);
    let keep =
        bald_pe_incr_select::selection(par, (object, born), &roles, &keys, &old, &own, state, Some(&leader_keys))?;
    if let Some(name) =
        bald_pe_incr_select::discards::policy_change(par, state, object, (&roles, &symbol_keys), &keep, &own)
    {
        let name = String::from_utf8_lossy(name);
        return Err(format!("{} changes the COMDAT selection of `{name}`", object.name).into());
    }
    // A COMDAT kept by comparing contents might now select another copy,
    // unless the object's copies are as they were (`comdat_selection_digest`).
    let comdats = bald_pe_incr_refs::policy::comdat_digests(par, object, &roles, |si| keep[si] == Some(false));
    if comdats.0 != state.objects[oi].discarded_comdats {
        let contents = roles.iter().any(|role| {
            matches!(role, Some(Comdat::Leader { selection, .. })
                if selection.content_sensitive())
        });
        // Its copies selected by contents as they were, each such choice is
        // too, and only its other discards need a proof.
        let contents_hold = contents && comdats.1 == state.objects[oi].contents_comdats;
        if contents && !contents_hold {
            return Err(format!("{} has a COMDAT selected by its contents", object.name).into());
        }
        let Some(shadowed) = bald_pe_incr_select::discards::hold(
            par,
            state,
            oi,
            object,
            (&roles, &leader_keys),
            &keep,
            image,
            contents_hold,
        ) else {
            return Err(format!("{} changes discarded COMDAT definitions", object.name).into());
        };
        state.shadowed.extend(shadowed);
        state.shadowed.sort_unstable();
        state.shadowed.dedup();
    }
    // A full link would keep an earlier object's copy: the two must stay alike.
    if let Some(key) =
        bald_pe_incr_select::discards::shadowed_change(state, (oi, object), (&roles, &leader_keys), &keep, image)
    {
        let name = String::from_utf8_lossy(key);
        return Err(format!("{} changes its copy of `{name}`, which an earlier object also holds", object.name).into());
    }
    // A COMDAT new to the image that this object keeps: objects placed
    // after it discard their copies, as a full link keeps the first.
    for (si, role) in roles.iter().enumerate() {
        if let Some(Comdat::Leader { selection, .. }) = role
            && keep[si] == Some(true)
        {
            let k = leader_keys[si];
            if state.names.search(k).is_err() {
                state.patch_comdats.entry(k).or_insert(selection.wire());
            }
        }
    }
    if state.symtab_policy.first().copied().unwrap_or(0) & 8 != 0 {
        // GNU's script bounds cover the exact CRT input extent. Preserve native
        // body edits, but replay the script if entries appear, disappear or resize.
        for (si, header) in object.sections.iter().enumerate() {
            if keep[si] != Some(true) || !object.section_name_at(si).starts_with(b".CRT$") {
                continue;
            }
            let len = header.contribution_size();
            if old.get(keys[si].as_slice()).is_none_or(|slot| slot.capacity != u64::from(len)) {
                return Err("GNU CRT geometry changed its linker-script bounds".into());
            }
        }
        let runtime_row = |key: &[u8], slot: &SectionState| {
            key.starts_with(b".CRT$")
                || key.len() == 19 && key[0] == 0 && key[2] == 1 && state.outputs[slot.out as usize].name == b".rdata"
        };
        if old.iter().any(|(key, slot)| runtime_row(key, slot)) {
            let kept: rustc_hash::FxHashSet<_> = keys
                .iter()
                .enumerate()
                .filter(|(si, _)| keep[*si] == Some(true))
                .map(|(_, key)| key.as_slice())
                .collect();
            if old.iter().any(|(key, slot)| runtime_row(key, slot) && !kept.contains(*key)) {
                return Err("GNU CRT geometry changed its linker-script bounds".into());
            }
        }
    }
    let jump_len = state.jump_len();
    let spare = state.spare_initializers();
    let mut spare_used = state.spare_used;
    let guard_name: &[u8] =
        if state.machine == bald_coff_types::IMAGE_FILE_MACHINE_I386 { b"___guard_flags" } else { b"__guard_flags" };
    let guard = matches!(
        state.resolve(guard_name),
        Some(bald_pe_incr_model::Resolved::Absolute(flags)) if flags & 0x400 != 0
    );

    // Each section's pinned definitions: (offset in the section, old address).
    let mut section_pins: FxHashMap<usize, Vec<(u64, u64)>> = FxHashMap::default();
    for (symbol, k) in object.symbols.iter().zip(&symbol_keys) {
        if symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL
            && symbol.section_number > 0
            && let Some(pin) = pinned.get(k)
        {
            section_pins
                .entry(symbol.section_number as usize - 1)
                .or_default()
                .push((u64::from(symbol.value), pin.rva));
        }
    }
    let mut placed = Vec::new();
    let mut pdata = Vec::new();
    let mut reused = rustc_hash::FxHashSet::default();
    let mut sections = Vec::new();
    let mut cursors: Vec<u64> = state.outputs.iter().map(|o| o.cursor).collect();
    let mut gaps = bald_pe_incr_gaps::Gaps::new(&detail.sections, &detail.pinned, &state.outputs);
    // This object's ordered-table rows by key, the first kept: scanning them
    // all per section took 49 s of a patch replaying 844 MSVC Debug objects.
    let mut projected_rows: FxHashMap<&[u8], &_> = FxHashMap::default();
    for row in state.ordered.as_ref().into_iter().flat_map(|g| &g.projected) {
        if row.owner as usize == oi {
            projected_rows.entry(row.key.as_slice()).or_insert(row);
        }
    }
    // The old slots of names another object gave up, by address and output.
    // (The first of several counts, so it is inserted last.)
    let vacated = std::cell::LazyCell::new(|| {
        let slots = state.vacated.iter().rev();
        slots.map(|&(rva, out, off, capacity)| ((rva, out), (off, capacity))).collect::<FxHashMap<_, _>>()
    });
    for si in 0..object.sections.len() {
        if keep[si] != Some(true) {
            continue;
        }
        let header = &object.sections[si];
        let name = object.section_name_at(si);
        // GNU-style `.pdata.*` joins `.pdata` too (`bald-pe-section-discovery`).
        if bald_coff_types::section_family::is_pdata(name) {
            pdata.push(si);
            continue;
        }
        let len = u64::from(header.size_of_raw_data);
        // /GUARD:CF aligns code to 16 bytes, as a full link does.
        let align = header.contribution_alignment(guard);
        let bss = header.characteristics & IMAGE_SCN_CNT_UNINITIALIZED_DATA != 0;
        // Its old self, unless that lies in another output section than the
        // one its name goes to: a slot there cannot hold it.
        let named = bald_pe_incr_model::output_for(&state.outputs, &state.merges, name, header.characteristics);
        if named.is_none() && bald_pe_incr_refs::policy::unanchored_empty(object, si) {
            continue;
        }
        let previous =
            old.get(keys[si].as_slice()).copied().filter(|previous| named.is_none_or(|named| named == previous.out));
        let out = match previous {
            Some(previous) => previous.out,
            None => named.ok_or_else(|| {
                format!("{} has no output section for {}", object.name, String::from_utf8_lossy(name))
            })?,
        };
        let size = u64::from(header.contribution_size());
        // An output section no input filled in the full link is not in the
        // image: it has no address, so only empty sections may join it.
        if size != 0 && state.outputs[out as usize].rva == 0 {
            return Err(format!("{} has no output section for {}", object.name, String::from_utf8_lossy(name)).into());
        }
        let output = &state.outputs[out as usize];
        let request = bald_pe_incr_gaps::reuse::Request {
            rva: output.rva,
            raw: output.raw,
            size,
            align,
            bss,
            pins: section_pins.get(&si).map_or(&[], Vec::as_slice),
        };
        // A slot must keep a `$` section between the lower and higher suffixes
        // of its namespace, as a full link places it; else the reserve does.
        let section = (name, header.characteristics);
        let in_order = |start: u64| {
            let off = start - state.outputs[out as usize].rva;
            bald_pe_incr_suffix_order::fits(&state.suffix_runs, out, section, off, size)
        };
        let code = header.characteristics & IMAGE_SCN_CNT_CODE != 0;
        // An entry of a table between markers keeps its place in the table.
        let fixed = bald_pe_incr_refs::policy::fixed_position(name)
            || (!code
                && bald_pe_incr_refs::policy::group_of(name)
                    .is_some_and(|group| state.groups.binary_search_by(|g| g.as_slice().cmp(group)).is_ok()));
        // Data holding a name another object gave up keeps the name's
        // address in that object's old slot, if it fits there.
        let pins = if code || fixed { &[] } else { request.pins };
        let adopted = pins.iter().find_map(|&(value, rva)| {
            let &(slot_off, slot_capacity) = vacated.get(&(rva, out))?;
            let off = rva.checked_sub(state.outputs[out as usize].rva)?.checked_sub(value)?;
            let fits = off >= slot_off
                && off + size <= slot_off + slot_capacity
                && (state.outputs[out as usize].rva + off).is_multiple_of(align);
            let capacity = slot_off + slot_capacity - off;
            let start = state.outputs[out as usize].rva + off;
            (fits && request.clear(start, capacity) && request.in_file(off) && in_order(start))
                .then_some((off, capacity))
        });
        let projected = projected_rows.get(keys[si].as_slice()).copied();
        let (off, capacity) = match previous {
            _ if projected.is_some() => {
                let row = projected.unwrap();
                if row.output != out {
                    return Err("ordered contribution changed output section".into());
                }
                if previous.is_some_and(|p| p.off == row.offset && p.capacity == row.len) {
                    reused.insert(keys[si].clone());
                }
                (row.offset, row.len)
            }
            // An empty section needs only an address.
            _ if size == 0 => previous.map_or((0, 0), |p| (p.off, 0)),
            Some(p) if p.out == out && request.can_reuse(p, in_order) => {
                reused.insert(keys[si].clone());
                (p.off, p.capacity)
            }
            _ if adopted.is_some() => adopted.unwrap(),
            // A new static initializer takes a spare entry. One that section
            // GC left out before has a place in the table among the others.
            _ if name.starts_with(b".CRT$XCU")
                && state.collected.is_none()
                && spare.is_some_and(|(spare_out, off, len)| {
                    let base = state.outputs[spare_out as usize].rva + off;
                    spare_out == out && aligned_offset(base, spare_used, align) + size <= len
                }) =>
            {
                let (spare_out, off, _) = spare.unwrap();
                let at = aligned_offset(state.outputs[spare_out as usize].rva + off, spare_used, align);
                spare_used = at + size;
                (off + at, size)
            }
            _ if !fixed
                && size != 0
                && let Some((off, capacity, key)) =
                    gaps.take((out, state.outputs[out as usize].rva), align, size, |start, capacity| {
                        request.in_file(start - state.outputs[out as usize].rva)
                            && request.clear(start, capacity)
                            && in_order(start)
                    }) =>
            {
                reused.insert(key);
                (off, capacity)
            }
            _ if fixed => {
                return Err(format!(
                    "{} would move its {} entry, which must keep its place in its table",
                    object.name,
                    String::from_utf8_lossy(name)
                )
                .into());
            }
            _ => {
                let output = &state.outputs[out as usize];
                if output.reserve.1 == 0 {
                    return Err(bald_relink_reason::Decline::new(
                        bald_relink_reason::Kind::Capacity,
                        format!(
                            "{} outgrew its place in {}, which has no reserve ({}: {size} bytes, {})",
                            object.name,
                            String::from_utf8_lossy(&output.name),
                            String::from_utf8_lossy(name),
                            previous.map_or("no old slot".into(), |p| format!("{} before at {:#x}", p.capacity, p.off)),
                        ),
                    )
                    .into());
                }
                let at = aligned_offset(output.rva, cursors[out as usize], align);
                // Room to grow in the reserve: the slot ladder's half again
                // for small sections, a sixteenth for large ones, which a
                // file's first edit moves whole. Small data (unwind records,
                // tens of thousands of a few bytes in a Debug object's first
                // edit) takes only its size: it moves again if it grows.
                let capacity = match size {
                    0 => 0,
                    65536.. => size + (size / 16).max(4096),
                    ..256 if !code => size,
                    _ => bald_incremental_slots::incremental_slot_of(size),
                };
                if at + capacity > output.reserve.1 {
                    return Err(bald_relink_reason::Decline::reserve_full(
                        &output.name,
                        format!(
                            "the reserve of {} is full ({:#x} of {:#x} used, {}'s {} needs {capacity:#x}{})",
                            String::from_utf8_lossy(&output.name),
                            at - output.reserve.0,
                            output.reserve.1 - output.reserve.0,
                            object.name,
                            String::from_utf8_lossy(name),
                            gaps.largest(out).map_or(String::new(), |gap| format!(", its largest gap {gap:#x}")),
                        ),
                    )
                    .into());
                }
                cursors[out as usize] = at + capacity;
                (at, capacity)
            }
        };
        // The header names .rsrc's start, where the resource tree must stay.
        if off != 0 && matches!(name, b".rsrc" | b".rsrc$01") && previous.is_none_or(|p| p.off != off) {
            return Err(format!("{} would move its resource directory", object.name).into());
        }
        if pointers && cfg(name) && previous.is_none_or(|p| (p.out, p.off, p.capacity) != (out, off, capacity)) {
            return Err(moved_pointers().into());
        }
        // The loader zero-fills a section past its file bytes: initialized
        // contents there, such as a `.bss` slot whose input gained an
        // initializer, would read as zero.
        let backing = if bss {
            Backing::ZeroFill { code }
        } else if size == 0 || request.in_file(off) {
            Backing::Initialized { code }
        } else {
            return Err(bald_relink_reason::Decline::new(
                bald_relink_reason::Kind::Capacity,
                format!(
                    "{}'s initialized {} would lie in the zero-filled tail of {}",
                    object.name,
                    String::from_utf8_lossy(name),
                    String::from_utf8_lossy(&state.outputs[out as usize].name)
                ),
            )
            .into());
        };
        publish_suffix(&mut state.suffix_runs, &state.groups, oi as u32, out, section, off, size)?;
        sections.push(SectionState { key: keys[si].clone(), out, off, len, capacity });
        placed.push(Placed(Placement { section: si, out, off, capacity, backing }));
    }
    sections.extend(gaps.rest(|key| reused.contains(key)));
    for (output, cursor) in state.outputs.iter_mut().zip(cursors) {
        output.cursor = cursor;
    }
    state.spare_used = spare_used;

    let at: FxHashMap<usize, &Placed> = placed.iter().map(|p| (p.section, p)).collect();
    let mut actual = vec![NO_RVA; object.symbols.len()];
    let mut features = 0;
    for (i, symbol) in object.symbols.iter().enumerate() {
        if symbol.section_number == bald_coff_types::IMAGE_SYM_ABSOLUTE && object.symbol_name(&symbol) == b"@feat.00" {
            features |= symbol.value;
        }
        if symbol.section_number > 0
            && let Some(p) = at.get(&(symbol.section_number as usize - 1))
        {
            actual[i] = state.outputs[p.out as usize].rva + p.off + u64::from(symbol.value);
        }
    }
    // Section symbols can carry an interior displacement too. Preserve the
    // whole old contribution if any recorded target lies inside it.
    let mut blocked: Vec<(u64, u64)> = if state.code.entry.is_empty() {
        Vec::new()
    } else {
        detail
            .sections
            .iter()
            .filter_map(|slot| {
                let base = state.outputs[slot.out as usize].rva + slot.off;
                let at = state.code.entry.partition_point(|&rva| rva < base);
                state
                    .code
                    .entry
                    .get(at)
                    .filter(|&&rva| rva - base < slot.capacity)
                    .map(|_| (base, base + slot.capacity))
            })
            .collect()
    };
    blocked.sort_unstable();
    let mut public = actual.clone();
    let mut thunks = Vec::new();
    let mut new_names = Vec::new();
    let mut defined = rustc_hash::FxHashSet::default();
    // (section, actual, symbol, old pin if any)
    let mut externals = Vec::new();
    let mut shared = vec![false; object.sections.len()];
    let mut implicit = None;
    // Every external that would move, with the first one's name for the reason.
    let mut moving: Vec<u128> = Vec::new();
    let mut first_moving = None;
    for (i, symbol) in object.symbols.iter().enumerate() {
        if symbol.storage_class != IMAGE_SYM_CLASS_EXTERNAL || actual[i] == NO_RVA {
            continue;
        }
        let name = object.symbol_name(&symbol);
        let name_key = symbol_keys[i];
        let si = symbol.section_number as usize - 1;
        let header = &object.sections[si];
        if symbol.value >= header.size_of_raw_data.max(header.virtual_size)
            && state.roots.as_ref().is_some_and(|roots| roots.supplies_entry(name_key))
        {
            return Err("the entry symbol is outside its defining section".into());
        }
        defined.insert(name_key);
        shared[si] = bald_pe_incr_model::keys::shared(&keys[si]);
        match pinned.get(&name_key) {
            Some(pin) => {
                if pin.rva != actual[i] {
                    if !at[&si].code()
                        || pin.thunk_room < jump_len
                        || symbol.value == 0
                            && !pin.rva.is_multiple_of(align_of_characteristics(object.sections[si].characteristics))
                        || bald_pe_incr_place_aliases::keeps_no_jump(state, name_key, pin.rva)
                        || implicit.get_or_insert_with(|| (0..object.sections.len()).map(|_| None).collect::<Vec<_>>())
                            [si]
                            .get_or_insert_with(|| bald_pe_incr_refs::implicit::captures(object, si))
                            .names(symbol.value as usize)
                        || bald_pe_incr_refs::implicit::data_before(object, si, symbol.value as usize)
                        || blocked
                            .partition_point(|range| range.0 <= pin.rva)
                            .checked_sub(1)
                            .is_some_and(|at| pin.rva < blocked[at].1)
                    {
                        first_moving.get_or_insert(name);
                        moving.push(name_key);
                        continue;
                    }
                    thunks.push((pin.rva, actual[i]));
                }
                public[i] = pin.rva;
            }
            None => {
                // A full link would export it or bind undefined uses to it.
                if state.new_names.refused() && state.resolve_key(name_key).is_none() {
                    return Err(format!(
                        "{} defines `{}`, which a full link may export or bind undefined uses to",
                        object.name,
                        String::from_utf8_lossy(name)
                    )
                    .into());
                }
                if state.resolve_key(name_key).is_some() && !own.contains(&name_key) {
                    return Err(format!(
                        "{} now defines `{}`, which another object defines",
                        object.name,
                        String::from_utf8_lossy(name)
                    )
                    .into());
                }
                new_names.push((
                    name.to_vec(),
                    actual[i],
                    at[&si].out,
                    bald_coff_types::is_function_type(symbol.sym_type),
                ));
            }
        }
        externals.push((si, actual[i], i, pinned.get(&name_key).copied()));
    }
    if let Some(name) = first_moving {
        let others = match moving.len() - 1 {
            0 => String::new(),
            1 => " and 1 other symbol".to_owned(),
            n => format!(" and {n} other symbols"),
        };
        return Err(crate::refusal::Refusal::bindings(
            moving,
            format!(
                "{} would move `{}`{others}, which other objects may reference",
                object.name,
                String::from_utf8_lossy(name)
            ),
        ));
    }
    // A COMDAT the object no longer provides stays where it is: another
    // object may share it. Anything else it stops defining links in full.
    let slots = state.slots(detail);
    let mut retained: Vec<SectionState> = Vec::new();
    let mut stays: rustc_hash::FxHashSet<&SectionState> = Default::default();
    let mut kept_pins = Vec::new();
    let mut gone_names = Vec::new();
    for gone in detail.pinned.iter().filter(|p| !defined.contains(&p.key)) {
        if unused(gone.key) {
            gone_names.push(gone.key);
            continue;
        }
        // Another object defines it now; its old address will be a jump
        // there, so the slot must not be reused.
        if state.moved.contains_key(&gone.key) {
            if slots.at(gone.rva).is_some_and(|s| reused.contains(&s.key)) {
                return Err(
                    format!("{} reuses the place a name it gave up had, at {:#x}", object.name, gone.rva).into()
                );
            }
            continue;
        }
        match slots.at(gone.rva) {
            Some(s) if keeps_copy(&s.key, &state.stand_ins, gone.key) && !reused.contains(&s.key) => {
                if stays.insert(s) {
                    retained.push(s.clone());
                }
                kept_pins.push(gone.clone());
            }
            _ => {
                return Err(format!(
                    "{} no longer defines the name it had at {:#x}, which something else uses",
                    object.name, gone.rva
                )
                .into());
            }
        }
    }
    // A kept COMDAT's unwind data stays with it. Data with a handler's
    // records or a chain can name what the object gave up, as can an
    // initializer or TLS contribution, which the ordered tables rebuild
    // from the objects themselves: those link in full.
    let given_up = |s: &&SectionState| !reused.contains(&s.key) && bald_pe_incr_model::keys::shared(&s.key);
    if !retained.is_empty()
        && detail.sections.iter().filter(given_up).any(|s| bald_pe_incr_model::keys::fixed_position(&s.key))
    {
        return Err(
            format!("{} retains a COMDAT beside initializer or TLS contributions it gave up", object.name).into()
        );
    }
    for at in 0..retained.len() {
        let start = state.outputs[retained[at].out as usize].rva + retained[at].off;
        if state.outputs[retained[at].out as usize].chars & IMAGE_SCN_CNT_CODE == 0 {
            continue;
        }
        let records = unwinds(start, start + retained[at].capacity).ok_or("the exception table is unreadable")?;
        for record in records {
            let Some(data) = record.data else { continue };
            match slots.at(data) {
                Some(s) if record.alone && !reused.contains(&s.key) => {
                    if stays.insert(s) {
                        retained.push(s.clone());
                    }
                }
                _ => {
                    return Err(format!(
                        "{} retains a COMDAT at {:#x} whose unwind data cannot stay with it",
                        object.name, record.begin
                    )
                    .into());
                }
            }
        }
    }
    if !retained.is_empty()
        && (state.code.data_objects.binary_search(&(oi as u64)).is_ok()
            || detail.sections.iter().any(|slot| {
                let base = state.outputs[slot.out as usize].rva + slot.off;
                let at = state.code.retained.partition_point(|&rva| rva < base);
                state.code.retained.get(at).is_some_and(|&rva| rva - base < slot.capacity)
            }))
    {
        return Err(format!("{} retains a COMDAT with private contribution dependencies", object.name).into());
    }
    externals.sort_unstable_by_key(|e| (e.0, e.1));
    let mut new_pinned: Vec<Pinned> = externals
        .iter()
        .enumerate()
        .map(|(n, &(si, rva, i, pin))| {
            let p = at[&si];
            let thunk_room = match pin {
                Some(pin) if pin.rva != rva => pin.thunk_room,
                _ if !p.code() => 0,
                _ => {
                    let end = state.outputs[p.out as usize].rva + p.off + p.capacity;
                    let next = externals.get(n + 1).filter(|next| next.0 == si).map_or(end, |next| next.1);
                    next.min(end).saturating_sub(rva)
                }
            };
            Pinned { key: symbol_keys[i], rva: public[i], thunk_room }
        })
        .collect();
    new_pinned.extend(kept_pins);

    let mut freed = Vec::new();
    let mut old_ranges = Vec::new();
    for s in detail.sections.iter().filter(|s| stays.is_empty() || !stays.contains(s)) {
        let output = &state.outputs[s.out as usize];
        old_ranges.push((output.rva + s.off, output.rva + s.off + s.capacity));
        if !reused.contains(&s.key) {
            freed.push((s.out, s.off, s.capacity, output.chars & IMAGE_SCN_CNT_CODE != 0));
        }
    }
    old_ranges.sort_unstable();
    (1..old_ranges.len()).for_each(|at| old_ranges[at].1 = old_ranges[at].1.max(old_ranges[at - 1].1));
    // A jump goes in a freed slot, or where an earlier patch left one.
    let ends = std::cell::LazyCell::new(|| {
        let freed = freed.iter().map(|&(out, off, capacity, _)| {
            let rva = state.outputs[out as usize].rva + off;
            (rva, rva + capacity)
        });
        (furthest(old_ranges.clone()), furthest(freed.collect()))
    });
    if let Some(&(old, _)) = thunks.iter().find(|&&(old, _)| old < (ends.0)(old) && (ends.1)(old) < old + jump_len) {
        return Err(format!("{} has no room for a jump at {old:#x}", object.name).into());
    }
    let mut outs = vec![None; object.sections.len()];
    for p in &placed {
        outs[p.section] = Some(p.out);
    }
    Ok(Layout {
        features,
        shared,
        outs,
        placed,
        pdata,
        actual,
        public,
        thunks,
        freed,
        old_ranges,
        detail: ObjectDetail {
            sections: sections.into_iter().chain(retained).collect(),
            pinned: new_pinned,
            // The PDB step advances it when the module is rebuilt.
            pdb_state: detail.pdb_state.clone(),
        },
        new_names,
        gone_names,
        comdats,
    })
}

#[test]
fn padding_stops_at_the_file_boundary() {
    let mut p =
        Placed(Placement { section: 0, out: 0, off: 8, capacity: 16, backing: Backing::Initialized { code: false } });
    assert_eq!(p.file_backed().unwrap().padding(12), (4, 8, false));
    p.move_boundary(2);
    assert_eq!(p.file_backed().unwrap().padding(12), (0, 2, false));
    p.0.backing = Backing::ZeroFill { code: false };
    assert!(p.file_backed().is_none());
}

/// A later placement must respect this contribution unless its table
/// owns the ordering.
#[inline(always)]
fn publish_suffix(
    runs: &mut bald_pe_incr_suffix_order::Runs,
    groups: &[Vec<u8>],
    owner: u32,
    out: u32,
    section: (&[u8], u32),
    off: u64,
    size: u64,
) -> Result<(), String> {
    if bald_pe_incr_ordered_state::tracked_group(section.0, groups).is_none() {
        bald_pe_incr_suffix_order::place(runs, owner, out, section, off, off + size)?;
    }
    Ok(())
}
