//! COFF COMDAT roles: classify each section as a leader, an associative
//! section or a displaced copy. Selection lives in `bald-pe-comdat-select`.

use bald_pe_write_types::InputSectionId;

use anyhow::Result;
use bald_coff::CoffObject;
use bald_coff_index::SectionFamilies;
use bald_coff_index::comdats::{Collector, ComdatDefinition, Leader};
use bald_coff_types::{
    IMAGE_COMDAT_SELECT_ANY, IMAGE_COMDAT_SELECT_ASSOCIATIVE, IMAGE_COMDAT_SELECT_EXACT_MATCH,
    IMAGE_COMDAT_SELECT_LARGEST, IMAGE_COMDAT_SELECT_NODUPLICATES, IMAGE_COMDAT_SELECT_SAME_SIZE, IMAGE_SCN_LNK_COMDAT,
    IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_STATIC,
};
use rustc_hash::{FxHashMap, FxHashSet};

mod autortfm;
pub mod ec;

/// A COMDAT section's role: a selectable leader keyed by its leader symbol, or
/// a section associated with another (kept iff the parent is kept).
#[derive(Clone, Copy)]
pub enum Comdat {
    /// Rejected by pre-LTO selection; never reconsider after optimization.
    Discarded,
    /// An earlier winner displaced later: local symbols still address its bytes.
    LocalOnly {
        key: Key,
    },
    /// An associated section of an earlier, displaced winner; retain only local identities.
    LocalOnlyAssociative {
        parent: InputSectionId,
    },
    Leader {
        key: Key,
        selection: LeaderMode,
    },
    Associative {
        parent: InputSectionId,
    },
    /// One of an object-local group of ARM64EC thunk unwind records, which
    /// the suffix of its section's name tells.
    ThunkUnwind,
    /// LLVM private-linkage data: a COMDAT with a local (rather than external)
    /// leader. Its identity is object-local, so it is always independently kept.
    Unique,
}

// A large link has a role for each of its tens of millions of sections.
const _: () = assert!(size_of::<Option<Comdat>>() == 12);

/// What names a COMDAT, in the object of its section: a symbol, or a section
/// whose own name does. Reading the name is most of the cost of using it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Key(u32);

impl Key {
    /// An object's symbols and sections are too few for it: each takes more
    /// than two of its at most 2^32 bytes.
    const SECTION: u32 = 1 << 31;

    pub fn symbol(index: usize) -> Self {
        assert!(index < Self::SECTION as usize, "too many symbols");
        Self(index as u32)
    }

    pub fn section(index: usize) -> Self {
        assert!(index < Self::SECTION as usize, "too many sections");
        Self(index as u32 | Self::SECTION)
    }

    /// The name, `object` being the one it is of.
    pub fn name<'a>(self, object: &'a CoffObject<'_>) -> &'a [u8] {
        if self.0 & Self::SECTION != 0 {
            object.section_name_at((self.0 & !Self::SECTION) as usize)
        } else {
            object.symbol_name_of(self.0)
        }
    }
}

impl Comdat {
    /// Only the COMDAT leader is replaced; other external aliases still name
    /// the earlier contribution and retain ordinary duplicate diagnostics.
    /// Both it and the external at `symbol` are of `object`.
    pub fn replaces(self, object: &CoffObject<'_>, symbol: usize) -> bool {
        match self {
            Self::LocalOnly { key } => {
                key == Key::symbol(symbol) || key.name(object) == object.symbol_name_of(symbol as u32)
            }
            Self::LocalOnlyAssociative { .. } => true,
            Self::Discarded | Self::Leader { .. } | Self::Associative { .. } | Self::ThunkUnwind | Self::Unique => {
                false
            }
        }
    }
}

/// Follow metadata's COMDAT associations to their owner. Displaced copies
/// retain the same parent links. A full pass without a root means a cycle.
#[inline]
pub fn association_owner(roles: &[Option<Comdat>], mut section: usize) -> Option<usize> {
    for _ in 0..roles.len() {
        match roles[section] {
            Some(Comdat::Associative { parent } | Comdat::LocalOnlyAssociative { parent }) => section = parent.index(),
            _ => return Some(section),
        }
    }
    None
}

/// For each of `object`'s sections, whether the COMDAT it leads brings data
/// beside its own section, such as an associated table entry: unwind data
/// goes with the code, and debug data is no part of the image.
pub fn bring_data(object: &CoffObject<'_>, roles: &[Option<Comdat>]) -> Vec<bool> {
    use bald_coff_types::section_family::{is_codeview, is_pdata};
    let mut bring = vec![false; roles.len()];
    for si in 0..roles.len() {
        let name = object.section_name_at(si);
        if matches!(roles[si], Some(Comdat::Associative { .. } | Comdat::LocalOnlyAssociative { .. }))
            && object.sections[si].size_of_raw_data != 0
            && !(is_codeview(name) || is_pdata(name) || name.starts_with(b".xdata"))
            && !object.is_droppable_section(si)
            && let Some(leader) = association_owner(roles, si).filter(|&leader| leader != si)
        {
            bring[leader] = true;
        }
    }
    bring
}

/// Classify each of an object's sections that participates in a COMDAT. The
/// section-definition symbol carries the selection; the COMDAT's identity is
/// the *next* symbol, its leader. Associative sections name their parent via
/// the aux `Number` field. Probe codegen can lower an IR alias leader to a
/// weak external whose private fallback names the real COMDAT.
pub fn lto_roles(objects: &[CoffObject<'_>], probes: &[usize]) -> Result<Vec<Vec<Option<Comdat>>>> {
    let mut roles = objects.iter().map(comdat_info).collect::<Result<Vec<_>>>()?;
    for &index in probes {
        let object = &objects[index];
        for (symbol_index, symbol) in object.symbols.iter().enumerate() {
            if symbol.storage_class != bald_coff_types::IMAGE_SYM_CLASS_WEAK_EXTERNAL {
                continue;
            }
            let Some((target, _)) = object.weak_external(bald_coff_types::SymbolId::from_usize_unchecked(symbol_index))
            else {
                continue;
            };
            let target = &object.symbols.at(target.index());
            let Some(section) = usize::try_from(target.section_number).ok().and_then(|n| n.checked_sub(1)) else {
                continue;
            };
            if let Some(Comdat::Leader { key, selection }) = roles[index][section]
                && selection != LeaderMode::NO_DUPLICATES
                && key.name(object) == object.symbol_name(target)
                && key.name(object).starts_with(b".weak.")
            {
                roles[index][section] = Some(Comdat::Leader { key: Key::symbol(symbol_index), selection });
            }
        }
    }
    Ok(roles)
}

pub fn comdat_info(o: &CoffObject<'_>) -> Result<Vec<Option<Comdat>>> {
    comdat_info_noting(o, |_, _| {})
}
/// An object's roles, and its leaders by section with the IDs of their names,
/// for those that have them.
pub type Classified = (Vec<Option<Comdat>>, Vec<(u32, u32)>);

/// A [`Classified`] and the name table its IDs are of.
struct Ahead(Option<u64>, Classified);

/// Each section's role, given the link's name table's identity. What
/// [`classify_ahead`] worked out, unless the object has changed since.
pub fn classify(o: &CoffObject<'_>, names: Option<u64>) -> Result<Classified> {
    let ahead = o.ahead.take::<Ahead>().filter(|Ahead(table, _)| *table == names && as_read(o));
    if let Some(Ahead(_, classified)) = ahead {
        return Ok(classified);
    }
    let ids = names.and_then(|names| o.name_ids(names));
    let mut leaders = Vec::new();
    let roles = comdat_info_noting(o, |section, symbol| {
        if let Some(&id) = ids.and_then(|ids| ids.get(symbol)) {
            leaders.push((section as u32, id));
        }
    })?;
    Ok((roles, leaders))
}

/// Work out [`classify`]'s answer before its turn, while one worker selects
/// the link's members. A malformed object is left for then.
pub fn classify_ahead(o: &CoffObject<'_>, names: u64) {
    if as_read(o)
        && o.ahead.is_empty()
        && let Ok(classified) = classify(o, Some(names))
    {
        o.ahead.keep(Ahead(Some(names), classified));
    }
}

/// Whether nothing that roles depend on differs from the file.
fn as_read(o: &CoffObject<'_>) -> bool {
    o.selected_comdats.is_empty() && o.symbols.comdats().is_some() && o.sections.as_read()
}

/// The definitions of `o`'s COMDAT sections, from its symbols as they are.
fn definitions(o: &CoffObject<'_>) -> Box<[ComdatDefinition]> {
    let mut definitions = Collector::default();
    let comdat = |section: usize| {
        o.sections.get(section).is_some_and(|section| section.characteristics & IMAGE_SCN_LNK_COMDAT != 0)
    };
    for (at, symbol) in (0u32..).zip(o.symbols.iter()) {
        definitions.note(at, &symbol, comdat, || o.first_aux_record(at as usize));
    }
    definitions.finish()
}

/// [`comdat_info`], telling `note` of each section with a leader symbol and
/// that symbol's index.
pub fn comdat_info_noting(o: &CoffObject<'_>, note: impl FnMut(usize, usize)) -> Result<Vec<Option<Comdat>>> {
    match o.symbols.comdats() {
        Some(noted) => roles(o, noted, note),
        None => roles(o, &definitions(o), note),
    }
}

/// The roles of `o`'s sections, if `noted` are the definitions of its COMDATs.
#[inline(always)]
fn roles(
    o: &CoffObject<'_>,
    noted: &[ComdatDefinition],
    note: impl FnMut(usize, usize),
) -> Result<Vec<Option<Comdat>>> {
    let mut info = defined(o, count(o), noted, note)?;
    if !are_final(o, noted.len()) {
        add_fragments(o, &mut info)?;
        select(o, &mut info);
    }
    Ok(info)
}

#[inline(always)]
fn count(o: &CoffObject<'_>) -> usize {
    o.sections.len()
}

/// Whether that many definitions have given all roles. Without a section name
/// that has a suffix, only the check that each COMDAT section has one is left.
#[inline(always)]
fn are_final(o: &CoffObject<'_>, definitions: usize) -> bool {
    !o.has_sections(SectionFamilies::FRAGMENT) && definitions == o.comdat_sections() && o.selected_comdats.is_empty()
}

/// Give the sections of an LTO object the roles that LTO selected.
fn select(o: &CoffObject<'_>, info: &mut [Option<Comdat>]) {
    for (role, selected) in info.iter_mut().zip(&o.selected_comdats) {
        if let Some(keep) = selected {
            *role = Some(if *keep { Comdat::Unique } else { Comdat::Discarded });
        }
    }
}

/// The roles that the definitions of `o`'s sections give them.
#[inline(always)]
fn defined(
    o: &CoffObject<'_>,
    sections: usize,
    noted: &[ComdatDefinition],
    mut note: impl FnMut(usize, usize),
) -> Result<Vec<Option<Comdat>>> {
    let mut info: Vec<Option<Comdat>> = vec![None; sections];
    let mut fallback = Fallback(None);
    for definition in noted {
        let section = definition.section as usize;
        if let Some(role) = selected(o, section) {
            info[section] = Some(role);
            continue;
        }
        if info[section].is_some() {
            return Err(fault(o, section, "multiple section-definition symbols"));
        }
        info[section] = Some(if definition.selection == IMAGE_COMDAT_SELECT_ASSOCIATIVE {
            let parent = u32::from_le_bytes(definition.detail) as usize;
            if parent == 0 || parent > sections || parent - 1 == section {
                return Err(no_parent(o, section, parent));
            }
            Comdat::Associative { parent: InputSectionId::from_usize_unchecked(parent - 1) }
        } else {
            led(o, definition, &mut fallback, &mut note)?
        });
    }
    Ok(info)
}

#[cold]
fn fault(o: &CoffObject<'_>, section: usize, has: &str) -> anyhow::Error {
    anyhow::anyhow!("{}: COMDAT section {} has {has}", o.name, section + 1)
}

#[cold]
fn no_parent(o: &CoffObject<'_>, section: usize, parent: usize) -> anyhow::Error {
    fault(o, section, &format!("invalid associative parent {parent}"))
}

/// The role of a section that LTO already selected.
#[inline(always)]
fn selected(o: &CoffObject<'_>, section: usize) -> Option<Comdat> {
    o.selected_comdats.get(section).copied().flatten().map(|keep| if keep { Comdat::Unique } else { Comdat::Discarded })
}

/// The first external symbol in each section, and whether a local one leads it.
///
/// GNU COFF can put all section definitions before all leaders. This is built
/// only if the usual adjacent leader is absent.
struct Fallback(Option<Vec<(u32, bool)>>);

/// The role of a section whose definition does not name a parent.
#[inline(always)]
fn led(
    o: &CoffObject<'_>,
    definition: &ComdatDefinition,
    fallback: &mut Fallback,
    note: &mut impl FnMut(usize, usize),
) -> Result<Comdat> {
    let ComdatDefinition { section, detail, next, selection, leader } = *definition;
    let sidx = section as usize;
    let Some(mut selection) = LeaderMode::decode(selection) else {
        return Err(bald_error::unsupported(format!(
            "{}: COMDAT section {} has unsupported selection {}",
            o.name,
            sidx + 1,
            selection
        )));
    };
    if matches!(selection.rule, LeaderSelection::SameSize | LeaderSelection::ExactMatch | LeaderSelection::Largest) {
        selection.checksum = detail;
    }
    // LLVM/MSVC normally place the external leader immediately after
    // the section-definition symbol and its aux record. GNU COFF puts
    // all section definitions in one block and the external leaders
    // later, so fall back to the first external defined in this same
    // section. GNU unwind fragments (`.xdata$func`/`.pdata$func`) have
    // no external symbol at all; for those the unique full section
    // name is the COMDAT key.
    let leader_idx = next as usize;
    let immediate = (leader == Leader::External).then(|| o.symbols.at(leader_idx));
    // A local symbol right after the definition is the leader, as
    // lld-link takes it, even if an external one follows: the
    // section is unique to this object.
    let local_leader = leader == Leader::Local;
    if immediate.is_none() && local_leader {
        return Ok(Comdat::Unique);
    }
    let leader = if let Some(leader) = immediate {
        Some((leader_idx, leader))
    } else {
        let leaders = fallback.0.get_or_insert_with(|| {
            // COFF symbol counts are u32; MAX cannot be a valid index.
            // Keep the cold per-section fallback compact instead of a
            // 24-byte (Option<usize>, bool) tuple for every section.
            let mut index = vec![(u32::MAX, false); o.sections.len()];
            for (symbol_index, symbol) in o.symbols.iter().enumerate() {
                if symbol.section_number <= 0 {
                    continue;
                }
                let Some((external, local)) = index.get_mut(symbol.section_number as usize - 1) else {
                    continue;
                };
                if symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL && *external == u32::MAX {
                    *external = u32::try_from(symbol_index).expect("COFF symbol index fits u32");
                } else if matches!(
                    symbol.storage_class,
                    IMAGE_SYM_CLASS_STATIC | bald_coff_types::IMAGE_SYM_CLASS_LABEL
                ) && (symbol.aux_count == 0 || symbol.value != 0)
                {
                    // Past the start, a symbol with an aux record is
                    // the definition of another fragment: GNU `ld -r`
                    // joins the `.debug_frame$...` COMDATs into one.
                    *local = true;
                }
            }
            index
        });
        let at = leaders[sidx].0;
        (at != u32::MAX).then(|| (at as usize, o.symbols.at(at as usize)))
    };
    let (key, selection) = if let Some((index, leader)) = leader {
        note(sidx, index);
        let mode = if selection.rule == LeaderSelection::Any && autortfm::has_prefix(o, sidx, &leader) {
            LeaderMode::AUTO_RTFM_ANY
        } else {
            selection
        };
        // A name that is there is not empty: the first bytes tell.
        if leader.name_raw == [0; 8] {
            return Err(fault(o, sidx, "an empty key"));
        }
        (Key::symbol(index), mode)
    } else if fallback.0.as_ref().is_some_and(|index| index[sidx].1) {
        // Clang private constants and MSVC static functions can have
        // local leaders; MSVC may place them after all section records.
        // Their identities cannot collide across objects.
        return Ok(Comdat::Unique);
    } else if matches!(
        o.section_name_at(sidx),
        // GNU's per-function fragments (.pdata$, .xdata$, and the
        // DWARF .eh_frame$ and .debug_frame$): their suffix names the
        // function.
        name if name.starts_with(b".gnu.linkonce.") || name.contains(&b'$') && !name.starts_with(b".text$")
    ) {
        (Key::section(sidx), selection)
    } else if bald_coff_types::section_family::is_dwarf(o.section_name_at(sidx)) {
        // GNU `ld -r` merges `.debug_frame$f` fragments, which are
        // COMDATs, with the rest of an object's `.debug_frame` and
        // keeps the flag: the result belongs to that object alone.
        return Ok(Comdat::Unique);
    } else {
        return Err(fault(o, sidx, "no external leader symbol"));
    };
    Ok(Comdat::Leader { key, selection })
}

/// What fragments of functions look up, once one asks.
#[derive(Default)]
struct Suffixes<'a> {
    /// The first `.text$` section of each suffix.
    text: Option<FxHashMap<&'a [u8], usize>>,
    /// The suffixes of the ARM64EC thunks.
    thunks: Option<FxHashSet<&'a [u8]>>,
}

/// Give a role to the sections whose definition gives them none of their own.
///
/// GNU PE objects do not consistently emit section-definition symbols for
/// per-function unwind fragments, but their `$` suffix names the owning
/// `.text$...` COMDAT, so model `.pdata$...`/`.xdata$...` as associative with
/// it. The suffix index is lazy: rescanning large objects would be quadratic.
fn add_fragments(o: &CoffObject<'_>, info: &mut [Option<Comdat>]) -> Result<()> {
    let mut lazy = Suffixes::default();
    #[expect(clippy::needless_range_loop, reason = "the Lean proof reads the loop by index")]
    for section in 0..info.len() {
        if !settle(o, section, &mut info[section], &mut lazy) {
            return Err(fault(o, section, "no valid section-definition symbol"));
        }
    }
    Ok(())
}

/// Give a section its last `role`. Returns whether it has one if it needs one.
#[inline(always)]
fn settle<'a>(o: &'a CoffObject<'_>, section: usize, role: &mut Option<Comdat>, lazy: &mut Suffixes<'a>) -> bool {
    if !is_comdat(o, section) {
        return true;
    }
    let name = o.section_name_at(section);
    // Without a suffix nothing below applies.
    if !has_suffix(name) || !follows_suffix(o, name, *role) {
        return role.is_some();
    }
    let Some(own) = fragment(o, section, name, *role, lazy) else {
        return role.is_some();
    };
    *role = Some(own);
    true
}

#[inline(always)]
fn is_comdat(o: &CoffObject<'_>, section: usize) -> bool {
    o.sections[section].characteristics & IMAGE_SCN_LNK_COMDAT != 0
}

#[inline(always)]
fn has_suffix(name: &[u8]) -> bool {
    memchr::memchr(b'$', name).is_some()
}

/// Whether the suffix of its name can tell a section's role.
///
/// A suffix is only a GNU fallback. MSVC also uses .xdata$x for independently
/// keyed RTTI records; never replace their real leader or an explicit
/// associative parent with a coincidentally named code section. Only unkeyed
/// fragments and those keyed by their own name follow a suffix. A static
/// leader (MSVC's object-local `.xdata$x` throw information for
/// anonymous-namespace types) is unique to its object: tying it to an
/// unrelated `.text$x` funclet COMDAT would discard it with that COMDAT while
/// its own code still refers to it.
#[inline(always)]
fn follows_suffix(o: &CoffObject<'_>, name: &[u8], role: Option<Comdat>) -> bool {
    match role {
        None => true,
        Some(Comdat::Leader { key, .. }) => key.name(o) == name,
        Some(_) => false,
    }
}

/// The role that the suffix of its name gives a section, if it has one that does.
fn fragment<'a>(
    o: &'a CoffObject<'_>,
    section: usize,
    name: &[u8],
    role: Option<Comdat>,
    lazy: &mut Suffixes<'a>,
) -> Option<Comdat> {
    let (suffix, gnu) = function(name)?;
    let text = lazy.text.get_or_insert_with(|| text_sections(o, count(o)));
    if let Some(&parent) = text.get(suffix) {
        return Some(Comdat::Associative { parent: InputSectionId::from_usize_unchecked(parent) });
    }
    if gnu {
        // GNU ld's link-once rule: one section of each name survives.
        return role.is_none().then(|| Comdat::Leader { key: Key::section(section), selection: LeaderMode::ANY });
    }
    // A shared suffix cannot name a single COMDAT parent.
    has_thunk(o, suffix, &mut lazy.thunks).then_some(Comdat::ThunkUnwind)
}

/// The function whose fragment a section with this name is, and whether it is
/// one of GNU's DWARF fragments (`.eh_frame$...`, `.debug_frame$...`). Those
/// follow their function the same way, and may have no symbol at all.
fn function(name: &[u8]) -> Option<(&[u8], bool)> {
    if let Some(suffix) = name.strip_prefix(b".pdata$") {
        return Some((suffix, false));
    }
    if let Some(suffix) = name.strip_prefix(b".xdata$") {
        return Some((suffix, false));
    }
    if name.starts_with(b".text$") {
        return None;
    }
    let at = memchr::memchr(b'$', name)?;
    Some((&name[at + 1..], true))
}

/// The first `.text$` section of each suffix.
fn text_sections<'a>(o: &'a CoffObject<'_>, sections: usize) -> FxHashMap<&'a [u8], usize> {
    let mut text = FxHashMap::default();
    // Backwards, so that the first one stays.
    for section in (0..sections).rev() {
        if let Some(suffix) = o.section_name_at(section).strip_prefix(b".text$") {
            text.insert(suffix, section);
        }
    }
    text
}

fn has_thunk<'a>(o: &'a CoffObject<'_>, suffix: &[u8], thunks: &mut Option<FxHashSet<&'a [u8]>>) -> bool {
    bald_coff_types::is_arm64ec(o.header.machine)
        && thunks.get_or_insert_with(|| ec::suffixes(o, 0..count(o))).contains(suffix)
}

/// Recognize an AutoRTFM prefix even when LTO already selected the COMDAT.
pub fn has_autortfm_prefix(object: &CoffObject<'_>) -> bool {
    autortfm::in_object(object)
}

/// Only ANY leaders can have the AutoRTFM prefix. The private tag can
/// never be cast directly to a COFF byte.
///
/// ```compile_fail,E0308
/// use bald_pe_comdat::Comdat;
/// let role = Comdat::Leader { key: bald_pe_comdat::Key::symbol(0), selection: 255u8 };
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LeaderMode {
    rule: LeaderSelection,
    // Fits in the space alongside the enum tag without aligning to u32.
    // Keep this from the section definition to avoid rescanning symbols.
    checksum: [u8; 4],
}

/// A leader's selection rule; [`LeaderMode`] adds the section checksum.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum LeaderSelection {
    NoDuplicates = IMAGE_COMDAT_SELECT_NODUPLICATES,
    Any = IMAGE_COMDAT_SELECT_ANY,
    SameSize = IMAGE_COMDAT_SELECT_SAME_SIZE,
    ExactMatch = IMAGE_COMDAT_SELECT_EXACT_MATCH,
    Largest = IMAGE_COMDAT_SELECT_LARGEST,
    Newest = 7,
    AutoRtfmAny = u8::MAX,
}

impl LeaderMode {
    const fn new(rule: LeaderSelection) -> Self {
        Self { rule, checksum: [0; 4] }
    }

    pub const ANY: Self = Self::new(LeaderSelection::Any);
    pub const AUTO_RTFM_ANY: Self = Self::new(LeaderSelection::AutoRtfmAny);
    pub const NO_DUPLICATES: Self = Self::new(LeaderSelection::NoDuplicates);

    #[inline]
    pub fn rule(self) -> LeaderSelection {
        self.rule
    }

    /// The section-definition checksum LINK compares for SAME_SIZE and EXACT_MATCH.
    #[inline]
    pub fn checksum(self) -> [u8; 4] {
        self.checksum
    }

    pub fn is_any(self) -> bool {
        matches!(self.rule, LeaderSelection::Any | LeaderSelection::AutoRtfmAny)
    }

    pub fn content_sensitive(self) -> bool {
        !self.is_any() && self.rule != LeaderSelection::NoDuplicates
    }

    /// The selection byte stored in incremental keys and digests.
    pub fn wire(self) -> u8 {
        if self.rule == LeaderSelection::AutoRtfmAny { IMAGE_COMDAT_SELECT_ANY } else { self.rule as u8 }
    }

    pub fn decode(raw: u8) -> Option<Self> {
        match raw {
            IMAGE_COMDAT_SELECT_NODUPLICATES => Some(Self::new(LeaderSelection::NoDuplicates)),
            IMAGE_COMDAT_SELECT_ANY => Some(Self::new(LeaderSelection::Any)),
            IMAGE_COMDAT_SELECT_SAME_SIZE => Some(Self::new(LeaderSelection::SameSize)),
            IMAGE_COMDAT_SELECT_EXACT_MATCH => Some(Self::new(LeaderSelection::ExactMatch)),
            // link.exe accepts zero as LARGEST in some vendor libraries.
            0 | IMAGE_COMDAT_SELECT_LARGEST => Some(Self::new(LeaderSelection::Largest)),
            7 => Some(Self::new(LeaderSelection::Newest)),
            _ => None,
        }
    }
}
