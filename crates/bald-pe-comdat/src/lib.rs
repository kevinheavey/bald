use bald_binary_read::endian::{ByteOrder, Le};
use bald_pe_names::names;
use bald_pe_write_types::{InputSectionId, InputSectionRef};

use anyhow::{Context, Result, bail, ensure};
use bald_coff::CoffObject;
#[cfg(test)]
use bald_coff_types::IMAGE_FILE_MACHINE_AMD64;
use bald_coff_types::{
    IMAGE_COMDAT_SELECT_ANY, IMAGE_COMDAT_SELECT_ASSOCIATIVE, IMAGE_COMDAT_SELECT_EXACT_MATCH,
    IMAGE_COMDAT_SELECT_LARGEST, IMAGE_COMDAT_SELECT_NODUPLICATES, IMAGE_COMDAT_SELECT_SAME_SIZE, IMAGE_SCN_LNK_COMDAT,
    IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_STATIC,
};
use bald_par::Par;
use rayon::prelude::*;
use rustc_hash::FxHashMap;

mod autortfm;

/// A COMDAT section's role: a selectable leader keyed by its leader symbol, or
/// a section associated with another (kept iff the parent is kept).
#[derive(Clone, Copy)]
pub enum Comdat<'a> {
    /// Rejected by pre-LTO selection; never reconsider after optimization.
    Discarded,
    /// An earlier winner displaced later: local symbols still address its bytes.
    LocalOnly {
        key: &'a [u8],
    },
    /// An associated section of an earlier, displaced winner; retain only local identities.
    LocalOnlyAssociative {
        parent: InputSectionId,
    },
    Leader {
        key: &'a [u8],
        selection: LeaderMode,
    },
    Associative {
        parent: InputSectionId,
    },
    /// LLVM private-linkage data: a COMDAT with a local (rather than external)
    /// leader. Its identity is object-local, so it is always independently kept.
    Unique,
}

impl Comdat<'_> {
    /// Only the COMDAT leader is replaced; other external aliases still name
    /// the earlier contribution and retain ordinary duplicate diagnostics.
    pub fn replaces_name(self, name: &[u8]) -> bool {
        matches!(self, Self::LocalOnly { key } if key == name) || matches!(self, Self::LocalOnlyAssociative { .. })
    }
}

/// Follow metadata's COMDAT associations to their owner. Displaced copies
/// retain the same parent links. A full pass without a root means a cycle.
#[inline]
pub fn association_owner(roles: &[Option<Comdat<'_>>], mut section: usize) -> Option<usize> {
    for _ in 0..roles.len() {
        match roles[section] {
            Some(Comdat::Associative { parent } | Comdat::LocalOnlyAssociative { parent }) => section = parent.index(),
            _ => return Some(section),
        }
    }
    None
}

/// Classify each of an object's sections that participates in a COMDAT. The
/// section-definition symbol carries the selection; the COMDAT's identity is
/// the *next* symbol, its leader. Associative sections name their parent via
/// the aux `Number` field. Probe codegen can lower an IR alias leader to a
/// weak external whose private fallback names the real COMDAT.
pub fn lto_roles<'a>(objects: &'a [CoffObject<'_>], probes: &[usize]) -> Result<Vec<Vec<Option<Comdat<'a>>>>> {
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
            let target = &object.symbols[target.index()];
            let Some(section) = usize::try_from(target.section_number).ok().and_then(|n| n.checked_sub(1)) else {
                continue;
            };
            if let Some(Comdat::Leader { key, selection }) = roles[index][section]
                && selection != LeaderMode::NO_DUPLICATES
                && key == object.symbol_name(target)
                && key.starts_with(b".weak.")
            {
                roles[index][section] = Some(Comdat::Leader { key: object.symbol_name(symbol), selection });
            }
        }
    }
    Ok(roles)
}

pub fn comdat_info<'a>(o: &'a CoffObject) -> Result<Vec<Option<Comdat<'a>>>> {
    let mut info: Vec<Option<Comdat<'a>>> = vec![None; o.sections.len()];
    if !o.sections.iter().any(|section| section.characteristics & IMAGE_SCN_LNK_COMDAT != 0) {
        return Ok(info);
    }
    // GNU COFF can put all section definitions before all leaders. Build its
    // per-section fallback index only if the usual adjacent leader is absent.
    let mut fallback_leaders = None;
    for (i, sym) in o.symbols.iter().enumerate() {
        if sym.aux_count == 0
            || sym.section_number <= 0
            || sym.storage_class != IMAGE_SYM_CLASS_STATIC
            || sym.value != 0
            || sym.sym_type != 0
        {
            continue;
        }
        let sidx = sym.section_number as usize - 1;
        if sidx >= o.sections.len() || o.sections[sidx].characteristics & IMAGE_SCN_LNK_COMDAT == 0 {
            continue;
        }
        let aux = o
            .first_aux_record(i)
            .with_context(|| format!("{}: COMDAT section {sidx} has no auxiliary record", o.name))?;
        if let Some(Some(keep)) = o.selected_comdats.get(sidx) {
            info[sidx] = Some(if *keep { Comdat::Unique } else { Comdat::Discarded });
            continue;
        }
        if info[sidx].is_some() {
            bail!("{}: COMDAT section {} has multiple section-definition symbols", o.name, sidx + 1);
        }
        let selection = aux[14];
        if selection == IMAGE_COMDAT_SELECT_ASSOCIATIVE {
            // Only bigobj's 20-byte aux record has a high half (bytes
            // 16-17); in an ordinary 18-byte one those bytes are padding.
            let high = if aux.len() >= 20 { [aux[16], aux[17]] } else { [0, 0] };
            let parent = u32::from_le_bytes([aux[12], aux[13], high[0], high[1]]) as usize;
            if parent == 0 || parent > o.sections.len() || parent - 1 == sidx {
                bail!("{}: COMDAT section {} has invalid associative parent {}", o.name, sidx + 1, parent);
            }
            info[sidx] = Some(Comdat::Associative { parent: InputSectionId::from_usize_unchecked(parent - 1) });
        } else if let Some(selection) = LeaderMode::decode(selection) {
            // LLVM/MSVC normally place the external leader immediately after
            // the section-definition symbol and its aux record. GNU COFF puts
            // all section definitions in one block and the external leaders
            // later, so fall back to the first external defined in this same
            // section. GNU unwind fragments (`.xdata$func`/`.pdata$func`) have
            // no external symbol at all; for those the unique full section
            // name is the COMDAT key.
            let leader_idx = i + 1 + sym.aux_count as usize;
            let immediate = o.symbols.get(leader_idx).filter(|leader| {
                leader.section_number as usize == sidx + 1 && leader.storage_class == IMAGE_SYM_CLASS_EXTERNAL
            });
            let leader = if let Some(leader) = immediate {
                Some(leader)
            } else {
                let leaders = fallback_leaders.get_or_insert_with(|| {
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
                        ) && symbol.aux_count == 0
                        {
                            *local = true;
                        }
                    }
                    index
                });
                (leaders[sidx].0 != u32::MAX).then(|| &o.symbols[leaders[sidx].0 as usize])
            };
            let (key, selection) = if let Some(leader) = leader {
                let mode = if selection == LeaderMode::ANY && autortfm::has_prefix(o, sidx, leader) {
                    LeaderMode::AUTO_RTFM_ANY
                } else {
                    selection
                };
                (o.symbol_name(leader), mode)
            } else if o.symbols.get(leader_idx).is_some_and(|leader| {
                leader.section_number as usize == sidx + 1
                    && matches!(leader.storage_class, IMAGE_SYM_CLASS_STATIC | bald_coff_types::IMAGE_SYM_CLASS_LABEL)
                    && leader.aux_count == 0
            }) || fallback_leaders.as_ref().is_some_and(|index| index[sidx].1)
            {
                // Clang private constants and MSVC static functions can have
                // local leaders; MSVC may place them after all section records.
                // Their identities cannot collide across objects.
                info[sidx] = Some(Comdat::Unique);
                continue;
            } else if matches!(
                o.section_name_at(sidx),
                // GNU's per-function fragments (.pdata$, .xdata$, and the
                // DWARF .eh_frame$ and .debug_frame$): their suffix names the
                // function.
                name if name.starts_with(b".gnu.linkonce.") || name.contains(&b'$') && !name.starts_with(b".text$")
            ) {
                (o.section_name_at(sidx), selection)
            } else {
                bail!("{}: COMDAT section {} has no external leader symbol", o.name, sidx + 1);
            };
            if key.is_empty() {
                bail!("{}: COMDAT section {} has an empty key", o.name, sidx + 1);
            }
            info[sidx] = Some(Comdat::Leader { key, selection });
        } else {
            return Err(bald_error::unsupported(format!(
                "{}: COMDAT section {} has unsupported selection {}",
                o.name,
                sidx + 1,
                selection
            )));
        }
    }
    // GNU PE objects do not consistently emit section-definition symbols for
    // per-function unwind fragments, but their `$` suffix names the owning
    // `.text$...` COMDAT, so model `.pdata$...`/`.xdata$...` as associative
    // with it. The suffix index is lazy: rescanning large objects would be
    // quadratic.
    let mut text_sections = None;
    for (section, role) in info.iter_mut().enumerate() {
        if o.sections[section].characteristics & IMAGE_SCN_LNK_COMDAT == 0 {
            continue;
        }
        let name = o.section_name_at(section);
        // A suffix is only a GNU fallback. MSVC also uses .xdata$x for
        // independently keyed RTTI records; never replace their real leader
        // or an explicit associative parent with a coincidentally named code
        // section.
        // Only unkeyed fragments and those keyed by their own name follow a
        // suffix. A static leader (MSVC's object-local `.xdata$x` throw
        // information for anonymous-namespace types) is unique to its object:
        // tying it to an unrelated `.text$x` funclet COMDAT would discard it
        // with that COMDAT while its own code still refers to it.
        let follows_suffix = match role {
            None => true,
            Some(Comdat::Leader { key, .. }) => *key == name,
            Some(_) => false,
        };
        if !follows_suffix {
            continue;
        }
        // GNU's DWARF fragments (`.eh_frame$...`, `.debug_frame$...`) follow
        // their function the same way, and may have no symbol at all.
        let gnu_fragment = !name.starts_with(b".pdata$")
            && !name.starts_with(b".xdata$")
            && !name.starts_with(b".text$")
            && role.as_ref().is_none_or(|role| matches!(role, Comdat::Leader { key, .. } if *key == name));
        let suffix = name
            .strip_prefix(b".pdata$")
            .or_else(|| name.strip_prefix(b".xdata$"))
            .or_else(|| gnu_fragment.then(|| name.iter().position(|&c| c == b'$').map(|at| &name[at + 1..])).flatten());
        let Some(suffix) = suffix else {
            continue;
        };
        let text_sections = text_sections.get_or_insert_with(|| {
            let mut sections = FxHashMap::default();
            for (section, _) in o.sections.iter().enumerate() {
                if let Some(suffix) = o.section_name_at(section).strip_prefix(b".text$") {
                    sections.entry(suffix).or_insert(section);
                }
            }
            sections
        });
        if let Some(&parent) = text_sections.get(suffix) {
            *role = Some(Comdat::Associative { parent: InputSectionId::from_usize_unchecked(parent) });
        } else if role.is_none() && gnu_fragment {
            // GNU ld's link-once rule: one section of each name survives.
            *role = Some(Comdat::Leader { key: name, selection: LeaderMode::ANY });
        }
    }
    for (section, (header, role)) in o.sections.iter().zip(&info).enumerate() {
        if header.characteristics & IMAGE_SCN_LNK_COMDAT != 0 && role.is_none() {
            bail!("{}: COMDAT section {} has no valid section-definition symbol", o.name, section + 1);
        }
    }
    for (role, selected) in info.iter_mut().zip(&o.selected_comdats) {
        if let Some(keep) = selected {
            *role = Some(if *keep { Comdat::Unique } else { Comdat::Discarded });
        }
    }
    Ok(info)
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
/// let role = Comdat::Leader { key: b"bad", selection: 255u8 };
/// ```
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LeaderMode(LeaderSelection);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
enum LeaderSelection {
    NoDuplicates = IMAGE_COMDAT_SELECT_NODUPLICATES,
    Any = IMAGE_COMDAT_SELECT_ANY,
    SameSize = IMAGE_COMDAT_SELECT_SAME_SIZE,
    ExactMatch = IMAGE_COMDAT_SELECT_EXACT_MATCH,
    Largest = IMAGE_COMDAT_SELECT_LARGEST,
    Newest = 7,
    AutoRtfmAny = u8::MAX,
}

impl LeaderMode {
    pub const ANY: Self = Self(LeaderSelection::Any);
    pub const AUTO_RTFM_ANY: Self = Self(LeaderSelection::AutoRtfmAny);
    pub const NO_DUPLICATES: Self = Self(LeaderSelection::NoDuplicates);

    pub fn is_any(self) -> bool {
        matches!(self, Self::ANY | Self::AUTO_RTFM_ANY)
    }

    pub fn content_sensitive(self) -> bool {
        !self.is_any() && self != Self::NO_DUPLICATES
    }

    /// The selection byte stored in incremental keys and digests.
    pub fn wire(self) -> u8 {
        if self == Self::AUTO_RTFM_ANY { IMAGE_COMDAT_SELECT_ANY } else { self.0 as u8 }
    }

    pub fn decode(raw: u8) -> Option<Self> {
        match raw {
            IMAGE_COMDAT_SELECT_NODUPLICATES => Some(Self(LeaderSelection::NoDuplicates)),
            IMAGE_COMDAT_SELECT_ANY => Some(Self(LeaderSelection::Any)),
            IMAGE_COMDAT_SELECT_SAME_SIZE => Some(Self(LeaderSelection::SameSize)),
            IMAGE_COMDAT_SELECT_EXACT_MATCH => Some(Self(LeaderSelection::ExactMatch)),
            // link.exe accepts zero as LARGEST in some vendor libraries.
            0 | IMAGE_COMDAT_SELECT_LARGEST => Some(Self(LeaderSelection::Largest)),
            7 => Some(Self(LeaderSelection::Newest)),
            _ => None,
        }
    }
}

#[derive(Clone, Copy)]
struct ComdatWinner {
    input: InputSectionRef,
    selection: LeaderSelection,
    autortfm: bool,
    mixed: bool,
}

const _: () = assert!(size_of::<LeaderSelection>() == 1 && size_of::<ComdatWinner>() == 12);

fn merge_comdat(
    previous: &mut ComdatWinner,
    mut candidate: ComdatWinner,
    objects: &[CoffObject],
    info: &[Vec<Option<Comdat>>],
    mingw: bool,
    msvc_ltcg: bool,
) -> Result<()> {
    // ANY retains the first definition without inspecting either contribution.
    // Avoid chasing section metadata for the common duplicate-template case.
    if previous.selection == LeaderSelection::Any && candidate.selection == LeaderSelection::Any {
        return Ok(());
    }
    let object = &objects[candidate.input.object().index()];
    let section_index = candidate.input.section().index();
    let Some(Comdat::Leader { key, .. }) = info[candidate.input.object().index()][section_index] else {
        unreachable!()
    };
    let previous_object = previous.input.object().index();
    let previous_section = previous.input.section().index();
    let old = &objects[previous_object].sections[previous_section];
    let new = &object.sections[section_index];
    if msvc_ltcg {
        // LINK applies the incumbent's rule. A replacement keeps
        // its own rule for subsequent contributions.
        let replace = match (previous.selection, candidate.selection) {
            (LeaderSelection::Largest, _) => Some(new.size_of_raw_data > old.size_of_raw_data),
            (LeaderSelection::Any, LeaderSelection::Largest) => Some(true),
            _ => None,
        };
        if let Some(replace) = replace {
            if replace {
                *previous = candidate;
            }
            return Ok(());
        }
    }
    // MSVC uses ANY for /GR- vftables and LARGEST for /GR. Mixed
    // RTTI settings are valid; use LARGEST regardless of input order.
    if matches!(
        (previous.selection, candidate.selection),
        (LeaderSelection::Any, LeaderSelection::Largest) | (LeaderSelection::Largest, LeaderSelection::Any)
    ) {
        previous.selection = LeaderSelection::Largest;
        candidate.selection = LeaderSelection::Largest;
    }
    // GCC marks typeinfo SAME_SIZE where clang writes ANY. lld in MinGW mode
    // merges the two as SAME_SIZE, including the auxiliary-length fallback.
    if mingw
        && matches!(
            (previous.selection, candidate.selection),
            (LeaderSelection::Any, LeaderSelection::SameSize) | (LeaderSelection::SameSize, LeaderSelection::Any)
        )
    {
        previous.selection = LeaderSelection::SameSize;
        candidate.selection = LeaderSelection::SameSize;
    }
    if previous.selection != candidate.selection {
        bail!(
            "conflicting COMDAT selection for `{}`: {} in {} and {} in {}",
            String::from_utf8_lossy(key),
            previous.selection as u8,
            objects[previous_object].name,
            candidate.selection as u8,
            object.name
        );
    }
    match candidate.selection {
        LeaderSelection::NoDuplicates => bail!(
            "duplicate COMDAT `{}` in {} and {}",
            String::from_utf8_lossy(key),
            objects[previous_object].name,
            object.name
        ),
        // GNU keeps the first NEWEST. AutoRTFM preference is handled
        // separately, after all potential LARGEST promotions.
        LeaderSelection::Any | LeaderSelection::AutoRtfmAny | LeaderSelection::Newest => {}
        LeaderSelection::SameSize => {
            let auxiliary_length = |object: &CoffObject<'_>, section: usize| {
                object.symbols.iter().enumerate().find_map(|(i, symbol)| {
                    (symbol.storage_class == IMAGE_SYM_CLASS_STATIC
                        && symbol.section_number == (section + 1) as i32
                        && symbol.value == 0
                        && symbol.sym_type == 0)
                        .then(|| object.first_aux_record(i))
                        .flatten()
                        .map(|aux| Le::get_at::<u32>(aux, 0))
                })
            };
            if old.size_of_raw_data != new.size_of_raw_data
                && !(mingw
                    && auxiliary_length(object, section_index).is_some_and(|length| {
                        auxiliary_length(&objects[previous_object], previous_section) == Some(length)
                    }))
            {
                bail!(
                    "COMDAT `{}` has different sizes in {} ({}) and {} ({})",
                    String::from_utf8_lossy(key),
                    objects[previous_object].name,
                    old.size_of_raw_data,
                    object.name,
                    new.size_of_raw_data
                );
            }
        }
        LeaderSelection::ExactMatch => {
            if old.size_of_raw_data != new.size_of_raw_data
                || object.section_data(new) != objects[previous_object].section_data(old)
            {
                bail!(
                    "COMDAT `{}` has different contents in {} and {}",
                    String::from_utf8_lossy(key),
                    objects[previous_object].name,
                    object.name
                );
            }
        }
        LeaderSelection::Largest => {
            if new.size_of_raw_data > old.size_of_raw_data {
                *previous = candidate;
            }
        }
    }
    Ok(())
}

/// Select every leader before output placement. This is necessarily a
/// separate pass: LARGEST may replace an earlier input,
/// and all associative sections must follow the final winner rather than the
/// first candidate encountered. `mingw` (a GNU-style link) merges ANY with
/// SAME_SIZE as lld's MinGW mode does; lld-link refuses the mix. Given
/// `force_multiple` (`/FORCE:MULTIPLE`), a duplicate that selection rejects
/// leaves the first copy in place and is reported there, as lld-link does.
pub fn select_comdats(
    par: &Par,
    objects: &[CoffObject],
    info: &[Vec<Option<Comdat>>],
    mingw: bool,
    force_multiple: Option<&mut Vec<bald_pe_warning::Warning>>,
) -> Result<Vec<Vec<bool>>> {
    select_comdats_policy(par, objects, info, force_multiple, SelectionPolicy::Standard { mingw })
}
/// GNU ld keeps the first copy and warns on size/content mismatches.
pub fn select_comdats_gnu(
    par: &Par,
    objects: &[CoffObject],
    info: &[Vec<Option<Comdat>>],
    force_multiple: Option<&mut Vec<bald_pe_warning::Warning>>,
    warnings: &mut Vec<bald_pe_warning::Warning>,
) -> Result<Vec<Vec<bool>>> {
    select_comdats_policy(par, objects, info, force_multiple, SelectionPolicy::Gnu(warnings))
}
/// LLD preserves local identities of contributions that won when read and
/// were displaced later. Their external definitions still bind the final winner.
pub fn select_with_displaced<'a>(
    par: &Par,
    objects: &[CoffObject<'a>],
    info: &mut [Vec<Option<Comdat<'a>>>],
    mingw: bool,
    msvc_ltcg: Option<usize>,
    force_multiple: Option<&mut Vec<bald_pe_warning::Warning>>,
) -> Result<(Vec<Vec<bool>>, Vec<InputSectionRef>)> {
    let mut displaced = Vec::new();
    let policy = SelectionPolicy::TrackDisplaced { mingw, msvc_ltcg, displaced: &mut displaced };
    let mut kept = select_comdats_policy(par, objects, info, force_multiple, policy)?;
    if displaced.is_empty() {
        return Ok((kept, displaced));
    }
    for &input in &displaced {
        let oi = input.object().index();
        let si = input.section().index();
        if let Some(Comdat::Leader { key, .. }) = info[oi][si] {
            info[oi][si] = Some(Comdat::LocalOnly { key });
        }
        kept[oi][si] = true;
    }
    // Only objects holding a displaced leader change; resolving is idempotent
    // and redoing every object is expensive. Newly displaced sections, and
    // any error, follow in object order.
    let mut changed = vec![false; objects.len()];
    for input in &displaced {
        changed[input.object().index()] = true;
    }
    let associated: Vec<Result<Vec<InputSectionRef>>> = (par.iter(objects).zip(par.iter_mut(info)))
        .zip(par.iter_mut(&mut kept))
        .enumerate()
        .filter(|(oi, _)| changed[*oi])
        .map(|(oi, ((object, roles), selected))| {
            resolve_comdat_associations(object, roles, selected)?;
            // Preserve local references to displaced contributions without letting
            // their associative external definitions compete with the new group.
            let mut local = roles.iter().map(|role| matches!(role, Some(Comdat::LocalOnly { .. }))).collect::<Vec<_>>();
            resolve_comdat_associations(object, roles, &mut local)?;
            let mut displaced = Vec::new();
            for (si, (role, local)) in roles.iter_mut().zip(local).enumerate() {
                if local && let Some(Comdat::Associative { parent }) = *role {
                    *role = Some(Comdat::LocalOnlyAssociative { parent });
                    displaced.push(InputSectionRef::from_indices_unchecked(oi, si));
                }
            }
            Ok(displaced)
        })
        .collect();
    for more in associated {
        displaced.extend(more?);
    }
    Ok((kept, displaced))
}

enum SelectionPolicy<'a> {
    Standard { mingw: bool },
    Gnu(&'a mut Vec<bald_pe_warning::Warning>),
    TrackDisplaced { mingw: bool, msvc_ltcg: Option<usize>, displaced: &'a mut Vec<InputSectionRef> },
}

fn select_comdats_policy(
    par: &Par,
    objects: &[CoffObject],
    info: &[Vec<Option<Comdat>>],
    force_multiple: Option<&mut Vec<bald_pe_warning::Warning>>,
    policy: SelectionPolicy<'_>,
) -> Result<Vec<Vec<bool>>> {
    let (mingw, gnu, displaced, msvc_ltcg) = match policy {
        SelectionPolicy::Standard { mingw } => (mingw, None, None, None),
        SelectionPolicy::Gnu(warnings) => (true, Some(warnings), None, None),
        SelectionPolicy::TrackDisplaced { mingw, msvc_ltcg, displaced } => (mingw, None, Some(displaced), msvc_ltcg),
    };
    let mut groups = vec![Vec::new(); info.len()];
    let mut kept: Vec<Vec<bool>> = par
        .iter(info)
        .zip(par.iter_mut(&mut groups))
        .enumerate()
        .map(|(object, (roles, group))| {
            roles
                .iter()
                .enumerate()
                .map(|(section, role)| {
                    if let Some(Comdat::Leader { key, selection }) = role {
                        // LINK accepts an unopposed NEWEST and rejects
                        // duplicates. GNU keeps the first and LLD rejects both.
                        let mut rule = selection.0;
                        if rule == LeaderSelection::Newest && msvc_ltcg.is_some() {
                            rule = LeaderSelection::NoDuplicates;
                        } else if rule == LeaderSelection::Newest && gnu.is_none() {
                            return Err(bald_error::unsupported(format!(
                                "{}: COMDAT section {} has unsupported selection {}",
                                objects[object].name,
                                section + 1,
                                selection.wire()
                            )));
                        }
                        let autortfm = *selection == LeaderMode::AUTO_RTFM_ANY;
                        group.push((
                            *key,
                            ComdatWinner {
                                input: InputSectionRef::from_indices_unchecked(object, section),
                                selection: if mingw && autortfm { LeaderSelection::Any } else { rule },
                                autortfm: !mingw && autortfm,
                                mixed: false,
                            },
                        ));
                    }
                    Ok(role.is_none() || matches!(role, Some(Comdat::Unique)))
                })
                .collect::<Result<Vec<_>>>()
        })
        .collect::<Result<Vec<_>>>()?;
    // C2 is first in the extraction list. LINK resolves native leaders
    // before comparing the generated contribution with their winner.
    // Rotate the group descriptors only, preserving object identities.
    if let Some(generated) = msvc_ltcg {
        ensure!(generated < groups.len(), "MSVC LTCG contribution is outside the COFF object list");
        groups[generated..].rotate_left(1);
    }
    // Each name's candidates retain input order even when independent names
    // are merged concurrently. Preserve the earliest input-order diagnostic.
    let error = bald_par::Mutex::new(None::<((usize, usize), anyhow::Error)>);
    let forced = bald_par::Mutex::new(Vec::new());
    let force = force_multiple.is_some();
    let displaced_inputs = bald_par::Mutex::new(Vec::new());
    let preferences = bald_par::Mutex::new(Vec::new());
    let mut winners = names::NameMap::from_groups(par, &groups, |previous, mut candidate| {
        if gnu.is_some()
            && previous.selection != LeaderSelection::NoDuplicates
            && candidate.selection != LeaderSelection::NoDuplicates
        {
            if matches!(candidate.selection, LeaderSelection::SameSize | LeaderSelection::ExactMatch) {
                let (old_object, old_section) = (previous.input.object().index(), previous.input.section().index());
                let (new_object, new_section) = (candidate.input.object().index(), candidate.input.section().index());
                let old = &objects[old_object].sections[old_section];
                let new = &objects[new_object].sections[new_section];
                if old.size_of_raw_data != new.size_of_raw_data
                    || candidate.selection == LeaderSelection::ExactMatch
                        && objects[old_object].section_data(old) != objects[new_object].section_data(new)
                {
                    let warning = format!(
                        "warning: duplicate section `{}` has different size/contents",
                        String::from_utf8_lossy(objects[new_object].section_name_at(new_section))
                    );
                    forced.with(|forced| forced.push(((new_object, new_section), warning)));
                }
            }
            return;
        }
        if previous.selection == LeaderSelection::Any && candidate.selection == LeaderSelection::Any {
            // C2 pick-any takes priority over the native pick-any winner.
            if msvc_ltcg == Some(candidate.input.object().index())
                && previous.input.object() != candidate.input.object()
            {
                *previous = candidate;
            }
            return;
        }
        if previous.selection == LeaderSelection::AutoRtfmAny {
            previous.selection = LeaderSelection::Any;
        }
        if candidate.selection == LeaderSelection::AutoRtfmAny {
            candidate.selection = LeaderSelection::Any;
            if previous.selection == LeaderSelection::Any && !previous.autortfm && !previous.mixed {
                let (oi, si) = (candidate.input.object().index(), candidate.input.section().index());
                let Some(Comdat::Leader { key, .. }) = info[oi][si] else { unreachable!() };
                preferences.with(|preferences| preferences.push((key, candidate)));
                previous.autortfm = true;
            }
        }
        if previous.selection == LeaderSelection::Any && candidate.selection == LeaderSelection::Any {
            return;
        }
        let old_input = previous.input;
        let merged = merge_comdat(previous, candidate, objects, info, mingw, msvc_ltcg.is_some());
        previous.mixed = true;
        if let Err(failure) = merged {
            let position = (candidate.input.object().index(), candidate.input.section().index());
            if force {
                let failure = failure.to_string();
                forced.with(|forced| forced.push((position, failure)));
                return;
            }
            error.with(|error| {
                if error.as_ref().is_none_or(|(old, _)| position < *old) {
                    *error = Some((position, failure));
                }
            });
        }
        if displaced.is_some() && previous.input != old_input {
            displaced_inputs.with(|displaced| displaced.push(old_input));
        }
    });
    if let Some((_, error)) = error.into_inner() {
        return Err(error);
    }
    // Resolve the AutoRTFM tie only for groups whose candidates were all ANY.
    // An ensuing LARGEST promotion must still compare against the input-order winner.
    for (key, preferred) in preferences.into_inner() {
        if winners.get(key).is_some_and(|winner| !winner.mixed) {
            winners.insert(key, preferred);
        }
    }
    if let Some(warnings) = gnu.or(force_multiple) {
        let mut forced = forced.into_inner();
        forced.sort_unstable();
        warnings.extend(forced.into_iter().map(|(_, warning)| warning.into()));
    }

    if winners.len() >= 16384 && rayon::current_num_threads() > 1 {
        let rows: Vec<_> = kept.iter_mut().map(|row| bald_parallel_write::SharedMut::new(row)).collect();
        winners.par_values(par).for_each(|winner| {
            // SAFETY: each section supplies exactly one leader key, so winners
            // have distinct input-section identities. All indices came from
            // the corresponding info rows used to allocate `kept` above.
            unsafe {
                rows[winner.input.object().index()].write(winner.input.section().index(), true);
            }
        });
    } else {
        for winner in winners.values() {
            kept[winner.input.object().index()][winner.input.section().index()] = true;
        }
    }
    // Associations never cross object boundaries. Resolve each object's
    // dropped sections and association chains independently, retaining input
    // order when selecting an error.
    let resolved: Vec<Result<()>> = par
        .iter_mut(&mut kept)
        .zip(par.iter(objects))
        .zip(par.iter(info))
        .map(|((kept, object), roles)| resolve_comdat_associations(object, roles, kept))
        .collect();
    for result in resolved {
        result?;
    }
    if let Some(displaced) = displaced {
        *displaced = displaced_inputs.into_inner();
    }
    Ok(kept)
}

fn resolve_comdat_associations(object: &CoffObject<'_>, roles: &[Option<Comdat<'_>>], kept: &mut [bool]) -> Result<()> {
    // Kept DWARF goes the way of its COMDAT, as GNU ld's linkonce does.
    for (section, keep) in kept.iter_mut().enumerate() {
        if object.is_droppable_section(section) && !object.is_kept_dwarf(section) {
            *keep = false;
        }
    }
    // Most associations point directly to leaders. Allocate traversal state
    // only for chains, and walk those iteratively so valid bigobj inputs do
    // not exhaust a worker's stack.
    let mut chain_state: Option<Vec<u8>> = None;
    let mut chain = Vec::new();
    for section in 0..roles.len() {
        let Some(Comdat::Associative { parent }) = roles[section] else {
            continue;
        };
        let parent = parent.index();
        // MSVC also associates initializer fragments with ordinary sections.
        // Those parents keep their normal liveness, which the child follows.
        if !matches!(roles[parent], Some(Comdat::Associative { .. })) {
            kept[section] = kept[parent];
            continue;
        }
        let state = chain_state.get_or_insert_with(|| vec![0; roles.len()]);
        let mut current = section;
        while state[current] != 2 {
            if state[current] == 1 {
                bail!("{}: associative COMDAT cycle reaches section {}", object.name, current + 1);
            }
            state[current] = 1;
            chain.push(current);
            let Some(Comdat::Associative { parent }) = roles[current] else {
                break;
            };
            let parent = parent.index();
            current = parent;
        }
        let keep = kept[current];
        for current in chain.drain(..) {
            kept[current] = keep;
            state[current] = 2;
        }
    }
    Ok(())
}

#[cfg(test)]
mod comdat_key_tests {
    use super::*;

    fn object_bytes(leader: &[u8], selection: u8, body: &[u8]) -> Vec<u8> {
        // Put the external leader at symbol zero, before its section record,
        // and provide no external leader for the GNU .pdata$ fallback key.
        let table = 20 + 2 * 40 + body.len();
        let strings = table + 5 * 18;
        let string_bytes = if leader.len() > 8 { leader.len() + 1 } else { 0 };
        let mut bytes = vec![0; strings + 4 + string_bytes];
        bytes[100..table].copy_from_slice(body);
        Le::put_at(&mut bytes, 36, body.len() as u32);
        Le::put_at(&mut bytes, 40, 100u32);
        Le::put_at::<u16>(&mut bytes, 0, IMAGE_FILE_MACHINE_AMD64);
        Le::put_at(&mut bytes, 2, 2u16);
        Le::put_at(&mut bytes, 8, table as u32);
        Le::put_at(&mut bytes, 12, 5u32);
        for (section, name) in [b".text$a".as_slice(), b".pdata$x"].iter().enumerate() {
            let header = 20 + section * 40;
            bytes[header..header + name.len()].copy_from_slice(name);
            Le::put_at::<u32>(&mut bytes, header + 36, IMAGE_SCN_LNK_COMDAT);
            let record = table + (1 + section * 2) * 18;
            bytes[record..record + name.len()].copy_from_slice(name);
            Le::put_at(&mut bytes, record + 12, (section + 1) as u16);
            bytes[record + 16] = IMAGE_SYM_CLASS_STATIC;
            bytes[record + 17] = 1;
            bytes[record + 18 + 14] = if section == 0 { selection } else { IMAGE_COMDAT_SELECT_ANY };
        }
        if leader.len() <= 8 {
            bytes[table..table + leader.len()].copy_from_slice(leader);
        } else {
            Le::put_at(&mut bytes, table + 4, 4u32);
            bytes[strings + 4..strings + 4 + leader.len()].copy_from_slice(leader);
        }
        Le::put_at(&mut bytes, table + 12, 1u16);
        bytes[table + 16] = IMAGE_SYM_CLASS_EXTERNAL;
        Le::put_at(&mut bytes, strings, (4 + string_bytes) as u32);
        bytes
    }

    include!("../tests/unit/leader_selection.rs");

    #[test]
    fn gnu_newest_keeps_first() {
        bald_test_support_par::par(|par| {
            let bytes = [object_bytes(b"newest", 7, &[1]), object_bytes(b"newest", 7, &[2, 3])];
            let objects: Vec<_> = bytes.iter().map(|b| CoffObject::parse("newest", b).unwrap()).collect();
            let roles: Vec<_> = objects.iter().map(|o| comdat_info(o).unwrap()).collect();
            let mut warnings = Vec::new();
            let kept = select_comdats_gnu(par, &objects, &roles, None, &mut warnings).unwrap();
            assert!(kept[0][0]);
            assert!(!kept[1][0]);
            assert!(warnings.is_empty());
            assert!(select_comdats(par, &objects, &roles, false, None).is_err());
        })
    }

    #[test]
    fn ordinary_coff_associative_parent_ignores_aux_padding() {
        let mut bytes = object_bytes(b"first", IMAGE_COMDAT_SELECT_ANY, &[]);
        let aux = 20 + 2 * 40 + 4 * 18;
        Le::put_at(&mut bytes, aux + 12, 1u16);
        bytes[aux + 14] = IMAGE_COMDAT_SELECT_ASSOCIATIVE;
        bytes[aux + 16..aux + 18].copy_from_slice(&[0xff, 0xff]);
        let object = CoffObject::parse("object".to_string(), &bytes).unwrap();
        let Some(Comdat::Associative { parent }) = comdat_info(&object).unwrap()[1] else {
            panic!("missing associative section")
        };
        assert_eq!(parent.index(), 0);
    }

    #[test]
    fn nonadjacent_symbol_zero_and_section_keys_stay_object_local() {
        bald_test_support_par::par(|par| {
            let bytes = [
                object_bytes(b"first", IMAGE_COMDAT_SELECT_ANY, &[]),
                object_bytes(b"a_long_external_leader", IMAGE_COMDAT_SELECT_ANY, &[]),
                object_bytes(b"first", IMAGE_COMDAT_SELECT_ANY, &[]),
            ];
            let objects: Vec<_> = bytes
                .iter()
                .enumerate()
                .map(|(i, bytes)| CoffObject::parse(format!("object-{i}"), bytes).unwrap())
                .collect();
            let roles: Vec<_> = objects.iter().map(|o| comdat_info(o).unwrap()).collect();
            for (i, expected) in [b"first".as_slice(), b"a_long_external_leader", b"first"].iter().enumerate() {
                let Some(Comdat::Leader { key, .. }) = roles[i][0] else { panic!("missing symbol leader") };
                assert_eq!(key, *expected);
                let Some(Comdat::Leader { key, .. }) = roles[i][1] else { panic!("missing section leader") };
                assert_eq!(key, b".pdata$x");
            }
            assert_eq!(
                select_comdats(par, &objects, &roles, false, None).unwrap(),
                [vec![true, true], vec![true, false], vec![false, false]]
            );
        })
    }

    #[test]
    fn mingw_merges_any_with_same_size_and_lld_link_refuses_it() {
        bald_test_support_par::par(|par| {
            let any = IMAGE_COMDAT_SELECT_ANY;
            let same = IMAGE_COMDAT_SELECT_SAME_SIZE;
            for cases in [[same, any, same], [any, same, same]] {
                let bytes: Vec<_> =
                    cases.iter().map(|&selection| object_bytes(b"typeinfo", selection, &[0x90; 4])).collect();
                let objects: Vec<_> = bytes
                    .iter()
                    .enumerate()
                    .map(|(i, bytes)| CoffObject::parse(format!("ti-{i}"), bytes).unwrap())
                    .collect();
                let roles: Vec<_> = objects.iter().map(|o| comdat_info(o).unwrap()).collect();
                let kept = select_comdats(par, &objects, &roles, true, None).unwrap();
                assert_eq!(kept.iter().position(|sections| sections[0]), Some(0));
                let error = select_comdats(par, &objects, &roles, false, None).unwrap_err();
                assert!(error.to_string().contains("conflicting COMDAT selection"));
            }
        })
    }
}
