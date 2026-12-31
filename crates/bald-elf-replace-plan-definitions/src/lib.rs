//! What each changed object a patch lays out defines: the sections that
//! hold pinned names, and the globals it provides.

use bald_elf_replace_copies::{Incumbent, Resolution, entry::Pinned};
use bald_elf_replace_object::Object;
use bald_elf_replace_refused::{Movement, Refused};
use bald_elf_types::{SHF_TLS, STB_WEAK, STT_FUNC, STT_TLS};
use rustc_hash::{FxHashMap, FxHashSet};

/// A global that an object provides.
#[derive(Clone, Copy)]
pub struct Provided {
    pub section: usize,
    pub value: u64,
    pub size: u64,
    pub function: bool,
    pub weak: bool,
    pub visibility: u8,
}
impl Provided {
    fn new(section: usize, symbol: &bald_elf_replace_elf::Symbol) -> Self {
        Self {
            section,
            value: symbol.value,
            size: symbol.size,
            function: symbol.kind() == STT_FUNC,
            weak: symbol.binding() == STB_WEAK,
            visibility: symbol.visibility(),
        }
    }
}
/// Pinned section names and provided globals.
pub struct Definitions {
    pub pinned_in: Vec<Vec<(u64, Pinned)>>,
    pub defined: FxHashMap<Vec<u8>, Provided>,
}
pub type ImageNames<'m> = (
    &'m FxHashMap<Vec<u8>, bald_elf_replace_elf::Symbol>,
    &'m FxHashMap<Vec<u8>, bald_elf_replace_image::Import>,
    // The functions that patches moved: where the jump is and where it goes.
    &'m FxHashMap<Vec<u8>, (u64, u64)>,
);
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn definitions_of<'o>(
    par: &bald_par::Par,
    (object, present): (&Object<'o>, Option<&FxHashMap<usize, u64>>),
    discarded: &[bool],
    pinned: &FxHashMap<Vec<u8>, Pinned>,
    elsewhere: &dyn Fn(&[u8]) -> Incumbent,
    claimed: &mut FxHashSet<&'o [u8]>,
    (image_globals, imports, jumps): ImageNames<'_>,
    (in_old, (image, address)): (&dyn Fn(u64) -> bool, Resolution<'_, '_>),
) -> Result<Definitions, Refused> {
    let mut pinned_in: Vec<Vec<(u64, Pinned)>> = vec![Vec::new(); object.elf.sections.len()];
    let mut defined = FxHashMap::default();
    for (i, symbol) in object.symbols.iter().enumerate() {
        if symbol.binding() == bald_elf_types::STB_LOCAL || !symbol.in_section() {
            continue;
        }
        if symbol.kind() == bald_elf_types::STT_GNU_IFUNC {
            return Err("a changed object defines an indirect function".into());
        }
        let section = symbol.shndx as usize;
        if discarded.get(section).copied().unwrap_or(true) {
            continue;
        }
        let name = object.symbol_name(i);
        // Unchanged objects keep the image's existing definitions. One that the image does not name lost to another
        // object's, even if the link collected that.
        if let Some(&base) = present.and_then(|p| p.get(&section)) {
            let at = base.wrapping_add(symbol.value);
            let own = |value: u64| value == at || jumps.get(name) == Some(&(value, at));
            if image_globals.get(name).is_some_and(|g| own(g.value)) && claimed.insert(name) {
                defined.insert(name.to_vec(), Provided::new(section, symbol));
            }
            continue;
        }
        let incumbent = elsewhere(name);
        if incumbent != Incumbent::Absent || !claimed.insert(name) {
            if symbol.binding() != STB_WEAK || incumbent == Incumbent::WeakPin {
                return Err(format!("{} is defined by two changed objects", String::from_utf8_lossy(name)).into());
            }
            continue;
        }
        if let Some(&pinned) = pinned.get(name) {
            bald_elf_replace_object::identity::binding(*symbol, image_globals.get(name), pinned.weak)?;
            // A definition that is hidden no longer, or is now: a full link
            // decides again what the name is to the rest of the image.
            if pinned.visibility.is_some_and(|was| was != symbol.visibility()) {
                return Err(format!(
                    "a global visibility transition needs a full link: {}",
                    String::from_utf8_lossy(name)
                )
                .into());
            }
            // What moves leaves a jump at its old address, which serves only calls.
            if pinned.function && symbol.kind() != STT_FUNC {
                return Err(format!("{} is no longer a function", String::from_utf8_lossy(name)).into());
            }
            pinned_in[section].push((symbol.value, pinned));
        } else if let Some(other) = image_globals.get(name) {
            // A full link reports a thread-local and an ordinary definition of one name.
            if (other.kind() == STT_TLS) != (symbol.kind() == STT_TLS) {
                let name = String::from_utf8_lossy(name);
                return Err(format!("{name} is thread-local in one of its definitions only").into());
            }
            if !in_old(other.value) {
                if bald_elf_replace_copies::promotion(object, symbol, other) {
                    return Err(Refused::Moves(Movement::Promote(name.to_vec())));
                }
                if symbol.binding() != STB_WEAK {
                    return Err(format!(
                        "{} is defined by another object too, at {:#x}",
                        String::from_utf8_lossy(name),
                        other.value
                    )
                    .into());
                }
                // Input order selects weak copies; COMDAT copies share one definition.
                let group = object.group_of.get(section).copied().flatten().and_then(|group| object.groups.get(group));
                let grouped = group.is_some_and(|group| group.comdat);
                // A copy may be a pointer, as LLVM's headers give nearly every
                // object one to check its build flags by. What it points to must
                // stay where the image has it: the image's copy names its target
                // by address alone, and an edit can part two names of one address.
                let settled = |name: &[u8]| address(name).filter(|&at| !in_old(at));
                let identical = || {
                    let resolution: Resolution<'_, '_> = (image, &settled);
                    bald_elf_replace_copies::identical_resolved(par, object, section, symbol, other, resolution)
                };
                // A definition the image holds as a local does not show its strength.
                if matches!(other.binding(), STB_WEAK | bald_elf_types::STB_LOCAL) && !grouped && !identical() {
                    return Err(format!(
                        "a new weak definition of {} may change input-order resolution",
                        String::from_utf8_lossy(name)
                    )
                    .into());
                }
                // A weak copy loses to the image's strong definition.
                continue;
            }
        } else if imports.contains_key(name) {
            return Err(format!(
                "a changed object now defines {}, which the image imports",
                String::from_utf8_lossy(name)
            )
            .into());
        }
        defined.insert(name.to_vec(), Provided::new(section, symbol));
    }
    let mut aliases = FxHashMap::default();
    for (section, names) in pinned_in.iter().enumerate() {
        for &(value, pinned) in names {
            let at = (section, value);
            // A thread-local's address is the template's, which other
            // sections share.
            let thread_local = object.elf.sections[section].flags & SHF_TLS != 0;
            // An empty section (a function of no code) is where the next
            // one starts, and names nothing of its own.
            if object.elf.sections[section].size == 0 {
                continue;
            }
            if aliases.insert((pinned.address, thread_local), at).is_some_and(|previous| previous != at) {
                return Err("pinned aliases no longer identify the same definition".into());
            }
        }
    }
    Ok(Definitions { pinned_in, defined })
}
/// The jump to a function that an unchanged object keeps stays its own: `jumps` has where each is and where it goes.
pub fn keep_jumps(
    present: &FxHashMap<usize, u64>,
    defined: &FxHashMap<Vec<u8>, Provided>,
    address: &[Option<u64>],
    jumps: &FxHashMap<Vec<u8>, (u64, u64)>,
    thunks: &mut Vec<(u64, u64)>,
) {
    if jumps.is_empty() {
        return;
    }
    let mut had: FxHashSet<(u64, u64)> = thunks.iter().copied().collect();
    for (name, &Provided { section, value, .. }) in defined.iter().filter(|(_, at)| present.contains_key(&at.section)) {
        let at = address.get(section).copied().flatten().map(|base| base + value);
        if let Some(&jump) = jumps.get(name).filter(|jump| Some(jump.1) == at)
            && had.insert(jump)
        {
            thunks.push(jump);
        }
    }
}
/// Where the names in `unfold` are, which move with what they name.
#[inline]
pub fn movable(unfold: &FxHashSet<Vec<u8>>, pinned: &FxHashMap<Vec<u8>, Pinned>) -> FxHashSet<u64> {
    unfold.iter().filter_map(|name| Some(pinned.get(name)?.address)).collect()
}

/// Where the names that an object defines are, now that its sections have
/// their places. `retired` gets those that left a pinned address.
#[allow(clippy::type_complexity)]
pub fn names(
    sections: &[bald_elf_replace_elf::Section],
    pinned: &FxHashMap<Vec<u8>, Pinned>,
    (pinned_in, defined): (&[Vec<(u64, Pinned)>], FxHashMap<Vec<u8>, Provided>),
    (address, moved, left, verify): (&[Option<u64>], &[bool], &FxHashSet<(usize, u64)>, &[usize]),
    template: bool,
    retired: &mut Vec<(Vec<u8>, u64, u64)>,
) -> FxHashMap<Vec<u8>, Pinned> {
    let mut names = FxHashMap::default();
    for (name, Provided { section, value, size, function, weak, visibility }) in defined {
        let Some(base) = address.get(section).copied().flatten() else {
            continue;
        };
        // Pinned names keep their address; new and moved ones follow their section.
        let pin = pinned.get(&name);
        // What is left at a shared address is the other sections'.
        let goes = moved[section] || left.contains(&(section, value));
        let alias = || pinned_in[section].iter().find(|(v, _)| *v == value).map(|(_, p)| p);
        let afresh = template && sections[section].flags & bald_elf_types::SHF_TLS != 0;
        let placed = (base + value, sections[section].size.saturating_sub(value));
        let entry = Pinned::publish(pin, alias, goes, afresh, placed);
        if let Some((old_address, room)) = entry.retired {
            retired.push((name.clone(), old_address, room));
        }
        // (Also one whose name lost its pin, while the section stays where others are.)
        let (address, room, shared) = (entry.address, entry.room, entry.shared || verify.contains(&section));
        names.insert(name, Pinned { address, room, function, size, weak, visibility: Some(visibility), shared });
    }
    names
}
