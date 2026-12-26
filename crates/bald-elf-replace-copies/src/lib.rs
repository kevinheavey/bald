#![forbid(clippy::pub_use)]

pub mod entry;

use bald_elf_replace_elf::{Symbol, span};
use bald_elf_replace_image::Image;
use bald_elf_replace_object::Object;
use rustc_hash::{FxHashMap, FxHashSet};

/// The global names and COMDAT signatures the objects have.
pub fn names_of<'a: 'o, 'o>(objects: impl Iterator<Item = &'o Object<'a>>) -> FxHashSet<&'a [u8]> {
    let mut names = FxHashSet::default();
    for object in objects {
        for (i, symbol) in object.symbols.iter().enumerate() {
            if symbol.binding() != bald_elf_types::STB_LOCAL {
                names.insert(object.symbol_name(i));
            }
        }
        names.extend(object.groups.iter().map(|group| group.signature));
    }
    names
}

/// Whether `symbol`, defined in `section` of `object`, is a copy of the
/// image's `other` that input order cannot tell apart, as rustc gives each
/// codegen unit: the same nonempty bytes, with no relocations, at an
/// address this copy's section alignment allows.
pub fn identical(
    par: &bald_par::Par,
    object: &Object<'_>,
    section: usize,
    symbol: &Symbol,
    other: &Symbol,
    image: &Image<'_>,
) -> bool {
    let output = &image.elf;
    let mine = object.elf.bytes(section).and_then(|bytes| span(bytes, symbol.value, symbol.size));
    let theirs = output.offset_of(other.value).and_then(|at| span(output.data, at, other.size));
    let align = object.elf.sections.get(section).map_or(1, |section| section.align.max(1));
    symbol.size != 0
        && symbol.size == other.size
        && other.value.wrapping_sub(symbol.value).is_multiple_of(align)
        && mine.is_some()
        && mine == theirs
        && object.relocations_of(par, section).is_empty()
        && !loader_changes(par, image, other, false)
}

/// Whether the loader puts something into the image's `other` that the file
/// does not show. A null pointer's bytes are then not the image's pointer:
/// the word of a symbolic relocation holds its addend alone, and so may that
/// of a relative one (`--no-apply-dynamic-relocs`), unless `shown` says that
/// `other` holds an address.
fn loader_changes(par: &bald_par::Par, image: &Image<'_>, other: &Symbol, shown: bool) -> bool {
    let writable = |section: &bald_elf_replace_elf::Section| section.flags & bald_elf_types::SHF_WRITE != 0;
    if image.dynamic.is_none() || !image.elf.sections.get(other.shndx as usize).is_none_or(writable) {
        return false;
    }
    let relative = image.machine.map_or(0, |machine| machine.kinds().relative);
    let within = |at: u64| at < other.value.saturating_add(other.size) && at.saturating_add(8) > other.value;
    if image.dynamic_relocations(par).iter().any(|rela| rela.kind != relative && within(rela.offset))
        || image.indirect(par).iter().any(|&(_, slot)| within(slot))
    {
        return true;
    }
    let word = |at: u64| {
        let bytes = image.elf.offset_of(at).and_then(|at| span(image.elf.data, at, 8))?;
        Some(u64::from_le_bytes(bytes.try_into().ok()?))
    };
    let mut words = (other.value.next_multiple_of(8)..other.value.saturating_add(other.size)).step_by(8);
    // (Every relative record is read only for a copy that may be a null pointer.)
    !shown
        && words.any(|at| word(at) == Some(0))
        && image.rela_dyn_in(Some(par)).is_some_and(|(_, records)| {
            let hidden = |rela: &bald_elf_replace_elf::Rela| word(rela.offset) != Some(rela.addend as u64);
            records.iter().any(|rela| rela.kind == relative && within(rela.offset) && hidden(rela))
        })
}

/// How a copy's relocations are resolved: the image, and the address it
/// gives a global name, if it gives one.
pub type Resolution<'r, 'a> = (&'r Image<'a>, &'r dyn Fn(&[u8]) -> Option<u64>);

/// [`identical`], or a copy whose relocations each put the address of a
/// name it does not define into a word, as the `DW.ref` words a C++ unit
/// keeps of a personality routine and the types it catches are: the same
/// bytes once each word holds what the image resolves its name to.
///
/// Only the relocations of the copy's own bytes count: without
/// `-fdata-sections` it shares `.data` with the object's other variables. One
/// that starts before it and may reach into it makes the copy another.
pub fn identical_resolved(
    par: &bald_par::Par,
    object: &Object<'_>,
    section: usize,
    symbol: &Symbol,
    other: &Symbol,
    (image, address): Resolution<'_, '_>,
) -> bool {
    let output = &image.elf;
    // The machine's relocation for a symbol's address in a word.
    let absolute = image.machine.map_or(0, |machine| machine.kinds().symbolic);
    let mut relocations = object.relocations_of(par, section);
    if relocations.is_empty() {
        return identical(par, object, section, symbol, other, image);
    }
    let end = symbol.value.saturating_add(symbol.size);
    relocations.retain(|rela| rela.offset < end && rela.offset.saturating_add(8) > symbol.value);
    let Some(mut mine) =
        object.elf.bytes(section).and_then(|bytes| span(bytes, symbol.value, symbol.size)).map(<[u8]>::to_vec)
    else {
        return false;
    };
    let theirs = output.offset_of(other.value).and_then(|at| span(output.data, at, other.size));
    let align = object.elf.sections.get(section).map_or(1, |section| section.align.max(1));
    let resolved = |rela: &bald_elf_replace_elf::Rela| {
        let target = object.symbols.get(rela.sym as usize)?;
        if rela.kind != absolute || target.binding() == bald_elf_types::STB_LOCAL || target.in_section() {
            return None;
        }
        let at = usize::try_from(rela.offset.checked_sub(symbol.value)?).ok()?;
        let value = address(object.symbol_name(rela.sym as usize))?.wrapping_add_signed(rela.addend);
        Some((at, value))
    };
    let mut shown = false;
    for rela in &relocations {
        let Some((at, value)) = resolved(rela) else { return false };
        let Some(word) = mine.get_mut(at..at.saturating_add(8)) else { return false };
        word.copy_from_slice(&value.to_le_bytes());
        shown |= value != 0;
    }
    symbol.size != 0
        && symbol.size == other.size
        && other.value.wrapping_sub(symbol.value).is_multiple_of(align)
        && theirs == Some(mine.as_slice())
        && !loader_changes(par, image, other, shown)
}

/// A new strong function collides with the image's default-visibility weak function.
pub fn promotion(object: &Object<'_>, new: &Symbol, old: &Symbol) -> bool {
    new.binding() == bald_elf_types::STB_GLOBAL && old_weak(old) && regular_function(object, *new)
}

fn old_weak(s: &Symbol) -> bool {
    s.in_section()
        && s.kind() == bald_elf_types::STT_FUNC
        && s.binding() == bald_elf_types::STB_WEAK
        && s.visibility() == 0
}

fn regular_function(object: &Object<'_>, s: Symbol) -> bool {
    s.in_section()
        && s.kind() == bald_elf_types::STT_FUNC
        && s.visibility() == 0
        && object.elf.sections.get(s.shndx as usize).is_some_and(|sec| {
            sec.kind == bald_elf_types::SHT_PROGBITS
                && sec.flags == (bald_elf_types::SHF_ALLOC | bald_elf_types::SHF_EXECINSTR)
        })
}

/// All matching definitions must be ordinary, fully adopted functions.
/// A second strong definition is a collision regardless of input order.
pub fn strong_owner<'a: 'o, 'o>(
    par: &bald_par::Par,
    name: &[u8],
    objects: impl Iterator<Item = (&'o Object<'a>, bool)>,
) -> Result<usize, String> {
    let mut winner = None;
    for (k, (object, whole)) in objects.enumerate() {
        for (i, &s) in object.symbols.iter().enumerate() {
            if s.binding() == bald_elf_types::STB_LOCAL || object.symbol_name(i) != name {
                continue;
            }
            if !whole || s.visibility() != 0 {
                return Err("a competing symbol cannot be placed in full with default visibility".into());
            }
            for &table in object.relocations.iter().flatten() {
                let relas = object.elf.relas(par, table).ok_or("cannot read references to the promoted function")?;
                if relas.iter().any(|r| {
                    r.sym as usize == i
                        && !matches!(
                            r.kind,
                            bald_elf_types::R_X86_64_PC32
                                | bald_elf_types::R_X86_64_PLT32
                                | bald_elf_types::R_X86_64_64
                        )
                }) {
                    return Err("a reference to the promoted function needs another relocation form".into());
                }
            }
            if s.shndx == 0 {
                continue;
            }
            if !regular_function(object, s) {
                return Err("a competing definition is not an ordinary function".into());
            }
            winner = select_owner(winner, k, s.binding())
                .map_err(|()| format!("ambiguous changed definition of {}", String::from_utf8_lossy(name)))?;
        }
    }
    winner.ok_or_else(|| "missing strong function after dependent discovery".into())
}

/// Fold a single validated definition into the unique strong owner.
fn select_owner(previous: Option<usize>, object: usize, binding: u8) -> Result<Option<usize>, ()> {
    match binding {
        bald_elf_types::STB_WEAK => Ok(previous),
        bald_elf_types::STB_GLOBAL if previous.is_none() => Ok(Some(object)),
        _ => Err(()),
    }
}

/// The global names `object` marks address-significant: those its
/// `.llvm_addrsig` lists, or every one it names if it has no such table.
pub fn significant<'a>(object: &'a Object<'_>) -> Box<dyn Iterator<Item = &'a [u8]> + 'a> {
    let global = move |index: usize| {
        let named = object.symbols.get(index).filter(|symbol| symbol.binding() != bald_elf_types::STB_LOCAL);
        named.map(|_| object.symbol_name(index))
    };
    let table =
        (0..object.elf.sections.len()).find(|&i| object.elf.sections[i].kind == bald_elf_types::SHT_LLVM_ADDRSIG);
    let Some(mut bytes) = table.and_then(|table| object.elf.bytes(table)) else {
        return Box::new((0..object.symbols.len()).filter_map(global));
    };
    let mut indices = Vec::new();
    while !bytes.is_empty() {
        let (mut value, mut shift) = (0usize, 0);
        while let [byte, rest @ ..] = bytes {
            bytes = rest;
            value |= usize::from(byte & 0x7f) << shift.min(56);
            shift += 7;
            if byte & 0x80 == 0 {
                break;
            }
        }
        indices.push(value);
    }
    Box::new(indices.into_iter().filter_map(global))
}

#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ObjectIndex(pub usize);

#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct LinkOrder(pub usize);

/// The global definitions that tell whose copy of a COMDAT group the image
/// has: the signature's, or where that names no symbol (`_ZN1AC5Ev` of a
/// constructor's two names), all the group's sections define. None for
/// another group, or one that defines nothing.
#[derive(Default)]
pub struct Told<'a>(pub Vec<(&'a [u8], usize, Symbol)>);

impl<'a> Told<'a> {
    /// What tells each group of `object`.
    pub fn of(object: &Object<'a>) -> Vec<Self> {
        let mut told: Vec<Self> = object.groups.iter().map(|_| Self::default()).collect();
        if told.is_empty() {
            return told;
        }
        for (i, symbol) in object.symbols.iter().enumerate() {
            let section = symbol.shndx as usize;
            if symbol.binding() == bald_elf_types::STB_LOCAL || !symbol.in_section() {
                continue;
            }
            let Some(group) = object.group_of.get(section).copied().flatten() else { continue };
            let (name, signature, names) = (object.symbol_name(i), object.groups[group].signature, &mut told[group].0);
            if !object.groups[group].comdat || names.first().is_some_and(|(first, ..)| *first == signature) {
                continue;
            }
            if name == signature {
                names.clear();
            }
            names.push((name, section, *symbol));
        }
        told
    }

    /// Whether `globals`, what an object had in the image, has any.
    pub fn held(&self, globals: &FxHashMap<Vec<u8>, entry::Pinned>) -> bool {
        self.0.iter().any(|(name, ..)| globals.contains_key(*name))
    }

    /// Whether an object the patch leaves alone holds the copy of `group`:
    /// its names tell, or, where it has none, what `beaten` found.
    pub fn goes(
        &self,
        (object, group): (&Object<'_>, usize),
        globals: &FxHashMap<Vec<u8>, entry::Pinned>,
        beaten: &Option<FxHashSet<Vec<u8>>>,
        elsewhere: impl Fn(&[u8]) -> Option<Symbol>,
    ) -> bool {
        let signature = object.groups[group].signature;
        let lost = || beaten.as_ref().is_some_and(|beaten| beaten.contains(signature));
        !self.held(globals) && (self.elsewhere(elsewhere).is_some() || self.0.is_empty() && lost())
    }

    /// Where the image has another's copy, as `elsewhere` gives the
    /// definitions it has of other objects: each name's, in the sections
    /// of one copy. (A constructor's `C2` name can be from a group of its
    /// own, whose signature is another.)
    pub fn elsewhere(&self, elsewhere: impl Fn(&[u8]) -> Option<Symbol>) -> Option<Symbol> {
        let (first, ..) = self.0.first()?;
        let first = elsewhere(first)?;
        let mut bases: Vec<(usize, u64)> = Vec::new();
        for &(name, section, symbol) in &self.0 {
            let base = elsewhere(name)?.value.wrapping_sub(symbol.value);
            match bases.iter().find(|(of, _)| *of == section) {
                Some(&(_, at)) if at != base => return None,
                Some(_) => {}
                None => bases.push((section, base)),
            }
        }
        Some(first)
    }
}

/// An object's place in the link, where it is known.
pub type Place<'p, T> = &'p dyn Fn(ObjectIndex) -> Option<T>;

/// Tells something of a COMDAT group of an object, by its index there.
pub type OfGroup<'p> = &'p dyn Fn(ObjectIndex, usize) -> bool;

/// Give each COMDAT group the `edited` objects have to the first of them and
/// of the owner `kept_groups` has for it. The order they are listed in is
/// not the link's: an archive member has no command-line place, and the full
/// link's order, as the cache records it, tells two copies apart then.
/// Keeping a copy without knowing it is the earliest would keep one a full
/// link drops. A group an object the patch leaves alone holds (`elsewhere`)
/// has none: every copy here is dropped, whatever their order. A copy that
/// is `behind` one of such an object, equal to the owner's, leaves the group
/// to the owner, though it comes before that.
pub fn first_copies<'o, 'a: 'o>(
    edited: impl Iterator<Item = (ObjectIndex, &'o Object<'a>)>,
    (elsewhere, behind): (OfGroup<'_>, OfGroup<'_>),
    (order, recorded): (Place<'_, LinkOrder>, Place<'_, u64>),
    kept_groups: &mut FxHashMap<&'a [u8], ObjectIndex>,
) -> Result<(), &'static str> {
    for (here, object) in edited {
        for (at, group) in object.groups.iter().enumerate().filter(|(_, group)| group.comdat) {
            if elsewhere(here, at) && !kept_groups.contains_key(group.signature) {
                continue;
            }
            let owner = kept_groups.entry(group.signature).or_insert(here);
            if *owner == here || behind(here, at) {
                continue;
            }
            let earlier = match order(here).zip(order(*owner)) {
                Some((here, there)) => here < there,
                None => {
                    let recorded = recorded(here).zip(recorded(*owner));
                    let (here, there) = recorded.ok_or("unknown order of competing COMDAT copies")?;
                    here < there
                }
            };
            if earlier {
                *owner = here;
            }
        }
    }
    Ok(())
}

/// Record the groups whose global definitions the image kept from this
/// input, and give each other COMDAT group to `candidate`.
pub fn record_groups<'a>(
    object: &Object<'a>,
    globals: &FxHashMap<Vec<u8>, entry::Pinned>,
    told: &[Told<'a>],
    k: ObjectIndex,
    kept_groups: &mut FxHashMap<&'a [u8], ObjectIndex>,
    mut candidate: impl FnMut(&[u8], &Told<'a>),
) {
    if object.groups.is_empty() {
        return;
    }
    let mut held = vec![false; object.groups.len()];
    for (i, symbol) in object.symbols.iter().enumerate() {
        if symbol.binding() == bald_elf_types::STB_LOCAL || !symbol.in_section() {
            continue;
        }
        if let Some(group) = object.group_of.get(symbol.shndx as usize).copied().flatten() {
            held[group] |= globals.contains_key(object.symbol_name(i));
        }
    }
    for ((group, told), held) in object.groups.iter().zip(told).zip(held).filter(|((group, _), _)| group.comdat) {
        if held {
            kept_groups.entry(group.signature).or_insert(k);
        } else {
            candidate(group.signature, told);
        }
    }
}

#[derive(PartialEq, Eq)]
pub enum Incumbent {
    Absent,
    WeakPin,
    OtherOwner,
}
impl Incumbent {
    pub fn of(pin: Option<&entry::Pinned>) -> Self {
        if pin.is_some_and(|pin| pin.weak) { Self::WeakPin } else { Self::OtherOwner }
    }
}

#[derive(Clone, Copy)]
enum Candidate {
    Weak(ObjectIndex),
    Strong(ObjectIndex),
}
impl Candidate {
    fn object(self) -> ObjectIndex {
        match self {
            Self::Weak(i) | Self::Strong(i) => i,
        }
    }
}
const _: () = assert!(size_of::<Candidate>() <= size_of::<(usize, bool)>());

/// Elect a replacement only where the old owner is absent. A live
/// incumbent still goes through the normal promotion and collision checks.
/// So does a copy of what an object the patch leaves alone defines
/// (`elsewhere`): it has to be what is there, whichever copy comes first.
/// (LLVM's headers give nearly every object one, and an archive's members
/// have no order.)
pub fn elect<'a: 'o, 'o>(
    objects: impl Iterator<Item = &'o Object<'a>>,
    defines: &[FxHashSet<&'o [u8]>],
    owner: &mut FxHashMap<&'o [u8], ObjectIndex>,
    elsewhere: &dyn Fn(&[u8]) -> bool,
    order: &dyn Fn(ObjectIndex) -> Option<LinkOrder>,
) -> Result<(), String> {
    let mut choices = FxHashMap::default();
    for (k, object) in objects.enumerate() {
        for (i, s) in object.symbols.iter().enumerate() {
            if !s.in_section() || s.binding() == bald_elf_types::STB_LOCAL {
                continue;
            }
            let name = object.symbol_name(i);
            if !defines[k].contains(name) || owner.get(name).is_some_and(|&o| defines[o.0].contains(name)) {
                continue;
            }
            let here = ObjectIndex(k);
            let candidate =
                if s.binding() == bald_elf_types::STB_WEAK { Candidate::Weak(here) } else { Candidate::Strong(here) };
            if !choices.contains_key(name) && elsewhere(name) {
                continue;
            }
            let prior = choices.entry(name).or_insert(candidate);
            if prior.object() == here {
                continue;
            }
            match (candidate, *prior) {
                (Candidate::Weak(a), Candidate::Weak(b)) => {
                    let (a, b) = order(a).zip(order(b)).ok_or("unknown order of competing weak copies")?;
                    if a < b {
                        *prior = candidate;
                    }
                }
                (Candidate::Strong(_), _) => *prior = candidate,
                (Candidate::Weak(_), Candidate::Strong(_)) => {}
            }
        }
    }
    owner.extend(choices.into_iter().map(|(name, c)| (name, c.object())));
    Ok(())
}

pub fn weak_candidates<'a: 'o, 'o>(
    objects: impl Iterator<Item = (&'o Object<'a>, &'o FxHashMap<Vec<u8>, entry::Pinned>)>,
) -> FxHashSet<Vec<u8>> {
    let mut names = FxHashSet::default();
    for (object, globals) in objects {
        for (i, s) in object.symbols.iter().enumerate() {
            if s.binding() == bald_elf_types::STB_WEAK
                && s.in_section()
                && object.group_of.get(s.shndx as usize) == Some(&None)
                && !globals.contains_key(object.symbol_name(i))
            {
                names.insert(object.symbol_name(i).to_vec());
            }
        }
    }
    names
}
