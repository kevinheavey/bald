use bald_binary_read::endian::{ByteOrder, Le};
use bald_macho_atoms::{Folds, number_size};
use bald_macho_ids::AtomId;
use bald_macho_input::{MachoObject, MachoSection};
use bald_macho_section_name::SectionName;
use rustc_hash::FxHashMap;
use std::collections::hash_map::Entry;

/// Identical C string fragments collapse within their output section.
///
/// `split_atoms` cuts at NUL boundaries. A symbol inside a string still
/// denotes a byte of that whole fragment, rather than a separate suffix.
/// Folding is independent of code ICF: S_CSTRING_LITERALS permits sharing.
pub fn fold_literals(par: &bald_par::Par, objects: &[MachoObject<'_>]) -> Folds {
    fold_impl(par, objects, true, std::convert::identity, None, false)
}

/// Output literal namespace used by ld64's default and explicit separate mode.
pub fn literal_names<'a>(segment: &'a str, section: &'a str, separate: bool) -> (&'a str, &'a str) {
    if !separate && section != "__objc_methname" { ("__TEXT", "__cstring") } else { (segment, section) }
}

/// The section names an atom is keyed under. The full link records its input's
/// own names; a patch has already renamed its atoms' as the output's are, so
/// both name merged string literals and `__DATA_CONST` alike.
pub fn key_names(section: &MachoSection) -> (&str, &str) {
    let (segment, name) = (section.segname.as_str(), section.sectname.as_str());
    if section.sect_type() == 0x2 {
        return literal_names(segment, name, false);
    }
    (if segment == "__DATA_CONST" { "__DATA" } else { segment }, name)
}

/// Adds to an unnamed atom's `key` what its relocations refer to. The bytes of
/// a vtable or a table of pointers are mostly zeros, and only these tell it from
/// another: taken for a live one, a dead vtable would keep all its methods.
pub fn name_targets(object: &MachoObject<'_>, section: &MachoSection, key: &mut Vec<u8>) {
    // Pruning an `__eh_frame` may respell its relocations.
    if section.sectname == "__eh_frame" {
        return;
    }
    for (index, reloc) in section.relocs.iter().enumerate() {
        key.extend(reloc.r_address.to_le_bytes());
        key.extend([reloc.r_type(), reloc.length(), u8::from(reloc.pcrel()), u8::from(reloc.is_extern())]);
        key.extend(section.reloc_value(index).to_le_bytes());
        // Section ordinals and the compiler's temporary names change with any
        // edit, so those targets stay unnamed.
        let target = reloc.is_extern().then(|| object.symbols.get(reloc.symbolnum() as usize)).flatten();
        let name = target.map_or(&b""[..], |symbol| object.sym_name(symbol));
        if !(name.starts_with(b"l") || name.starts_with(b"L")) {
            key.extend(name);
        }
        key.push(0);
    }
}

/// Explicit input renames also change the namespace used for sharing literals.
///
/// With `candidates`, per object, only those atoms may fold: the others
/// are known to have bytes no other atom has.
///
/// With `numbers`, 4, 8 and 16-byte literals fold too, as in ld64. One a
/// symbol names keeps its place, and one with a relocation is no number.
pub fn fold_literals_routed<'a>(
    par: &bald_par::Par,
    objects: &'a [MachoObject<'_>],
    separate: bool,
    routing: &'a bald_macho_section_renames::Routing<'_>,
    candidates: Option<&[Vec<u32>]>,
    numbers: bool,
) -> Folds {
    if routing.active() {
        fold_impl(par, objects, separate, |(segment, section)| routing.input(segment, section), candidates, numbers)
    } else {
        fold_impl(par, objects, separate, std::convert::identity, candidates, numbers)
    }
}

fn fold_impl<'a>(
    par: &bald_par::Par,
    objects: &'a [MachoObject<'_>],
    separate: bool,
    route: impl Fn((&'a str, &'a str)) -> (&'a str, &'a str) + Copy + Send + Sync,
    candidates: Option<&[Vec<u32>]>,
    numbers: bool,
) -> Folds {
    use rayon::prelude::*;
    use std::hash::{Hash as _, Hasher as _};
    let namespace = move |section: &'a MachoSection| {
        let names = (section.segname.as_str(), section.sectname.as_str());
        route(if section.sect_type() == 0x2 { literal_names(names.0, names.1, separate) } else { names })
    };
    // Each literal atom by the hash of its output namespace and bytes, in
    // parallel. Sorted by hash then position, each group of equal bytes
    // keeps its first atom, which a serial pass in object order would.
    let mut keyed: Vec<(u64, u32, u32)> = (par.iter(objects).enumerate())
        .flat_map_iter(|(oi, obj)| {
            let all = candidates.is_none().then_some(0..obj.sections.len() as u32).into_iter().flatten();
            let some = candidates.and_then(|candidates| candidates.get(oi)).into_iter().flatten().copied();
            let named = if numbers { named_numbers(obj) } else { Vec::new() };
            (all.chain(some).map(|si| (si as usize, &obj.sections[si as usize])))
                .filter(move |&(si, section)| {
                    section.sect_type() == 0x2 && section.size != 0
                        || numbers && is_number(section) && named.binary_search(&si).is_err()
                })
                .map(move |(si, section)| {
                    let mut hasher = rustc_hash::FxHasher::default();
                    namespace(section).hash(&mut hasher);
                    bytes(obj, section).hash(&mut hasher);
                    (hasher.finish(), oi as u32, si as u32)
                })
        })
        .collect();
    par.sort_unstable(&mut keyed);
    let atom = |(_, oi, si): (u64, u32, u32)| AtomId::from_indices_unchecked(oi as usize, si as usize);
    let content = |(_, oi, si): (u64, u32, u32)| {
        let obj = &objects[oi as usize];
        let section = &obj.sections[si as usize];
        (namespace(section), bytes(obj, section))
    };
    let groups: Vec<&[(u64, u32, u32)]> = keyed.chunk_by(|a, b| a.0 == b.0).filter(|group| group.len() > 1).collect();
    let pairs: Vec<(AtomId, AtomId)> = (par.iter(&groups))
        .flat_map_iter(|&group| duplicates(group, content).map(|(key, other)| (atom(key), atom(other))))
        .collect();
    let mut folds = Folds::of_objects(par, objects.iter().map(|object| object.sections.len()));
    folds.extend_unique(par, &pairs);
    // Comparing two names of fixed width is one step.
    const CFSTRING: SectionName = SectionName::literal("__cfstring");
    if par.iter(objects).any(|object| object.sections.iter().any(|section| section.sectname == CFSTRING)) {
        fold_cfstrings(objects, &mut folds);
    }
    folds
}

/// Whether an atom is one number, and nothing else.
fn is_number(section: &MachoSection) -> bool {
    number_size(section.sect_type()) == Some(section.size) && section.relocs.is_empty()
}

/// The numbers of `object`, in order, that a symbol other than an assembler
/// label names.
fn named_numbers(object: &MachoObject<'_>) -> Vec<usize> {
    if !object.sections.iter().any(is_number) {
        return Vec::new();
    }
    let mut named: Vec<usize> = (object.symbols.iter().zip(&object.sym_sect))
        .filter(|(symbol, _)| symbol.is_defined_sect() && !symbol.is_stab())
        .map(|(symbol, section)| (symbol, section.index()))
        .filter(|&(symbol, section)| {
            object.sections.get(section).is_some_and(is_number)
                && (symbol.is_ext() || !matches!(object.name_start(symbol), b'l' | b'L'))
        })
        .map(|(_, section)| section)
        .collect();
    named.sort_unstable();
    named
}

// Most hash groups have just one distinct literal. Stream the folds directly
// and allocate extra representatives only on a real hash collision.
fn duplicates<T: Copy, K: PartialEq>(group: &[T], content: impl Fn(T) -> K) -> impl Iterator<Item = (T, T)> {
    let first = group[0];
    let value = content(first);
    let mut others = Vec::new();
    group[1..].iter().filter_map(move |&key| {
        let current = content(key);
        if current == value {
            return Some((key, first));
        }
        if let Some(&(_, other)) = others.iter().find(|(seen, _)| *seen == current) {
            return Some((key, other));
        }
        others.push((current, key));
        None
    })
}

#[test]
fn hash_collisions_keep_the_first_atom_per_namespace_and_string() {
    let literals = [("a", "x"), ("b", "x"), ("a", "y"), ("a", "x"), ("a", "y"), ("b", "x")];
    let pairs = duplicates(&[0, 1, 2, 3, 4, 5], |i| literals[i]);
    assert_eq!(pairs.collect::<Vec<_>>(), [(3, 0), (4, 2), (5, 1)]);
}

fn bytes<'a>(object: &'a MachoObject<'_>, section: &MachoSection) -> &'a [u8] {
    &object.data[section.offset as usize..section.offset as usize + section.size as usize]
}

#[derive(Hash, Eq, PartialEq)]
enum Target<'a> {
    Name(&'a [u8], u64),
    Atom(AtomId, u64),
}

/// Constant CFString descriptors are unique by class, flags, contents and
/// length. Canonical C-string targets have already folded before this pass.
fn fold_cfstrings(objects: &[MachoObject<'_>], folds: &mut Folds) {
    let mut seen = FxHashMap::default();
    for (oi, object) in objects.iter().enumerate() {
        for (si, section) in
            object.sections.iter().enumerate().filter(|(_, s)| s.sectname == "__cfstring" && s.size == 32)
        {
            let mut bytes = object.section_bytes(section).to_vec();
            let mut targets = Vec::new();
            let mut valid = true;
            for r in &section.relocs {
                let field = r.r_address as usize;
                if r.r_type() != 0 || r.field_width() != 8 || r.pcrel() || !matches!(field, 0 | 16) {
                    valid = false;
                    break;
                }
                let addend = Le::get_at::<u64>(&bytes, field);
                let target = if r.is_extern() {
                    let symbol = &object.symbols[r.symbolnum() as usize];
                    if symbol.is_defined_sect() && !symbol.is_ext() {
                        let atom_index = object.sym_sect[r.symbolnum() as usize].index();
                        let atom = AtomId::from_indices_unchecked(oi, atom_index);
                        Target::Atom(
                            folds.get(&atom).copied().unwrap_or(atom),
                            symbol.n_value.wrapping_add(addend).wrapping_sub(object.sections[atom_index].addr),
                        )
                    } else {
                        Target::Name(object.sym_name(symbol), addend)
                    }
                } else {
                    let Some(id) = bald_macho_ids::InputSectionId::from_macho_ordinal(r.symbolnum()) else {
                        valid = false;
                        break;
                    };
                    let atom = AtomId::from_indices_unchecked(oi, id.index());
                    Target::Atom(
                        folds.get(&atom).copied().unwrap_or(atom),
                        addend.wrapping_sub(object.sections[id.index()].addr),
                    )
                };
                bytes[field..field + 8].fill(0);
                targets.push((field, target));
            }
            if !valid {
                continue;
            }
            targets.sort_unstable_by_key(|(field, _)| *field);
            let atom = AtomId::from_indices_unchecked(oi, si);
            match seen.entry((bytes, targets)) {
                Entry::Occupied(entry) => {
                    folds.insert(atom, *entry.get());
                }
                Entry::Vacant(entry) => {
                    entry.insert(atom);
                }
            }
        }
    }
}
