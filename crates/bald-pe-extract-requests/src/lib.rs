#![forbid(unsafe_code)]

//! What the objects of an lld-link extraction ask of libraries and members,
//! beside the walk of them (`bald_pe_extract_queue`).

use bald_coff::CoffObject;
use bald_coff_directive_option::DirectiveOption;
use bald_pe_archive_names::ArchiveNames;
use bald_pe_extract_types::{ArchiveSymbols, ParsedCoff};
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::Arc;

type Member = (usize, u64);

/// The `suspects` lld-link would report as duplicates (LLD #31950): the
/// member and a command-line object (`eager`) both define the name, not
/// both in COMDATs or both as the same number. link.exe, reading objects
/// first, leaves the member out.
/// `bitcode` gives the names of an object's bitcode and which of them it
/// defines, as its summary does not tell whether a definition is weak or
/// common and whether it is in a COMDAT: lld-link replaces a weak or common
/// one outside COMDATs.
pub fn duplicates<'o, 'a: 'o>(
    par: &bald_par::Par,
    suspects: impl Iterator<Item = (Member, usize)>,
    (objects, summaries): (&[ParsedCoff<'a>], &[Arc<ArchiveSymbols>]),
    member: impl Fn(Member) -> Option<&'o ParsedCoff<'a>>,
    names: &ArchiveNames<'_>,
    bitcode: impl Fn(&ParsedCoff<'a>, &mut BitcodeNames<'_>),
) -> Vec<(Member, usize)> {
    let suspects: Vec<_> = suspects.collect();
    if suspects.is_empty() {
        return Vec::new();
    }
    // The command line's objects that define each suspect name.
    let reasons: FxHashSet<usize> = suspects.iter().map(|&(_, reason)| reason).collect();
    let found: Vec<(usize, usize)> = (par.iter(summaries).enumerate())
        .flat_map_iter(|(at, symbols)| {
            let named = symbols.defined.iter().filter(|id| reasons.contains(id));
            named.map(move |&id| (id, at))
        })
        .collect();
    let mut definers: FxHashMap<usize, Vec<usize>> = FxHashMap::default();
    for (id, at) in found {
        definers.entry(id).or_default().push(at);
    }
    // One object can define thousands of the suspect names: read it once.
    let mut read: FxHashMap<*const CoffObject<'a>, FxHashMap<usize, Definition>> = FxHashMap::default();
    let mut definition = |object: &ParsedCoff<'a>, id: usize| {
        let read = read.entry(Arc::as_ptr(object)).or_insert_with(|| definitions(object, &reasons, names, &bitcode));
        read.get(&id).copied()
    };
    (suspects.into_iter())
        .filter(|&(loc, reason)| {
            let Some(member) = member(loc).and_then(|member| definition(member, reason)) else { return false };
            let definers = definers.get(&reason).into_iter().flatten();
            definers.filter_map(|&at| definition(&objects[at], reason)).any(|object| object.contradicts(member))
        })
        .collect()
}

/// Is told a name and, if it is defined, whether that gives way to another
/// definition (weak or common) and whether it is in a COMDAT.
pub type BitcodeNames<'f> = dyn FnMut(&[u8], Option<(bool, bool)>) + 'f;

/// How an object defines a name.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Definition {
    /// Only in a COMDAT.
    Comdat,
    /// An absolute symbol with this value.
    Number(u32),
    Plain,
}

impl Definition {
    fn contradicts(self, other: Self) -> bool {
        self != other || self == Self::Plain
    }
}

/// How `object` defines those of `wanted` that it does.
fn definitions<'a>(
    object: &ParsedCoff<'a>,
    wanted: &FxHashSet<usize>,
    names: &ArchiveNames<'_>,
    bitcode: impl Fn(&ParsedCoff<'a>, &mut BitcodeNames<'_>),
) -> FxHashMap<usize, Definition> {
    let mut found = FxHashMap::default();
    let wanted = |name: &[u8]| names.lookup(name).filter(|id| wanted.contains(id));
    let external = |symbol: &bald_coff_types::Symbol| {
        symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL && symbol.section_number != 0
    };
    for symbol in object.symbols.iter().filter(external) {
        if let Some(id) = wanted(object.symbol_name(&symbol)) {
            let section = usize::try_from(symbol.section_number - 1).ok().and_then(|at| object.sections.get(at));
            let comdat = section.is_some_and(|s| s.characteristics & bald_coff_types::IMAGE_SCN_LNK_COMDAT != 0);
            let definition = match symbol.section_number {
                bald_coff_types::IMAGE_SYM_ABSOLUTE => Definition::Number(symbol.value),
                _ if comdat => Definition::Comdat,
                _ => Definition::Plain,
            };
            let found = found.entry(id).or_insert(definition);
            *found = definition.max(*found);
        }
    }
    // The first of a name's entries in the bitcode counts.
    let mut told = FxHashSet::default();
    bitcode(object, &mut |name, definition| {
        let Some(id) = wanted(name).filter(|&id| told.insert(id)) else { return };
        match definition {
            Some((true, false)) => _ = found.remove(&id),
            Some((_, comdat)) => {
                _ = found.insert(id, if comdat { Definition::Comdat } else { Definition::Plain });
            }
            None => {}
        }
    });
    found
}

/// The libraries read, by lowercase file name: a member that names another
/// in a `/DEFAULTLIB` has a later round add it, as lld-link mode walks.
pub struct ReadLibraries(FxHashSet<Vec<u8>>);

impl ReadLibraries {
    pub fn new<'p>(paths: impl Iterator<Item = &'p std::path::Path>) -> Self {
        Self(
            paths
                .filter_map(|path| path.file_name())
                .map(|name| name.as_encoded_bytes().to_ascii_lowercase())
                .collect(),
        )
    }

    /// Whether `object` names a library not read.
    pub fn named_by(&self, object: &ParsedCoff<'_>) -> bool {
        (object.directive_values(DirectiveOption::DefaultLib)).any(|name| !self.0.contains(&library_file_name(name)))
    }
}

/// The libraries `object` queues, with the `deferred` ones its directives
/// request in their order among its `own` (each a slot and the lowercase
/// path `spell` resolves a name to, as lld-link compares them), and the
/// deferred ones it suppresses: a request after its own suppression of the
/// library reads nothing.
pub fn deferred_directives(
    object: &ParsedCoff<'_>,
    own: &[(usize, Vec<u8>)],
    deferred: &[(usize, Vec<u8>)],
    spell: impl Fn(&[u8]) -> Vec<u8>,
) -> (Vec<usize>, Vec<usize>) {
    let (mut requested, mut suppressed) = (Vec::new(), Vec::new());
    if deferred.is_empty() {
        return (own.iter().map(|&(slot, _)| slot).collect(), suppressed);
    }
    for (option, value) in object.directives() {
        let request = DirectiveOption::DefaultLib.is(option);
        if !request && !DirectiveOption::NoDefaultLib.is(option) && !DirectiveOption::DisallowLib.is(option) {
            continue;
        }
        let Some(name) = value.filter(|name| !name.is_empty()) else { continue };
        let path = spell(name);
        let find = |list: &[(usize, Vec<u8>)]| list.iter().find(|(_, spelled)| *spelled == path).map(|&(slot, _)| slot);
        if let Some(slot) = find(deferred) {
            if !request {
                suppressed.push(slot);
            } else if !suppressed.contains(&slot) && !requested.contains(&slot) {
                requested.push(slot);
            }
        } else if let Some(slot) = find(own).filter(|slot| request && !requested.contains(slot)) {
            requested.push(slot);
        }
    }
    for &(slot, _) in own {
        if !requested.contains(&slot) {
            requested.push(slot);
        }
    }
    (requested, suppressed)
}

/// A `/DEFAULTLIB` name as the file it names, lowercase: its last path
/// component, with `.lib` added where it has no extension.
fn library_file_name(name: &[u8]) -> Vec<u8> {
    let name = name.trim_ascii();
    let name = name.strip_prefix(b"\"").and_then(|name| name.strip_suffix(b"\"")).unwrap_or(name);
    let file = name.rsplit(|&byte| byte == b'/' || byte == b'\\').next().unwrap_or(name);
    let mut file = file.to_ascii_lowercase();
    if !file.contains(&b'.') {
        file.extend_from_slice(b".lib");
    }
    file
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_binary_read::endian::{ByteOrder as _, Le};

    /// An object with an ordinary and a COMDAT section, and an external in
    /// each place of `externals`: undefined, ordinary, COMDAT.
    fn object(externals: &[(usize, i16)]) -> Vec<u8> {
        let mut bytes = vec![0u8; 100 + 18 * externals.len() + 4];
        Le::put_at::<u16>(&mut bytes, 0, bald_coff_types::IMAGE_FILE_MACHINE_AMD64);
        Le::put_at::<u16>(&mut bytes, 2, 2);
        Le::put_at::<u32>(&mut bytes, 8, 100);
        Le::put_at::<u32>(&mut bytes, 12, externals.len() as u32);
        Le::put_at::<u32>(&mut bytes, 60 + 36, bald_coff_types::IMAGE_SCN_LNK_COMDAT);
        for (at, &(name, section)) in externals.iter().enumerate() {
            let at = 100 + 18 * at;
            bytes[at..at + 8].copy_from_slice(format!("n{name:07}").as_bytes());
            Le::put_at(&mut bytes, at + 12, section);
            bytes[at + 16] = bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL;
        }
        let end = bytes.len() - 4;
        Le::put_at::<u32>(&mut bytes, end, 4);
        bytes
    }

    type Bitcode = Vec<(usize, Option<(bool, bool)>)>;

    /// `duplicates` of each member of `objects` past `eager` with each name.
    fn found(
        inputs: &[(Vec<(usize, i16)>, Bitcode)],
        eager: usize,
        suspects: &[(usize, usize)],
        names: usize,
    ) -> Vec<(usize, usize)> {
        let bytes: Vec<Vec<u8>> = inputs.iter().map(|(externals, _)| object(externals)).collect();
        let parse = |bytes| Arc::new(CoffObject::parse("a.obj", bytes).unwrap());
        let objects: Vec<ParsedCoff<'_>> = bytes.iter().map(|bytes| parse(bytes)).collect();
        let spelling = |name: usize| format!("n{name:07}").into_bytes();
        let mut table = ArchiveNames::default();
        assert!((0..names).all(|name| table.intern(&spelling(name)) == name));
        let summary = |(externals, _): &(Vec<(usize, i16)>, Bitcode)| {
            let defined = externals.iter().filter(|(_, section)| *section != 0).map(|&(name, _)| name).collect();
            Arc::new(ArchiveSymbols { defined, ..Default::default() })
        };
        let summaries: Vec<_> = inputs[..eager].iter().map(summary).collect();
        let bitcode = |object: &ParsedCoff<'_>, tell: &mut BitcodeNames<'_>| {
            let at = objects.iter().position(|other| Arc::ptr_eq(object, other)).unwrap();
            inputs[at].1.iter().for_each(|&(name, definition)| tell(&spelling(name), definition));
        };
        let suspects = suspects.iter().map(|&(member, name)| ((member, 0), name));
        let eager = (&objects[..eager], &summaries[..]);
        let member = |(at, _): Member| objects.get(at);
        let found = bald_test_support_par::par(|par| duplicates(par, suspects, eager, member, &table, bitcode));
        found.into_iter().map(|((member, _), name)| (member, name)).collect()
    }

    #[test]
    fn duplicates_are_those_that_asking_for_one_name_at_a_time_finds() {
        let mut state = 1u32;
        let mut random = |below: usize| {
            state = state.wrapping_mul(0x41c6_4e6d).wrapping_add(0x3039);
            (state >> 16) as usize % below
        };
        let names = 6;
        let mut any = 0;
        for _ in 0..300 {
            let inputs: Vec<(Vec<(usize, i16)>, Bitcode)> = (0..6)
                .map(|_| {
                    let externals = (0..random(8)).map(|_| (random(names), random(4) as i16 - 1)).collect();
                    let kinds =
                        [None, Some((true, false)), Some((false, false)), Some((false, true)), Some((true, true))];
                    let bitcode = if random(3) == 0 { random(6) } else { 0 };
                    (externals, (0..bitcode).map(|_| (random(names), kinds[random(5)])).collect())
                })
                .collect();
            let suspects: Vec<(usize, usize)> = (0..12).map(|_| (random(7), random(names))).collect();
            // 0 in a COMDAT, 1 a number, which is always 0 here, and 2 otherwise.
            let kind = |at: usize, name: usize| {
                let (externals, bitcode): &(_, Bitcode) = inputs.get(at)?;
                match bitcode.iter().find(|told| told.0 == name).and_then(|told| told.1) {
                    Some((true, false)) => None,
                    Some((_, comdat)) => Some(if comdat { 0 } else { 2 }),
                    None => externals
                        .iter()
                        .filter(|&&(other, section)| other == name && section != 0)
                        .map(|&(_, section)| match section {
                            2 => 0,
                            -1 => 1,
                            _ => 2,
                        })
                        .max(),
                }
            };
            let defines = |at: usize, name| inputs[at].0.iter().any(|&(other, section)| other == name && section != 0);
            let mut one_by_one = suspects.clone();
            one_by_one.retain(|&(member, name)| {
                let Some(member) = kind(member, name) else { return false };
                let eager = (0..3).filter(|&at| defines(at, name)).filter_map(|at| kind(at, name));
                eager.into_iter().any(|eager| eager != member || member == 2)
            });
            any += one_by_one.len();
            assert_eq!(found(&inputs, 3, &suspects, names), one_by_one);
        }
        assert!(any > 100);
    }

    #[test]
    fn an_object_that_defines_many_suspects_is_read_once() {
        let count = 60_000;
        let copies: Vec<(usize, i16)> = (0..count).map(|name| (name, 2)).collect();
        let suspects: Vec<(usize, usize)> = (0..count).map(|name| (1, name)).collect();
        let inputs = [(copies.clone(), Vec::new()), (copies, Vec::new())];
        assert!(found(&inputs, 1, &suspects, count).is_empty());
    }
}
