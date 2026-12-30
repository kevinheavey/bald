//! ld64's pass for names only tentatively defined (rdar://5894163).
use anyhow::Result;
use bald_macho_input as macho_input;
use bald_macho_load_types::ArchiveMember;
use line::Line;
use rayon::prelude::*;
use rustc_hash::FxHashSet;

mod follow;
pub mod line;

/// Loads the members at these places first, if inputs have no order, and what the objects need. Returns the others,
/// and the places of the loaded ones, unless inputs have an order.
type Extract<'f, 'link> = dyn FnMut(
        &mut Vec<macho_input::MachoObject<'link>>,
        Vec<ArchiveMember<'link>>,
        &[usize],
    ) -> Result<(Vec<ArchiveMember<'link>>, Vec<usize>)>
    + 'f;

/// The rounds that are all that real libraries need.
pub const ROUNDS: usize = 8;

/// Once undefined names are resolved, ld64 searches each archive once more
/// for every name still only a common: the archive's first member defining
/// it is loaded when that definition is data, not code or another common,
/// and overrides the common. What the member needs is then resolved again.
/// Returns the members still not loaded.
///
/// ld64.lld loads no such members. Apple's new linker places all files as on
/// the command line, so a link that loads one has that order.
///
/// `order` is the place of each input on the command line, if `extract` goes
/// by it. `wait` is the rounds, each a pass over the link, before the members
/// are indexed: [`ROUNDS`], but in tests.
pub fn load_overrides<'link>(
    par: &bald_par::Par,
    objects: &mut Vec<macho_input::MachoObject<'link>>,
    mut remaining: Vec<ArchiveMember<'link>>,
    (order, mut wait): (Option<&follow::Order>, usize),
    line: &mut Line,
    extract: &mut Extract<'_, 'link>,
) -> Result<Vec<ArchiveMember<'link>>> {
    // A few rounds are all that real libraries need. After that many, index
    // the members, to follow a long chain without a pass over the link for
    // each of its links.
    let mut rounds = 0;
    let mut extract = |objects: &mut Vec<_>, members, forced: &[usize], line: &mut Line| {
        let first = objects.len();
        let (remaining, places) = extract(objects, members, forced)?;
        line.note(first, places);
        Ok::<_, anyhow::Error>(remaining)
    };
    loop {
        if rounds == wait {
            rounds = 0;
            let chosen = follow::chain(objects, &remaining, order)?;
            if chosen.len() < wait {
                wait *= 2;
            }
            if !chosen.is_empty() {
                let first = objects.len();
                line.overridden = true;
                line.note(first, chosen.clone());
                remaining = load(objects, remaining, chosen)?;
                // Extraction kept the order of each round's objects.
                if order.is_some() {
                    objects[first..].iter_mut().for_each(|object| object.layout_order = 1);
                }
                remaining = extract(objects, remaining, &[], line)?;
            }
        }
        rounds += 1;
        // Commons are rare (C's -fcommon), so look for them first: without
        // any, no member is searched and no defined name is hashed.
        let commons: Vec<Vec<&[u8]>> = par
            .iter(objects.as_slice())
            .map(|object| {
                (object.symbols.iter())
                    .filter(|symbol| symbol.is_common())
                    .map(|symbol| object.sym_name(symbol))
                    .collect()
            })
            .collect();
        let commons: FxHashSet<&[u8]> = commons.into_iter().flatten().collect();
        if commons.is_empty() {
            break;
        }
        // Which commons each member defines, found in parallel; the ordered
        // pass below narrows them as members are chosen. A common no member
        // offers needs no check for a definition among the objects.
        let offered: Vec<Vec<&[u8]>> = par
            .iter(remaining.as_slice())
            .map(|member| member.defined_names().filter(|name| commons.contains(*name)).collect())
            .collect();
        let mut wanted: FxHashSet<&[u8]> = offered.iter().flatten().copied().collect();
        if wanted.is_empty() {
            break;
        }
        let defined: Vec<Vec<&[u8]>> = par
            .iter(objects.as_slice())
            .map(|object| {
                (object.symbols.iter())
                    .filter(|symbol| {
                        !symbol.is_stab() && symbol.is_ext() && (symbol.is_defined_sect() || symbol.is_absolute())
                    })
                    .map(|symbol| object.sym_name(symbol))
                    .filter(|name| wanted.contains(name))
                    .collect()
            })
            .collect();
        for name in defined.into_iter().flatten() {
            wanted.remove(name);
        }
        // Only an archive's first definer of a name is asked, as ld64's
        // table-of-contents lookup does.
        let mut asked: FxHashSet<(&str, &[u8])> = FxHashSet::default();
        let mut chosen = Vec::new();
        for ((index, member), offered) in remaining.iter().enumerate().zip(offered) {
            if offered.is_empty() {
                continue;
            }
            let archive = archive_of(member);
            let names: Vec<&[u8]> =
                offered.into_iter().filter(|name| wanted.contains(*name) && asked.insert((archive, name))).collect();
            if names.is_empty() {
                continue;
            }
            let object = read(member)?;
            if names.iter().any(|name| is_data(&object, name)) {
                for symbol in object.symbols.iter().filter(|symbol| symbol.is_ext() && symbol.is_defined_sect()) {
                    wanted.remove(object.sym_name(symbol));
                }
                chosen.push(index);
            }
        }
        if chosen.is_empty() {
            break;
        }
        line.overridden = true;
        remaining = if order.is_some() {
            let left = load(objects, remaining, chosen)?;
            extract(objects, left, &[], line)?
        } else {
            extract(objects, remaining, &chosen, line)?
        };
    }
    if order.is_none() {
        line.place(objects, remaining.len())?;
    }
    Ok(remaining)
}

/// Move the chosen members to the objects, in that order. Returns the others.
fn load<'link>(
    objects: &mut Vec<macho_input::MachoObject<'link>>,
    members: Vec<ArchiveMember<'link>>,
    chosen: Vec<usize>,
) -> Result<Vec<ArchiveMember<'link>>> {
    let mut members: Vec<_> = members.into_iter().map(Some).collect();
    for index in chosen {
        objects.push(members[index].take().unwrap().materialize()?);
    }
    Ok(members.into_iter().flatten().collect())
}

/// The archive that a member's name says it is from.
fn archive_of<'a>(member: &'a ArchiveMember<'_>) -> &'a str {
    bald_input_file_name::archive_member(member.name()).map_or(member.name(), |(archive, _)| archive)
}

enum Read<'m, 'link> {
    Kept(&'m macho_input::MachoObject<'link>),
    Parsed(Box<macho_input::MachoObject<'link>>),
}
impl<'link> std::ops::Deref for Read<'_, 'link> {
    type Target = macho_input::MachoObject<'link>;
    fn deref(&self) -> &Self::Target {
        match self {
            Self::Kept(object) => object,
            Self::Parsed(object) => object,
        }
    }
}
fn read<'m, 'link>(member: &'m ArchiveMember<'link>) -> Result<Read<'m, 'link>> {
    Ok(match member {
        ArchiveMember::Parsed(object) => Read::Kept(object),
        ArchiveMember::Lazy { name, data, .. } => Read::Parsed(Box::new(
            macho_input::parse_bytes(name.clone(), data).map_err(bald_error_core::Error::into_anyhow)?,
        )),
    })
}

/// Whether the object defines the name as data, which alone overrides a common.
fn is_data(object: &macho_input::MachoObject<'_>, name: &[u8]) -> bool {
    let code = bald_macho_types::S_ATTR_PURE_INSTRUCTIONS | bald_macho_types::S_ATTR_SOME_INSTRUCTIONS;
    object.symbols.iter().any(|symbol| {
        !symbol.is_stab()
            && symbol.is_ext()
            && symbol.is_defined_sect()
            && object.sym_name(symbol) == name
            && object
                .sections
                .get(usize::from(symbol.n_sect).wrapping_sub(1))
                .is_some_and(|section| section.flags & code == 0)
    })
}
