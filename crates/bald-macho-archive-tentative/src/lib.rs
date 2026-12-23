//! ld64's pass for names only tentatively defined (rdar://5894163).
use anyhow::Result;
use bald_macho_input as macho_input;
use bald_macho_load_types::ArchiveMember;
use rayon::prelude::*;
use rustc_hash::FxHashSet;

type Extract<'f, 'link> = dyn FnMut(&mut Vec<macho_input::MachoObject<'link>>, Vec<ArchiveMember<'link>>) -> Result<Vec<ArchiveMember<'link>>>
    + 'f;

/// Once undefined names are resolved, ld64 searches each archive once more
/// for every name still only a common: the archive's first member defining
/// it is loaded when that definition is data, not code or another common,
/// and overrides the common. What the member needs is then resolved again.
/// Returns the members still not loaded.
pub fn load_overrides<'link>(
    par: &bald_par::Par,
    objects: &mut Vec<macho_input::MachoObject<'link>>,
    mut remaining: Vec<ArchiveMember<'link>>,
    extract: &mut Extract<'_, 'link>,
) -> Result<Vec<ArchiveMember<'link>>> {
    loop {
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
            return Ok(remaining);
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
            return Ok(remaining);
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
            let archive =
                bald_input_file_name::archive_member(member.name()).map_or(member.name(), |(archive, _)| archive);
            let names: Vec<&[u8]> =
                offered.into_iter().filter(|name| wanted.contains(*name) && asked.insert((archive, name))).collect();
            if names.is_empty() {
                continue;
            }
            let parsed;
            let object = match member {
                ArchiveMember::Parsed(object) => object,
                ArchiveMember::Lazy { name, data, .. } => {
                    parsed =
                        macho_input::parse_bytes(name.clone(), data).map_err(bald_error_core::Error::into_anyhow)?;
                    &parsed
                }
            };
            let code = bald_macho_types::S_ATTR_PURE_INSTRUCTIONS | bald_macho_types::S_ATTR_SOME_INSTRUCTIONS;
            let data = |name: &[u8]| {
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
            };
            if names.iter().any(|name| data(name)) {
                for symbol in object.symbols.iter().filter(|symbol| symbol.is_ext() && symbol.is_defined_sect()) {
                    wanted.remove(object.sym_name(symbol));
                }
                chosen.push(index);
            }
        }
        if chosen.is_empty() {
            return Ok(remaining);
        }
        let mut members: Vec<_> = remaining.into_iter().map(Some).collect();
        for index in chosen {
            objects.push(members[index].take().unwrap().materialize()?);
        }
        remaining = members.into_iter().flatten().collect();
        remaining = extract(objects, remaining)?;
    }
}
