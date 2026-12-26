//! A chain of overrides, in which each member that overrides a common has a
//! common that another member overrides, followed through an index.
use crate::{archive_of, is_data, read};
use anyhow::Result;
use bald_macho_input::MachoObject;
use bald_macho_load_types::{ArchiveMember, macho_archive_symbols};
use rustc_hash::FxHashMap;

/// An input's place on the command line, by the address of its bytes.
pub type Order = FxHashMap<usize, (usize, usize)>;

/// A name that a member still not loaded defines.
#[derive(Default)]
struct Name {
    providers: Vec<Provider>,
    /// Whether an object has it as a common.
    common: bool,
    /// Whether an object defines it otherwise, so that no common needs it.
    overridden: bool,
    /// Whether an object defines it in any way, for undefined references.
    defined: bool,
}
/// The members of one archive that define a name, the first one last.
struct Provider {
    archive: usize,
    members: Vec<usize>,
    /// Whether the first member was asked, and is not data.
    asked: bool,
}

fn note(names: &mut FxHashMap<&[u8], Name>, object: &MachoObject<'_>) {
    for symbol in &object.symbols {
        let overrides = !symbol.is_stab() && symbol.is_ext() && (symbol.is_defined_sect() || symbol.is_absolute());
        if (overrides || symbol.is_common())
            && let Some(name) = names.get_mut(object.sym_name(symbol))
        {
            name.common |= symbol.is_common();
            name.overridden |= overrides;
        }
    }
    for name in macho_archive_symbols(object).defined {
        if let Some(name) = names.get_mut(name.bytes()) {
            name.defined = true;
        }
    }
}

/// The members that the next rounds of overrides load, in that order, up to
/// a round after which extraction could load a member too. The objects and
/// members must be as extraction left them.
pub fn chain(
    objects: &[MachoObject<'_>],
    remaining: &[ArchiveMember<'_>],
    order: Option<&Order>,
) -> Result<Vec<usize>> {
    let mut names = FxHashMap::<&[u8], Name>::default();
    let mut archives = FxHashMap::default();
    for (index, member) in remaining.iter().enumerate().rev() {
        let next = archives.len();
        let archive = *archives.entry(archive_of(member)).or_insert(next);
        for name in member.defined_names() {
            let providers = &mut names.entry(name).or_default().providers;
            match providers.iter_mut().rev().find(|provider| provider.archive == archive) {
                Some(provider) => provider.members.push(index),
                None => providers.push(Provider { archive, members: vec![index], asked: false }),
            }
        }
    }
    // The dispatcher also stands for references to selector stubs.
    if names.contains_key(&b"_objc_msgSend"[..]) {
        return Ok(Vec::new());
    }
    for object in objects {
        note(&mut names, object);
    }
    let mut loaded = Vec::new();
    let mut taken = vec![false; remaining.len()];
    // The names that can have a member to ask that no round has asked yet.
    let mut active: Vec<&[u8]> = names.keys().copied().collect();
    loop {
        let mut asks = Vec::new();
        for name in active.drain(..) {
            let known = names.get_mut(name).unwrap();
            if !known.common || known.overridden {
                continue;
            }
            for provider in &mut known.providers {
                while provider.members.pop_if(|member| taken[*member]).is_some() {
                    provider.asked = false;
                }
                if let Some(&member) = provider.members.last()
                    && !std::mem::replace(&mut provider.asked, true)
                {
                    asks.push((member, name));
                }
            }
        }
        asks.sort_unstable();
        let mut chosen = Vec::new();
        for asks in asks.chunk_by(|a, b| a.0 == b.0) {
            let wanted: Vec<_> = asks.iter().filter(|(_, name)| !names[name].overridden).collect();
            if wanted.is_empty() {
                continue;
            }
            let object = read(&remaining[asks[0].0])?;
            if !wanted.iter().any(|(_, name)| is_data(&object, name)) {
                continue;
            }
            for symbol in object.symbols.iter().filter(|symbol| symbol.is_ext() && symbol.is_defined_sect()) {
                if let Some(name) = names.get_mut(object.sym_name(symbol)) {
                    name.overridden = true;
                }
            }
            chosen.push((asks[0].0, object));
        }
        // With no member left, extraction places the objects differently.
        if chosen.is_empty() || loaded.len() + chosen.len() == remaining.len() {
            return Ok(loaded);
        }
        for (member, _) in &chosen {
            taken[*member] = true;
        }
        let wants_member = |object: &MachoObject<'_>| {
            macho_archive_symbols(object).undefined.iter().any(|name| {
                names.get(name.bytes()).is_some_and(|name| {
                    !name.defined && name.providers.iter().any(|p| p.members.iter().any(|&member| !taken[member]))
                })
            })
        };
        if chosen.iter().any(|(_, object)| wants_member(object)) {
            return Ok(loaded);
        }
        for (member, object) in &chosen {
            note(&mut names, object);
            active.extend(remaining[*member].defined_names());
        }
        // Extraction reads the new objects by their places.
        if let Some(order) = order {
            chosen.sort_by_key(|(member, _)| {
                let address = remaining[*member].data().as_ptr() as usize;
                order.get(&address).copied().unwrap_or((usize::MAX, *member))
            });
        }
        loaded.extend(chosen.into_iter().map(|(member, _)| member));
    }
}
