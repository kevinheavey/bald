//! What debug information says of the functions a patch moves.
//!
//! Clang describes a function given as a template's argument, or held in a
//! variable the optimizer removed, by its address, in `.debug_info` or, by
//! an index, in `.debug_addr`. (GCC does so only for functions of the same
//! unit.) A full link writes there where the function is, not a jump to it.
//!
//! The cache keeps no relocations of debug sections, but which objects
//! name the function, and where the image has their sections: one with such
//! a field holds the eight bytes of the address the last link wrote. Only
//! an object that does is read, for the relocations that tell the field
//! from what looks like it. A field not found so keeps the address the full
//! link wrote, now the jump's: debug information is no reason to link in full.
use bald_elf_replace::Patched;
use bald_elf_replace_arch::Machine;
use bald_elf_replace_elf::{Elf, span};
use bald_elf_replace_inputs::{Moved, MovedFunction, Namer, Shelf};
use bald_elf_replace_object::Object;
use bald_elf_replace_old::stable;
use bald_elf_replace_records::Records;
use bald_elf_replace_state::Region;
use bald_elf_types::{SHF_ALLOC, SHF_COMPRESSED, SHT_NOBITS, STB_LOCAL};
use memchr::memmem::Finder;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

mod units;

/// The sections with such fields.
const NAMES: [&[u8]; 5] = [b".debug_info", b".debug_addr", b".debug_loc", b".debug_loclists", b".debug_types"];

/// The size of an address.
const WIDTH: usize = 8;

/// How much of a section is searched at once.
const PIECE: usize = 1 << 20;

/// An output debug section: its name, its bytes, where the full link had
/// it in the file, and its size there.
struct Output<'i> {
    name: &'static [u8],
    bytes: &'i [u8],
    origin: u64,
    origin_size: u64,
}

fn outputs<'i>(elf: &Elf<'i>, regions: &[Region]) -> Vec<Output<'i>> {
    let output = |name: &'static [u8]| {
        let section = elf.sections[elf.find(name)?];
        if section.flags & (SHF_ALLOC | SHF_COMPRESSED) != 0 || section.kind == SHT_NOBITS {
            return None;
        }
        let bytes = section.bytes(elf.data)?;
        // (A region this patch adds is of a section that did not move.)
        let region = regions.iter().find(|region| region.name == name);
        let (origin, origin_size) =
            region.map_or((section.offset, section.size), |region| (region.origin, region.origin_size));
        Some(Output { name, bytes, origin, origin_size })
    };
    NAMES.into_iter().filter_map(output).collect()
}

/// Which of the input's sections one is.
#[derive(Clone, Copy)]
enum Which {
    Index(usize),
    /// Of those of its name, by their order.
    Nth(usize),
}

/// One input's section: the output's index, and where it is there.
#[derive(Clone, Copy)]
struct Part {
    output: usize,
    which: Which,
    at: usize,
    size: usize,
}

/// An object the patch leaves alone that names functions it moves.
struct User<'n> {
    key: String,
    /// Whether an earlier patch placed it.
    again: bool,
    parts: Vec<Part>,
    /// The functions' old addresses, and whether it defines each itself.
    held: Vec<(&'n Finder<'n>, bool)>,
}

fn users<'n>(
    par: &bald_par::Par,
    outputs: &[Output<'_>],
    shelf: &Shelf<'_, '_, '_>,
    moved: &Moved,
    patched: &Patched,
    finders: &'n [Finder<'n>],
) -> Vec<User<'n>> {
    // What a patch laid out again is where its record says.
    let state: FxHashMap<&str, bool> =
        patched.state.objects.iter().map(|object| (object.key.as_str(), object.present.is_some())).collect();
    let gone: FxHashSet<&str> =
        shelf.others.changes.churn.iter().flat_map(|churn| churn.removed.iter().map(String::as_str)).collect();
    let first = outputs.iter().map(|output| output.origin).min().unwrap_or(u64::MAX);
    let mut users: Vec<User<'n>> = (par.iter(&moved.namers))
        .filter_map(|Namer { key, functions }| {
            let entry = shelf.loaded.index.get(key.as_slice())?;
            let held = functions.iter().map(|&(index, own)| (&finders[index], own)).collect();
            let key = std::str::from_utf8(key).ok()?;
            let stable = stable(key);
            if gone.contains(key) || state.get(stable.as_str()).is_some_and(|present| !present) {
                return None;
            }
            let part = |(section, offset, size): (usize, u64, u64)| {
                // (An object may have thousands of others.)
                if offset < first {
                    return None;
                }
                let within = |output: &Output<'_>| {
                    offset.checked_sub(output.origin).is_some_and(|at| at < output.origin_size && size >= WIDTH as u64)
                };
                let output = outputs.iter().position(within)?;
                let (at, size) = (usize::try_from(offset - outputs[output].origin).ok()?, usize::try_from(size).ok()?);
                Some(Part { output, which: Which::Index(section), at, size })
            };
            let parts: Vec<Part> = Records::read(entry.patch())?.jobs().filter_map(part).collect();
            (!parts.is_empty()).then_some(User { key: stable, again: false, parts, held })
        })
        .collect();
    let names: FxHashMap<&[u8], usize> =
        moved.functions.iter().enumerate().map(|(i, m)| (m.name.as_slice(), i)).collect();
    for object in &patched.state.objects {
        let own = object.names.iter().map(|name| &name.name).chain(&object.spare).map(|name| (name, true));
        let uses = object.undefined.iter().map(|name| (name, false)).chain(own);
        let held: Vec<_> = uses.filter_map(|(name, own)| Some((&finders[*names.get(name.as_slice())?], own))).collect();
        if held.is_empty() {
            continue;
        }
        let mut seen = [0; NAMES.len()];
        let mut parts = Vec::new();
        for (name, at, size) in &object.debug {
            let Some(output) = outputs.iter().position(|output| output.name == name.as_slice()) else { continue };
            // (What the full link placed is above, and what this patch
            // does is beyond the section.)
            if *at < outputs[output].origin_size {
                continue;
            }
            let nth = seen[output];
            seen[output] += 1;
            if let (Ok(at), Ok(size)) = (usize::try_from(*at), usize::try_from(*size)) {
                parts.push(Part { output, which: Which::Nth(nth), at, size });
            }
        }
        if !parts.is_empty() {
            users.push(User { key: object.key.clone(), again: true, parts, held });
        }
    }
    users
}

/// Which parts of which users hold an old address.
fn holding(
    par: &bald_par::Par,
    elf: &Elf<'_>,
    outputs: &[Output<'_>],
    users: &[User<'_>],
) -> FxHashMap<usize, Vec<Part>> {
    let bytes = |part: &Part| -> &[u8] {
        let bytes = part.at.checked_add(part.size).and_then(|end| outputs[part.output].bytes.get(part.at..end));
        bytes.unwrap_or_default()
    };
    // What the objects' compilers write leaves little to search.
    let tables = units::Tables::of(elf);
    let addresses = |user: &User<'_>| {
        // (Units of templates or types have sections of their own.)
        let mut infos = user.parts.iter().filter(|part| outputs[part.output].name == b".debug_info");
        let first = infos.next().map(|part| tables.addresses(bytes(part)));
        first
            .filter(|&first| infos.all(|part| tables.addresses(bytes(part)) == first))
            .unwrap_or(units::Addresses::Anywhere)
    };
    let addresses: Vec<units::Addresses> = par.iter(users).map(addresses).collect();
    let mut pieces: Vec<(usize, usize, &[u8])> = Vec::new();
    for (u, user) in users.iter().enumerate() {
        if addresses[u] == units::Addresses::OfItsOwn && !user.held.iter().any(|&(_, own)| own) {
            continue;
        }
        for (p, part) in user.parts.iter().enumerate() {
            if addresses[u] == units::Addresses::Apart && outputs[part.output].name != b".debug_addr" {
                continue;
            }
            let bytes = bytes(part);
            let starts = (0..bytes.len()).step_by(PIECE);
            pieces.extend(starts.map(|at| (u, p, &bytes[at..bytes.len().min(at + PIECE + WIDTH - 1)])));
        }
    }
    let holds = |&(u, _, bytes): &(usize, usize, &[u8])| users[u].held.iter().any(|(old, _)| old.find(bytes).is_some());
    let mut found: Vec<(usize, usize)> = par.into_iter(pieces).filter(holds).map(|(u, p, _)| (u, p)).collect();
    found.sort_unstable();
    found.dedup();
    let mut holding: FxHashMap<usize, Vec<Part>> = FxHashMap::default();
    for (u, p) in found {
        holding.entry(u).or_default().push(users[u].parts[p]);
    }
    holding
}

/// The input's section `part` is of.
fn section(object: &Object<'_>, name: &[u8], which: Which) -> Option<usize> {
    let copied = |&i: &usize| {
        let section = object.elf.sections[i];
        object.section_name(i) == name
            && section.size != 0
            && section.kind != SHT_NOBITS
            && section.flags & SHF_ALLOC == 0
    };
    let sections = object.elf.sections.len();
    match which {
        Which::Index(index) => Some(index).filter(|&index| index < sections),
        Which::Nth(nth) => (0..sections).filter(copied).nth(nth),
    }
}

/// Write the new address of each function the plan moves over the old one
/// in the debug information of the objects it leaves alone.
pub fn follow(
    par: &bald_par::Par,
    elf: &Elf<'_>,
    machine: Option<Machine>,
    shelf: &Shelf<'_, '_, '_>,
    patched: &mut Patched,
) {
    let moved = shelf.moved.take();
    let Some(machine) = machine.filter(|_| !moved.functions.is_empty()) else { return };
    let outputs = outputs(elf, &patched.state.regions);
    if outputs.is_empty() {
        return;
    }
    let old: Vec<[u8; WIDTH]> = moved.functions.iter().map(|m| m.was.to_le_bytes()).collect();
    let finders: Vec<Finder<'_>> = old.iter().map(Finder::new).collect();
    let users = users(par, &outputs, shelf, &moved, patched, &finders);
    let holding = holding(par, elf, &outputs, &users);
    if holding.is_empty() {
        return;
    }
    let keys: FxHashSet<String> = holding.keys().map(|&u| users[u].key.clone()).collect();
    let mut read: FxHashMap<String, Vec<&[u8]>> = FxHashMap::default();
    for (key, data) in shelf.keyed(par, &keys) {
        read.entry(key).or_default().push(data);
    }
    let moves: FxHashMap<&[u8], (u64, u64)> =
        moved.functions.iter().map(|MovedFunction { name, was, now }| (name.as_slice(), (*was, *now))).collect();
    let absolute = machine.kinds().symbolic;
    let mut fields: Vec<(&'static [u8], u64, u64)> = Vec::new();
    for (u, parts) in holding {
        let user = &users[u];
        // One of two inputs of a name is not known from the other.
        let Some(&[data]) = read.get(&user.key).map(Vec::as_slice) else { continue };
        let object = if user.again { Object::parse_in(par, data, &shelf.copies) } else { Object::parse(par, data) };
        let Ok(object) = object else { continue };
        for part in parts {
            let output = &outputs[part.output];
            let Some(index) = section(&object, output.name, part.which) else { continue };
            for rela in object.relocations_of(par, index) {
                let symbol = rela.sym as usize;
                let bound = object.symbols.get(symbol).is_some_and(|symbol| symbol.binding() != STB_LOCAL);
                let Some(&(was, now)) = moves.get(object.symbol_name(symbol)).filter(|_| bound) else { continue };
                let place = part.at as u64 + rela.offset;
                let held = span(output.bytes, place, WIDTH as u64);
                let inside = rela.offset.checked_add(WIDTH as u64).is_some_and(|end| end <= part.size as u64);
                if rela.kind == absolute
                    && inside
                    && held == Some(&was.wrapping_add_signed(rela.addend).to_le_bytes()[..])
                {
                    fields.push((output.name, place, now.wrapping_add_signed(rela.addend)));
                }
            }
        }
    }
    for (name, at, to) in fields {
        // Where the section is once the patch is written.
        let region = patched.state.regions.iter().find(|region| region.name == name).map(|region| region.offset);
        let Some(start) = region.or_else(|| Some(elf.sections[elf.find(name)?].offset)) else { continue };
        patched.writes.put(start + at, to.to_le_bytes().to_vec());
    }
}
