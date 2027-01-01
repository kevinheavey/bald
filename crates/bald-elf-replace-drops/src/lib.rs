//! What a link that collects unused sections would drop with a definition
//! an edit leaves unused.
//!
//! A patch leaves an unchanged object's sections where they are. Where an
//! edit takes the last use of one's definition, a full link drops the
//! section, and whatever only it kept: that shows in the image a loader
//! reads if something dropped is thread-local data, was the last user of
//! an import, has unwind records (`.eh_frame` and its `.eh_frame_hdr`
//! table) or holds a place the loader relocates (`.rela.dyn`, `DT_RELR`).
//! So the sections that would go are followed from the definition, through
//! the objects that define what they use, as far as a name that another
//! kept section uses too, or one the image exports: there a full link
//! keeps what the patch keeps.
//! An object with records of the last two kinds is laid out again, which
//! leaves out what it no longer keeps and the records with it. So is one
//! where something that goes refers to a name: a later edit can use it again.
pub mod renumbered;
use bald_elf_replace_elf::{Elf, Symbol};
use bald_elf_replace_image::Image;
use bald_elf_replace_inputs::Shelf;
use bald_elf_replace_references::Target;
use bald_elf_types::{
    PT_LOAD, SHF_ALLOC, SHF_TLS, SHN_UNDEF, SHT_CREL, SHT_NOBITS, SHT_RELA, SHT_SYMTAB, STB_GLOBAL, STB_LOCAL,
};
use bald_failure::Failure;
use bald_input_name::{name_bytes_hash, name_confirm};
use bald_input_types::SectionId;
use rustc_hash::{FxHashMap, FxHashSet};

mod checked {
    use super::{FxHashSet, Symbol};

    pub(super) struct UnreferencedSection(usize);
    impl UnreferencedSection {
        pub(super) fn check(
            section: usize,
            known: impl FnOnce(usize) -> bool,
            siblings: &FxHashSet<Vec<u8>>,
            used: impl Fn(&[u8]) -> bool,
            live: impl FnOnce() -> Result<bool, String>,
        ) -> Result<Option<Self>, String> {
            if known(section) || siblings.iter().any(|n| used(n)) || !siblings.is_empty() && live()? {
                return Ok(None);
            }
            Ok(Some(Self(section)))
        }
        pub(super) fn index(self) -> usize {
            self.0
        }
    }

    pub(super) struct PrevailingWeak<'a> {
        section: usize,
        name: &'a [u8],
    }
    impl<'a> PrevailingWeak<'a> {
        /// Whether the name is this symbol's, whose section is at `address`.
        pub(super) fn check(address: u64, s: &Symbol, name: &'a [u8], winner: &Symbol) -> Option<Self> {
            (address.checked_add(s.value)? == winner.value).then_some(Self { section: s.shndx as usize, name })
        }
        pub(super) fn register(self, defines: &mut rustc_hash::FxHashMap<usize, Vec<Vec<u8>>>) {
            defines.entry(self.section).or_default().push(self.name.to_vec());
        }
    }
}
use checked::{PrevailingWeak, UnreferencedSection};

type Names = Vec<Vec<u8>>;
/// Something the caller knows of a name.
type Told<'a> = dyn Fn(&[u8]) -> bool + 'a;

/// The objects followed before the link runs in full instead.
const MOST: usize = 8;

fn lossy(name: &[u8]) -> String {
    String::from_utf8_lossy(name).into_owned()
}

/// The bytes of the object the cache records as `key`.
pub fn object<'link>(shelf: &Shelf<'_, '_, 'link>, key: &str) -> Option<&'link [u8]> {
    shelf.object(key)
}

/// The objects, by the key the cache records each under, whose sections
/// that go have records the loader reads, as a full link's image does not,
/// and the names that go with those sections: laid out again with the
/// names unused, the objects leave them out. Fail unless a full link's image,
/// without the sections that go once
/// nothing uses `names` (what unchanged objects define, which the edit
/// stops using), is to a loader what the patch's is. `bound` holds the
/// names the image imports or binds, `laid_out_uses` those the sections the patch
/// lays out refer to, `skip` and `keys` tell the changed objects, and
/// `known` the sections known to be kept. The imports that go with those
/// sections, of those a patch can take out (`removable`), come last. What is
/// `rooted`, exported or asked for by the command, stays without a use.
pub fn harmless(
    par: &bald_par::Par,
    image: &Image<'_>,
    shelf: &Shelf<'_, '_, '_>,
    names: Vec<Vec<u8>>,
    (bound, laid_out_uses): (&FxHashSet<&[u8]>, &FxHashSet<&[u8]>),
    (skip, keys, known): (&FxHashSet<usize>, &FxHashSet<&str>, &bald_elf_replace_inputs_tables::Kept<'_>),
    (removable, rooted): (&Told<'_>, &Told<'_>),
) -> Result<(Vec<String>, Names, Names), String> {
    // The sections that go with what is followed, by their objects' keys:
    // the objects' other sections still use what they did (`core`'s
    // `panic_fmt` its panic handler, when a `Duration` printed no longer
    // is). A whole object left out made that handler's last use go.
    let going = std::cell::RefCell::new(rustc_hash::FxHashMap::<String, FxHashSet<usize>>::default());
    let still = |key: &str, section: usize| {
        !going.borrow().get(key).is_some_and(|sections| sections.contains(&section)) && known(key, section)
    };
    let (mut pending, mut followed) = (names, FxHashSet::default());
    // Where the sections that go are loaded, with their object's key, and
    // the global names they define.
    let mut loaded: Vec<(u64, u64, String)> = Vec::new();
    let mut gone: FxHashSet<Vec<u8>> = FxHashSet::default();
    let mut unimported = Names::new();
    let mut refer: FxHashSet<String> = FxHashSet::default();
    while let Some(name) = pending.pop() {
        let untold = || format!("{} loses its last use, and what a full link drops with it is not told", lossy(&name));
        if !followed.insert(name.clone()) {
            continue;
        }
        if followed.len() > MOST {
            return Err(untold());
        }
        // The object whose definition the image has: its section is placed.
        let key = (name.len() as u32, name_bytes_hash(&name), name_confirm(shelf.keys, &name));
        let mut found = false;
        for (path, entry) in shelf.loaded.index.iter() {
            if !entry.meta().iter().any(|meta| meta.flags & 1 << 20 != 0 && (meta.len, meta.h, meta.c) == key) {
                continue;
            }
            let path = std::str::from_utf8(path).map_err(|_| untold())?;
            let stable = bald_elf_replace_old::stable(path);
            if keys.contains(stable.as_str()) {
                continue;
            }
            // An object a patch added sections to records them all; one it
            // laid out again, those it laid out, unless an older Bald did.
            let record = shelf.state.and_then(|state| state.objects.iter().find(|object| object.key == stable));
            let present = record.map(|record| match &record.present {
                Some(present) => Ok(present.iter().map(|&(index, address)| (index as usize, address)).collect()),
                None if record.placed.is_empty() => Err(untold()),
                None => Ok(record.placed.iter().map(|&(index, address)| (index as usize, address)).collect()),
            });
            let present: Option<rustc_hash::FxHashMap<usize, u64>> = present.transpose()?;
            let data = object(shelf, path).ok_or_else(untold)?;
            let elf = Elf::parse(data).ok_or_else(untold)?;
            let table = elf.sections.iter().position(|section| section.kind == SHT_SYMTAB).ok_or_else(untold)?;
            let symbols = elf.symbols(par, table).ok_or_else(untold)?;
            let blob = bald_input_cache_fingerprint::decode_patch_blob(entry.patch()).ok_or_else(untold)?;
            let kept = |section: usize| match &present {
                Some(present) => present.contains_key(&section),
                None => blob.jobs.contains_key(&SectionId::from_usize_unchecked(section)),
            };
            let defined = |symbol: &&Symbol| {
                let global = symbol.binding() != STB_LOCAL && symbol.in_section() && kept(symbol.shndx as usize);
                global && elf.symbol_name(table, **symbol) == Some(&name[..])
            };
            let Some(symbol) = symbols.iter().find(defined) else {
                continue;
            };
            let place = |index: usize| match &present {
                Some(present) => present.get(&index).copied(),
                None => blob.jobs.get(&SectionId::from_usize_unchecked(index)).and_then(|&(at, _)| {
                    // A section the link gave room but no bytes has nothing to relocate or unwind.
                    if at == u64::MAX { Some(u64::MAX) } else { loaded_at(image, at) }
                }),
            };
            // A weak definition here may have lost, and its code stay for a local name. The image tells which one won by its
            // address, or does not name it if the link left that one out. (One that the link folded is not the one here,
            // which has a place, though its address can be the same.)
            let folded = |name: &[u8]| image.folds.as_deref().is_some_and(|folds| folds.named(name).is_some());
            let wins = |symbol: &Symbol, name: &[u8]| {
                if symbol.binding() == STB_GLOBAL {
                    return true;
                }
                match image.globals(par, &FxHashSet::from_iter([name])).get(name) {
                    Some(Some(winner)) => {
                        let place = place(symbol.shndx as usize).filter(|&address| address != u64::MAX);
                        let here = |address| PrevailingWeak::check(address, symbol, name, winner).is_some();
                        !folded(name) && place.is_none_or(here)
                    }
                    several => several.is_some(),
                }
            };
            if !wins(symbol, &name) {
                continue;
            }
            found = true;
            // `globals` reads the image's whole symbol table for a name it was not asked before, and remembers the answer.
            // Ask it once for all the names that `wins` is about to be asked.
            let ask = |sections: &FxHashSet<usize>, besides: &[u8]| {
                let weak = symbols.iter().filter(|s| {
                    !matches!(s.binding(), STB_LOCAL | STB_GLOBAL) && sections.contains(&(s.shndx as usize))
                });
                let names = weak.filter_map(|s| elf.symbol_name(table, *s)).filter(|&other| other != besides);
                image.globals(par, &names.collect());
            };
            ask(&FxHashSet::from_iter([symbol.shndx as usize]), &name);
            // A section can have several entry points. Losing the last
            // user of one leaves the whole section live through any other.
            let section = symbol.shndx as usize;
            let siblings: FxHashSet<Vec<u8>> = symbols
                .iter()
                .filter(|s| s.shndx == symbol.shndx && s.binding() != STB_LOCAL)
                .filter_map(|s| Some((s, elf.symbol_name(table, *s)?)))
                .filter(|&(s, other)| other != name && wins(s, other))
                .map(|(_, other)| other.to_vec())
                .collect();
            let Some(start) = UnreferencedSection::check(
                section,
                |i| known(path, i),
                &siblings,
                |name| laid_out_uses.contains(name) || rooted(name),
                || Ok(!shelf.live_users(par, &siblings, (skip, keys, &still)).ok_or_else(untold)?.is_empty()),
            )?
            else {
                break;
            };
            let tables = Tables::of(&elf);
            let sections = reached(par, (&elf, &tables, &symbols), start, &kept);
            // What it reaches that something else still uses stays, with what that reaches: a full link keeps it.
            let Some(sections) = unused_of(
                par,
                (&elf, &tables, &symbols, table),
                (sections, &kept),
                &|names, sections| {
                    let of = |i: usize| names.get(&i).into_iter().flatten();
                    let live =
                        |i: usize| known(path, i) || of(i).any(|n| laid_out_uses.contains(n.as_slice()) || rooted(n));
                    let wanted: FxHashSet<Vec<u8>> = sections.iter().flat_map(|&i| of(i).cloned()).collect();
                    let used = match wanted.is_empty() {
                        true => FxHashSet::default(),
                        false => shelf.live_users(par, &wanted, (skip, keys, &still)).ok_or_else(untold)?,
                    };
                    Ok(sections.iter().copied().filter(|&i| live(i) || of(i).any(|n| used.contains(n))).collect())
                },
                &|i| if known(path, i) { Ok(()) } else { Err(untold()) },
                (&|sections| ask(sections, &[]), &wins),
            )?
            else {
                break;
            };
            if sections.iter().any(|&section| elf.sections[section].flags & SHF_TLS != 0) {
                return Err(format!("{} loses its last use, and thread-local data with it", lossy(&name)));
            }
            // What they use that other objects or the loader define.
            let mut uses: FxHashSet<Vec<u8>> = FxHashSet::default();
            let going_now: FxHashSet<usize> = sections.iter().copied().collect();
            let named = tables.all(par, &elf, &going_now);
            // Left in the image, they would be wrong for a later edit that uses them again: what they refer to can go or
            // move without them.
            if named.iter().any(|&sym| symbols.get(sym as usize).is_some_and(|symbol| symbol.binding() != STB_LOCAL)) {
                refer.insert(path.to_owned());
            }
            for index in named {
                let global = symbols.get(index as usize).filter(|symbol| symbol.binding() != STB_LOCAL);
                let outside = global.filter(|symbol| symbol.shndx == u32::from(SHN_UNDEF));
                uses.extend(outside.and_then(|symbol| elf.symbol_name(table, *symbol)).map(<[u8]>::to_vec));
            }
            let held = image.globals(par, &uses.iter().map(Vec::as_slice).collect());
            uses.retain(|used| bound.contains(used.as_slice()) || held.contains_key(used));
            let defines =
                |symbol: &&Symbol| symbol.binding() != STB_LOCAL && going_now.contains(&(symbol.shndx as usize));
            for symbol in symbols.iter().filter(|symbol| symbol.in_section()).filter(defines) {
                let name = elf.symbol_name(table, *symbol).filter(|name| wins(symbol, name));
                gone.extend(name.map(<[u8]>::to_vec));
            }
            for &section in &sections {
                let header = elf.sections[section];
                if header.size == 0 || header.kind == SHT_NOBITS {
                    continue;
                }
                match place(section).ok_or_else(untold)? {
                    u64::MAX => {}
                    address => loaded.push((address, address.saturating_add(header.size), path.to_owned())),
                }
            }
            going.borrow_mut().entry(path.to_owned()).or_default().extend(sections.iter().copied());
            let live = shelf.live_users(par, &uses, (skip, keys, &still)).ok_or_else(untold)?;
            let unused =
                |used: &Vec<u8>| !(live.contains(used) || laid_out_uses.contains(used.as_slice()) || rooted(used));
            for used in uses.into_iter().filter(unused) {
                if bound.contains(used.as_slice()) {
                    if removable(&used) {
                        unimported.push(used);
                        continue;
                    }
                    return Err(format!("{} loses its last use, and {} with it", lossy(&name), lossy(&used)));
                }
                pending.push(used);
            }
            break;
        }
        if !found {
            return Err(untold());
        }
    }
    let mut relay = loader_entries(image, loaded)?;
    refer.retain(|key| !relay.contains(key));
    relay.extend(refer);
    relay.sort_unstable();
    // What goes is laid out again without its names: none may be one a section that stays still uses.
    let still_used = || -> Result<Option<Vec<u8>>, String> {
        let stays = |key: &str, section: usize| !going.borrow().get(key).is_some_and(|going| going.contains(&section));
        let untold = || "what a full link drops is not told".to_owned();
        let live = shelf.live_users(par, &gone, (skip, keys, &stays)).ok_or_else(untold)?;
        Ok(live.into_iter().chain(gone.iter().filter(|name| laid_out_uses.contains(name.as_slice())).cloned()).next())
    };
    if !relay.is_empty()
        && !gone.is_empty()
        && let Some(name) = still_used()?
    {
        return Err(format!("{} would go with what a full link drops, yet a section it keeps uses it", lossy(&name)));
    }
    let names = if relay.is_empty() { Vec::new() } else { gone.into_iter().collect() };
    Ok((relay, names, unimported))
}

/// The address the full link loaded the byte at file `offset` at.
fn loaded_at(image: &Image<'_>, offset: u64) -> Option<u64> {
    let segment = image.elf.segments.iter().find(|segment| {
        segment.kind == PT_LOAD && segment.offset <= offset && offset - segment.offset < segment.filesz
    })?;
    Some(segment.vaddr + (offset - segment.offset))
}

/// The objects of sections that go of which the loader reads something:
/// an unwind record for their code, or a place in them that it relocates.
/// A full link has neither.
fn loader_entries(image: &Image<'_>, mut loaded: Vec<(u64, u64, String)>) -> Result<Vec<String>, String> {
    if loaded.is_empty() {
        return Ok(Vec::new());
    }
    loaded.sort_unstable();
    let within = |address: u64| {
        let after = loaded.partition_point(|&(start, _, _)| start <= address);
        after.checked_sub(1).map(|at| &loaded[at]).filter(|&&(_, end, _)| address < end).map(|(_, _, key)| key)
    };
    let mut keys: Vec<String> = Vec::new();
    let mut note = |key: &String| {
        if !keys.contains(key) {
            keys.push(key.clone());
        }
    };
    let places = image.rela_dyn().map(|(_, records)| records).unwrap_or_default().into_iter();
    let packed = bald_elf_replace_relr::relatives(image, 0).into_iter();
    places.chain(packed).filter_map(|rela| within(rela.offset)).for_each(&mut note);
    if let Some(frames) = image.elf.find(b".eh_frame") {
        let (data, address) = (image.elf.bytes(frames).unwrap_or_default(), image.elf.sections[frames].addr);
        for fde in bald_elf_replace_eh::parse(data)?.fdes() {
            let unwinds = bald_elf_replace_eh::range_of(data, fde).is_some_and(|range| range != 0);
            let at = bald_elf_replace_eh::initial_location(data, fde, address);
            at.filter(|_| unwinds).and_then(within).into_iter().for_each(&mut note);
        }
    }
    Ok(keys)
}

/// Those of `names` to which one of `users`, unchanged objects that name one
/// (each by the key the cache records it under, and its bytes), refers in a
/// section the image has: a relocation there names it. An object that
/// defines a name refers to it too where its own code reads it (a C++
/// class's table of virtual functions, which every object that uses the
/// class defines and no object leaves undefined), and a shared library
/// binds such a reference as it does one to an import. Only the first few
/// that have a name are read for it, each once for all its names; one a
/// patch laid out again does not record its sections.
pub fn referred(
    par: &bald_par::Par,
    shelf: &Shelf<'_, '_, '_>,
    users: &[(String, &[u8])],
    names: &FxHashSet<Vec<u8>>,
) -> FxHashSet<Vec<u8>> {
    // How many of the users had each name, until one refers to it or enough were read.
    let mut open: FxHashMap<&[u8], usize> = names.iter().map(|name| (name.as_slice(), 0)).collect();
    let mut found = FxHashSet::default();
    for (path, data) in users {
        open.retain(|_, had| *had < 4 * MOST);
        if open.is_empty() {
            break;
        }
        let Some(elf) = Elf::parse(data) else { continue };
        let Some(table) = elf.sections.iter().position(|section| section.kind == SHT_SYMTAB) else { continue };
        let Some(symbols) = elf.symbols(par, table) else { continue };
        let mut named: FxHashMap<u32, &[u8]> = FxHashMap::default();
        for (index, symbol) in symbols.iter().enumerate().filter(|(_, symbol)| symbol.binding() != STB_LOCAL) {
            if let Some((&name, _)) = elf.symbol_name(table, *symbol).and_then(|name| open.get_key_value(name)) {
                named.insert(index as u32, name);
            }
        }
        if named.is_empty() {
            continue;
        }
        for name in named.values().copied().collect::<FxHashSet<_>>() {
            *open.get_mut(name).unwrap() += 1;
        }
        let stable = bald_elf_replace_old::stable(path);
        let record = shelf.state.and_then(|state| state.objects.iter().find(|object| object.key == stable));
        let present: Option<FxHashSet<usize>> = match record.map(|record| record.present.as_ref()) {
            Some(Some(present)) => Some(present.iter().map(|&(index, _)| index as usize).collect()),
            Some(None) => continue,
            None => None,
        };
        let Some(entry) = shelf.loaded.index.get(path.as_bytes()) else { continue };
        let Some(blob) = bald_input_cache_fingerprint::decode_patch_blob(entry.patch()) else { continue };
        // (One that the link folded into another has no place, but its uses count.)
        let kept = |section: usize| match &present {
            _ if shelf.folded => true,
            Some(present) => present.contains(&section),
            None => blob.jobs.contains_key(&SectionId::from_usize_unchecked(section)),
        };
        let relocated = elf.sections.iter().enumerate().filter(|(_, s)| matches!(s.kind, SHT_RELA | SHT_CREL));
        for (section, _) in relocated.filter(|(_, section)| kept(section.info as usize)) {
            for name in elf.relas(par, section).unwrap_or_default().iter().filter_map(|rela| named.get(&rela.sym)) {
                if open.remove(name).is_some() {
                    found.insert(name.to_vec());
                }
            }
        }
    }
    found
}

/// Each relocation section after the section it applies to, sorted.
struct Tables(Vec<(usize, usize)>);

impl Tables {
    fn of(elf: &Elf<'_>) -> Self {
        let tables = (0..elf.sections.len()).filter(|&i| matches!(elf.sections[i].kind, SHT_RELA | SHT_CREL));
        let mut tables: Vec<_> = tables.map(|i| (elf.sections[i].info as usize, i)).collect();
        tables.sort_unstable();
        Self(tables)
    }

    /// The symbols the relocation records of `section` name.
    fn symbols(&self, par: &bald_par::Par, elf: &Elf<'_>, section: usize) -> Vec<u32> {
        let of = self.0[self.0.partition_point(|&(to, _)| to < section)..].iter().take_while(|&&(to, _)| to == section);
        of.flat_map(|&(_, i)| elf.relas(par, i).unwrap_or_default()).map(|rela| rela.sym).collect()
    }

    /// The symbols those of all `sections` name, in the object's order.
    fn all(&self, par: &bald_par::Par, elf: &Elf<'_>, sections: &FxHashSet<usize>) -> Vec<u32> {
        let mut of: Vec<_> = self.0.iter().filter(|(to, _)| sections.contains(to)).map(|&(_, i)| i).collect();
        of.sort_unstable();
        of.into_iter().flat_map(|i| elf.relas(par, i).unwrap_or_default()).map(|rela| rela.sym).collect()
    }
}

/// The loaded sections of an object the link placed (`kept`) that are
/// reached from `start` through what the object defines itself.
fn reached(
    par: &bald_par::Par,
    (elf, tables, symbols): (&Elf<'_>, &Tables, &[Symbol]),
    start: UnreferencedSection,
    kept: &dyn Fn(usize) -> bool,
) -> Vec<usize> {
    let mut sections = vec![start.index()];
    let mut seen = FxHashSet::from_iter([sections[0]]);
    let mut next = 0;
    while let Some(&section) = sections.get(next) {
        next += 1;
        for symbol in tables.symbols(par, elf, section) {
            let to =
                symbols.get(symbol as usize).filter(|symbol| symbol.in_section()).map(|symbol| symbol.shndx as usize);
            let loaded = |&to: &usize| elf.sections.get(to).is_some_and(|section| section.flags & SHF_ALLOC != 0);
            if let Some(to) = to.filter(loaded).filter(|&to| kept(to) && seen.insert(to)) {
                sections.push(to);
            }
        }
    }
    sections
}

/// The global names each section defines, by section index.
type Defined = rustc_hash::FxHashMap<usize, Vec<Vec<u8>>>;
/// Of the sections asked of, those something outside them still uses.
type Alive<'a> = dyn Fn(&Defined, &[usize]) -> Result<Vec<usize>, String> + 'a;
/// Looks up at once what is asked next of the names some sections define.
type Ask<'a> = dyn Fn(&FxHashSet<usize>) + 'a;
/// Whether the image has an object's definition of a name.
type Wins<'a> = dyn Fn(&Symbol, &[u8]) -> bool + 'a;

/// Of `sections`, what [`reached`] gives from the first, those a full link
/// drops with it: none that `alive` tells something else still uses (by
/// the names each defines that `wins`), none another section of the object the link
/// placed (`kept`) refers to, and none such a section reaches. `None` where
/// that reaches the first, which then stays as well. A section that refers
/// to one of them must be one the link keeps (`stays`), or no drop is told.
fn unused_of(
    par: &bald_par::Par,
    (elf, tables, symbols, table): (&Elf<'_>, &Tables, &[Symbol], usize),
    (sections, kept): (Vec<usize>, &dyn Fn(usize) -> bool),
    alive: &Alive<'_>,
    stays_kept: &dyn Fn(usize) -> Result<(), String>,
    (ask, wins): (&Ask<'_>, &Wins<'_>),
) -> Result<Option<Vec<usize>>, String> {
    if sections.len() < 2 {
        return Ok(Some(sections));
    }
    let among: FxHashSet<usize> = sections.iter().copied().collect();
    let target = |symbol: u32| symbols.get(symbol as usize).filter(|s| s.in_section()).map(|s| s.shndx as usize);
    let mut referred = Vec::new();
    let relocations = (0..elf.sections.len()).filter(|&i| matches!(elf.sections[i].kind, SHT_RELA | SHT_CREL));
    for i in relocations {
        let from = elf.sections[i].info as usize;
        let loaded = elf.sections.get(from).is_some_and(|section| section.flags & SHF_ALLOC != 0);
        // Unwind records go with the code they describe.
        let unwinding = elf.section_name(from) == Some(&b".eh_frame"[..]);
        if !loaded || unwinding || !kept(from) || among.contains(&from) {
            continue;
        }
        let into = elf.relas(par, i).unwrap_or_default().iter().filter_map(|rela| target(rela.sym)).collect::<Vec<_>>();
        let into: Vec<usize> = into.into_iter().filter(|to| among.contains(to)).collect();
        if !into.is_empty() {
            stays_kept(from)?;
            referred.extend(into);
        }
    }
    ask(&among);
    let mut names = Defined::default();
    for symbol in symbols.iter().filter(|s| s.binding() != STB_LOCAL && s.in_section()) {
        if let Some(name) = elf.symbol_name(table, *symbol).filter(|_| among.contains(&(symbol.shndx as usize)))
            && wins(symbol, name)
        {
            names.entry(symbol.shndx as usize).or_default().push(name.to_vec());
        }
    }
    let mut stays = alive(&names, &sections[1..])?;
    let mut staying: FxHashSet<usize> = stays.iter().copied().collect();
    for to in referred {
        if staying.insert(to) {
            stays.push(to);
        }
    }
    let mut next = 0;
    while let Some(&section) = stays.get(next) {
        next += 1;
        for symbol in tables.symbols(par, elf, section) {
            if let Some(to) = target(symbol).filter(|&to| among.contains(&to) && staying.insert(to)) {
                stays.push(to);
            }
        }
    }
    if staying.contains(&sections[0]) {
        return Ok(None);
    }
    Ok(Some(sections.into_iter().filter(|section| !staying.contains(section)).collect()))
}

/// What a patch asks of an unchanged object whose section's chain on
/// record does not hold: the names each section defines (including weak
/// definitions at their prevailing address, of names `wanted` takes:
/// telling one costs a look through the image's symbols), the loaded sections that
/// refer to each, and those that refer to each global name: also to one
/// that the object defines, since another object's copy may have won. An
/// unwind record refers for the function that it describes, and a section
/// of a group for the next one. A section that is not `there` refers to nothing.
pub struct Facts {
    pub defines: rustc_hash::FxHashMap<usize, Vec<Vec<u8>>>,
    pub referred: rustc_hash::FxHashMap<usize, Vec<usize>>,
    pub naming: rustc_hash::FxHashMap<Vec<u8>, Vec<usize>>,
}

impl Facts {
    pub fn of(
        par: &bald_par::Par,
        shelf: &Shelf<'_, '_, '_>,
        key: &str,
        image: &Image<'_>,
        wanted: &dyn Fn(&[u8]) -> bool,
        there: &dyn Fn(usize) -> bool,
    ) -> Option<Self> {
        let elf = bald_elf_replace_elf::Elf::parse(object(shelf, key)?)?;
        let table = elf.sections.iter().position(|section| section.kind == bald_elf_types::SHT_SYMTAB)?;
        let symbols = elf.symbols(par, table)?;
        let mut defines: rustc_hash::FxHashMap<usize, Vec<Vec<u8>>> = rustc_hash::FxHashMap::default();
        for symbol in symbols.iter().filter(|symbol| symbol.binding() == STB_GLOBAL && symbol.in_section()) {
            defines.entry(symbol.shndx as usize).or_default().push(elf.symbol_name(table, *symbol)?.to_vec());
        }
        let weak: Vec<_> = symbols
            .iter()
            .filter(|s| {
                matches!(s.binding(), bald_elf_types::STB_WEAK | bald_elf_types::STB_GNU_UNIQUE) && s.in_section()
            })
            .filter_map(|s| Some((s, elf.symbol_name(table, *s)?)))
            .filter(|(_, name)| wanted(name))
            .collect();
        if !weak.is_empty() {
            // Without the names in the image, no one can tell which copy won.
            image.symtab?;
            let winners = image.globals(par, &weak.iter().map(|&(_, name)| name).collect());
            let entry = bald_elf_replace_old::recorded(par, shelf.loaded, key)?;
            let blob = bald_input_cache_fingerprint::decode_patch_blob(entry.patch())?;
            let owner = bald_elf_replace_old::order_of(entry).and_then(|order| u32::try_from(order).ok());
            // One in a section that the link folded into another has no place, but the link's record of its folds has it.
            let folded =
                |name| image.folds.as_deref()?.named(name).filter(|named| Some(named.owner) == owner).map(|_| ());
            // Where the image has a section now: a patch may have added it.
            let stable = bald_elf_replace_old::stable(key);
            let record = shelf.state.and_then(|state| state.objects.iter().find(|object| object.key == stable));
            // (What an object laid out again shares with others stays where the link put it.)
            let placed: FxHashMap<usize, u64> = record.into_iter().flat_map(|object| object.places()).collect();
            let place = |section: usize| {
                placed.get(&section).copied().or_else(|| {
                    let &(offset, _) = blob.jobs.get(&SectionId::from_usize_unchecked(section))?;
                    loaded_at(image, offset)
                })
            };
            let again = record.into_iter().filter(|object| object.present.is_none());
            let again: FxHashSet<&[u8]> = again.flat_map(|object| &object.names).map(|n| n.name.as_slice()).collect();
            for (s, name) in weak {
                let section = s.shndx as usize;
                if folded(name).is_some() || again.contains(name) {
                    defines.entry(section).or_default().push(name.to_vec());
                    continue;
                }
                let Some(winner) = winners.get(name) else { continue };
                let winner = winner.as_ref()?;
                if let Some(address) = place(section)
                    && let Some(definition) = PrevailingWeak::check(address, s, name, winner)
                {
                    definition.register(&mut defines);
                }
            }
        }
        let mut referred: rustc_hash::FxHashMap<usize, Vec<usize>> = rustc_hash::FxHashMap::default();
        let relocations = (0..elf.sections.len()).filter(|&i| {
            let section = elf.sections[i];
            let from = elf.sections.get(section.info as usize);
            matches!(section.kind, bald_elf_types::SHT_RELA | bald_elf_types::SHT_CREL)
                && from.is_some_and(|from| from.flags & bald_elf_types::SHF_ALLOC != 0)
        });
        // A full link keeps the sections of a group together.
        for (i, _) in elf.sections.iter().enumerate().filter(|(_, section)| section.kind == bald_elf_types::SHT_GROUP) {
            let members =
                elf.bytes(i)?.as_chunks::<4>().0.iter().skip(1).map(|word| u32::from_le_bytes(*word) as usize);
            let loaded = |&at: &usize| elf.sections.get(at).is_some_and(|section| section.flags & SHF_ALLOC != 0);
            let members: Vec<usize> = members.filter(loaded).collect();
            if members.len() > 1 {
                bald_elf_replace_references::group(&members, &mut |from, to| {
                    referred.entry(to).or_default().push(from)
                });
            }
        }
        let mut naming: rustc_hash::FxHashMap<Vec<u8>, Vec<usize>> = rustc_hash::FxHashMap::default();
        for i in relocations {
            let from = elf.sections[i].info as usize;
            // Unwind records hold for the functions they describe.
            if elf.section_name(from) == Some(&b".eh_frame"[..]) {
                let at = |sym: u32| symbols.get(sym as usize).filter(|s| s.in_section()).map(|s| s.shndx as usize);
                let users = bald_elf_replace_eh::users::of(elf.bytes(from)?, &elf.relas(par, i)?, at)?;
                for (function, named) in users.into_iter().filter(|&(function, _)| there(function)) {
                    for sym in named {
                        if let Some(to) = at(sym).filter(|&to| to != function) {
                            referred.entry(to).or_default().push(function);
                        }
                        // (Most often the personality routine, which only this can keep.)
                        if let Some(symbol) = symbols.get(sym as usize).filter(|s| s.binding() != STB_LOCAL) {
                            let users = naming.entry(elf.symbol_name(table, *symbol)?.to_vec()).or_default();
                            if users.last() != Some(&function) {
                                users.push(function);
                            }
                        }
                    }
                }
                continue;
            }
            if !there(from) {
                continue;
            }
            bald_elf_replace_references::of(from, &elf.relas(par, i)?, &symbols, &mut |target| {
                match target {
                    Target::Section(to) => referred.entry(to).or_default().push(from),
                    Target::Name(index) => {
                        let users = naming
                            .entry(elf.symbol_name(table, symbols[index]).ok_or(Failure::Malformed)?.to_vec())
                            .or_default();
                        if !users.contains(&from) {
                            users.push(from);
                        }
                    }
                }
                Ok(())
            })
            .ok()?;
        }
        Some(Self { defines, referred, naming })
    }
}
