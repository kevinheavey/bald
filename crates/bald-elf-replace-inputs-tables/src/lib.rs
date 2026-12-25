//! The unchanged objects' symbol tables a relink reads, and what they say
//! of the names it asks about.
pub mod selection;
pub mod sought;
mod users;
use bald_elf_replace_elf::{Elf, SYMBOL_SIZE, Symbol, string};
use bald_elf_replace_index::{Global, Lookup, Symbols, name_hash, prefetch_name};
use bald_elf_replace_old::stable;
use bald_elf_types::{ET_REL, SHF_ALLOC, SHN_UNDEF, SHT_CREL, SHT_RELA, STB_GLOBAL, STB_LOCAL};
use bald_input_cache_format::Loaded;
use bald_par::ParIteratorExt;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::cell::{Cell, OnceCell};
#[cfg(test)]
mod tests;
/// Every object's symbol tables, read once for a patch, and an unreadable input.
pub struct Tables<'a> {
    tables: Vec<Table<'a>>,
    /// An input that could not be read, if one could not.
    incomplete: Option<String>,
    lookup: OnceCell<Lookup>,
    /// Whether `globals_named` has been asked before.
    asked: Cell<bool>,
}
impl<'a> Tables<'a> {
    #[inline]
    pub fn tables(&self) -> &[Table<'a>] {
        &self.tables
    }
    pub fn incomplete(&self) -> Option<&str> {
        self.incomplete.as_deref()
    }
    /// Consume the table set before editing rows. Rebuilding starts with a fresh index.
    pub fn into_parts(self) -> (Vec<Table<'a>>, Option<String>) {
        (self.tables, self.incomplete)
    }

    /// The tables of `tables`, with the input that could not be read, if any.
    pub fn new(tables: Vec<Table<'a>>, incomplete: Option<String>) -> Self {
        Self { tables, incomplete, lookup: OnceCell::new(), asked: Cell::new(false) }
    }
    pub fn lookup(&self, par: &bald_par::Par) -> &Lookup {
        // rayon-in-once: a std::cell::OnceCell, which no other thread can reach.
        // The initializer runs on the caller's `Par`, as `Lookup::named`'s
        // does: the cell is built at most once, by whichever query comes first.
        self.lookup.get_or_init(|| Lookup::new(par.iter(&self.tables).map(Table::symbols)))
    }
    /// The globals named by one of `names`, each with its table, those of a name in table and symbol order; and the
    /// tables whose symbols could not all be read. The tables that a patch reads for a few names are asked once: a pass
    /// over them that hashes no other name costs a fraction of the index, which is built for a second question.
    pub fn globals_named(&self, par: &bald_par::Par, names: &FxHashSet<Vec<u8>>) -> (Vec<(usize, Global)>, Vec<usize>) {
        if self.lookup.get().is_some() || self.asked.replace(true) {
            let exact = |name: &[u8], (k, global): &(usize, Global)| {
                let table = &self.tables[*k];
                global.name(table.symtab, table.strtab) == Some(name)
            };
            let named = |name| self.named(par, name_hash(name)).filter(move |found| exact(name, found));
            let found = names.iter().flat_map(|name| named(name.as_slice())).collect();
            return (found, self.lookup(par).unreadable().to_vec());
        }
        let sought = sought::Sought::new(names.iter().map(Vec::as_slice));
        let hash = |strtab: &[u8], at| sought.find(strtab, at).ok()?.map(name_hash);
        let read: Vec<_> =
            par.iter(&self.tables).map(|table| bald_elf_replace_index::globals(&table.symbols(), hash)).collect();
        let (mut found, mut unreadable) = (Vec::new(), Vec::new());
        for (k, globals) in read.into_iter().enumerate() {
            match globals {
                Some(globals) => found.extend(globals.into_iter().map(|global| (k, global))),
                None => unreadable.push(k),
            }
        }
        (found, unreadable)
    }
    /// The globals named by `hash`: each table, and the global.
    pub fn named<'s>(&'s self, par: &bald_par::Par, hash: u64) -> impl Iterator<Item = (usize, Global)> + use<'s> {
        self.lookup(par).named(par, hash)
    }
    /// Selected, unchanged objects' references; the full index is reused if made.
    pub fn references(
        &self,
        par: &bald_par::Par,
        names: &FxHashSet<Vec<u8>>,
        skip: &FxHashSet<usize>,
    ) -> Option<FxHashSet<Vec<u8>>> {
        self.reference_strength::<false>(par, names, skip)
    }
    /// Restrict the existing lazy reference scan to strong references when requested.
    pub fn reference_strength<const STRONG: bool>(
        &self,
        par: &bald_par::Par,
        names: &FxHashSet<Vec<u8>>,
        skip: &FxHashSet<usize>,
    ) -> Option<FxHashSet<Vec<u8>>> {
        if self.incomplete.is_some() {
            return None;
        }
        let mut used = FxHashSet::default();
        if let Some(lookup) = self.lookup.get() {
            if lookup.unreadable().iter().any(|&k| !skip.contains(&(self.tables[k].member.data.as_ptr() as usize))) {
                return None;
            }
            for name in names {
                for (k, global) in self.named(par, name_hash(name)) {
                    let table = &self.tables[k];
                    if global.defined || !table.member.selected_and_unchanged(|id| skip.contains(&id)) {
                        continue;
                    }
                    let symbol = Symbol::read(table.symtab, global.symbol as usize * SYMBOL_SIZE)?;
                    if (!STRONG || !global.weak) && string(table.strtab, symbol.name) == Some(name.as_slice()) {
                        used.insert(name.clone());
                    }
                }
            }
        } else {
            let sought = sought::Sought::new(names.iter().map(Vec::as_slice));
            // On every core: one took 190 ms over Zed's 15,000 members.
            let of = |table: &Table<'_>| -> Option<Vec<Vec<u8>>> {
                let mut used = Vec::new();
                if !table.member.selected_and_unchanged(|id| skip.contains(&id)) {
                    return Some(used);
                }
                let count = table.symtab.len() / SYMBOL_SIZE;
                for i in table.first_global.min(count)..count {
                    prefetch_name(table.symtab, table.strtab, i);
                    let symbol = Symbol::read(table.symtab, i * SYMBOL_SIZE)?;
                    if symbol.binding() == STB_LOCAL
                        || STRONG && symbol.binding() == bald_elf_types::STB_WEAK
                        || symbol.shndx != u32::from(SHN_UNDEF)
                    {
                        continue;
                    }
                    if let Ok(Some(name)) = sought.find(table.strtab, symbol.name) {
                        used.push(name.to_vec());
                    }
                }
                Some(used)
            };
            let found: Option<Vec<_>> = par.iter(&self.tables).map(of).collect();
            used.extend(found?.into_iter().flatten());
        }
        Some(used)
    }
}
/// An object, its symbol and string tables, and the index of its first global.
pub struct Table<'a> {
    pub member: Member<'a>,
    pub symtab: &'a [u8],
    pub strtab: &'a [u8],
    pub first_global: usize,
}
impl<'a> Table<'a> {
    fn symbols(&self) -> Symbols<'a> {
        let archive = self.member.name.is_some();
        Symbols { symtab: self.symtab, strtab: self.strtab, first_global: self.first_global, archive }
    }
}
/// An unchanged object: its input's path, its member name in an archive, its bytes.
pub struct Member<'a> {
    pub path: String,
    pub name: Option<&'a str>,
    pub data: &'a [u8],
    /// The bytes of the archive that holds it.
    pub archive: Option<&'a [u8]>,
    /// The key the cache or the state records it under, if the link has it.
    pub recorded: Option<String>,
}

impl Member<'_> {
    /// A rebuilt archive can retain callers alongside a replaced member.
    /// Test the address of this member's bytes, not the archive path.
    pub fn selected_and_unchanged(&self, skip: impl FnOnce(usize) -> bool) -> bool {
        self.recorded.is_some() && !skip(self.data.as_ptr() as usize)
    }
}

/// Whether the link is known to keep the section of that index of the
/// object the cache records under that key.
pub type Kept<'a> = dyn Fn(&str, usize) -> bool + 'a;

impl<'t> Tables<'t> {
    /// Refine the added-definition proof by the unchanged input's live
    /// sections: a discarded function's undefined symbols never bound. A
    /// replaced object records no sections, so its names count as used;
    /// `strict` instead takes a section's reference to the object's own name,
    /// and where the link folded sections (`folded`), asks also of those
    /// without a place in the image.
    pub fn live_references(
        &self,
        par: &bald_par::Par,
        names: &FxHashSet<Vec<u8>>,
        skip: &FxHashSet<usize>,
        (state, cache, kept): (Option<&bald_elf_replace_state::State>, &Loaded<'_>, Option<(&Kept<'_>, bool)>),
    ) -> Option<FxHashSet<Vec<u8>>> {
        let (strict, folded) = (kept.is_some(), kept.is_some_and(|(_, folded)| folded));
        // The index, if made, tells soon which names are used at all; without it the pass below finds that out too.
        let candidates = if strict || self.lookup.get().is_none() {
            self.incomplete.is_none().then(|| names.clone())?
        } else {
            self.references(par, names, skip)?
        };
        let mut used = FxHashSet::default();
        if candidates.is_empty() {
            return Some(used);
        }
        let tables: Vec<_> =
            self.tables.iter().filter(|t| t.member.selected_and_unchanged(|id| skip.contains(&id))).collect();
        // Which of each object's symbols name one of them, told on every core.
        type Named<'n> = FxHashMap<u32, (&'n [u8], Option<usize>)>;
        let sought = sought::Sought::new(candidates.iter().map(Vec::as_slice));
        let named = |table: &&Table<'t>| -> Option<Named<'_>> {
            let mut symbols = FxHashMap::default();
            for i in table.first_global..table.symtab.len() / SYMBOL_SIZE {
                prefetch_name(table.symtab, table.strtab, i);
                let symbol = Symbol::read(table.symtab, i * SYMBOL_SIZE)?;
                if symbol.binding() != STB_LOCAL
                    && (symbol.shndx == u32::from(SHN_UNDEF) || strict)
                    && let Some(name) = sought.find(table.strtab, symbol.name).ok()?
                {
                    // Only a strong definition is surely the one its own
                    // section's references reach: a weak or unique copy
                    // may have lost to another object's.
                    let own = symbol.in_section() && symbol.binding() == STB_GLOBAL;
                    symbols.insert(i as u32, (name, own.then_some(symbol.shndx as usize)));
                }
            }
            Some(symbols)
        };
        let records: FxHashMap<&str, &bald_elf_replace_state::Object> =
            state.iter().flat_map(|s| &s.objects).map(|o| (o.key.as_str(), o)).collect();
        // And what each live section names of them, or an object that records
        // no sections uses. Whether a section is kept is asked after.
        type Told<'n> = (Vec<&'n [u8]>, Vec<(usize, Vec<&'n [u8]>)>);
        let told = |par: &bald_par::Par, table: &&Table<'t>| -> Option<Told<'_>> {
            let symbols = named(table)?;
            if symbols.is_empty() {
                return Some(Default::default());
            }
            let elf = Elf::parse(table.member.data)?;
            let key = table.member.recorded.as_ref()?;
            let state = records.get(stable(key).as_str());
            // A re-placed object's `placed` tells its laid-out sections; without it, or a library's, all count.
            if elf.header.kind != ET_REL || state.is_some_and(|o| o.present.is_none() && o.placed.is_empty()) {
                return Some((symbols.values().filter(|_| !strict).map(|&(name, _)| name).collect(), Vec::new()));
            }
            let live: FxHashSet<usize> = match state {
                Some(object) if object.present.is_none() => object.placed.iter().map(|&(i, _)| i as usize).collect(),
                Some(object) => object.present.as_ref()?.iter().map(|&(i, _)| i as usize).collect(),
                None => {
                    let entry = cache.index.get(key.as_bytes())?;
                    let blob = bald_input_cache_fingerprint::decode_patch_blob(entry.patch())?;
                    blob.jobs.keys().map(|i| i.index()).collect()
                }
            };
            // (An object that a patch laid out again shares no bytes.)
            let folded = folded && state.is_none_or(|object| object.present.is_some());
            let live = |section: usize| folded || live.contains(&section);
            let mut sections = Vec::new();
            for (i, section) in elf.sections.iter().enumerate().filter(|(_, s)| matches!(s.kind, SHT_RELA | SHT_CREL)) {
                let target = section.info as usize;
                let loaded = elf.sections.get(target)?.flags & SHF_ALLOC != 0;
                // Unwind records are kept with the functions they describe.
                if elf.section_name(target) == Some(&b".eh_frame"[..]) {
                    let at = |sym: u32| {
                        let symbol = Symbol::read(table.symtab, sym as usize * SYMBOL_SIZE)?;
                        symbol.in_section().then_some(symbol.shndx as usize)
                    };
                    for (function, names) in
                        bald_elf_replace_eh::users::of(elf.bytes(target)?, &elf.relas(par, i)?, at)?
                    {
                        let named =
                            |sym| symbols.get(&sym).filter(|(_, own)| *own != Some(function)).map(|&(name, _)| name);
                        if live(function) {
                            sections.push((function, names.into_iter().filter_map(named).collect()));
                        }
                    }
                } else if live(target) && loaded {
                    let named =
                        |sym: u32| symbols.get(&sym).filter(|(_, own)| *own != Some(target)).map(|&(name, _)| name);
                    sections
                        .push((target, elf.relas(par, i)?.into_iter().filter_map(|rela| named(rela.sym)).collect()));
                }
            }
            Some((Vec::new(), sections))
        };
        let told: Vec<_> = par.iter(&tables).map_par(told).collect();
        for (table, told) in tables.into_iter().zip(told) {
            let (whole, sections) = told?;
            used.extend(whole.into_iter().map(<[u8]>::to_vec));
            for (target, names) in sections {
                let key = table.member.recorded.as_ref()?;
                if !names.is_empty() && kept.is_none_or(|(kept, _)| kept(key, target)) {
                    used.extend(names.into_iter().map(<[u8]>::to_vec));
                }
            }
        }
        Some(used)
    }
}
