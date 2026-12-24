//! The unchanged objects' symbol tables a relink reads, and what they say
//! of the names it asks about.
pub mod selection;
mod users;
use bald_elf_replace_elf::{Elf, SYMBOL_SIZE, Symbol, string};
use bald_elf_replace_index::{Global, Lookup, Symbols, name_hash};
use bald_elf_replace_old::stable;
use bald_elf_types::{ET_REL, SHF_ALLOC, SHN_UNDEF, SHT_CREL, SHT_RELA, STB_GLOBAL, STB_LOCAL};
use bald_input_cache_format::Loaded;
use bald_par::ParIteratorExt;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::cell::OnceCell;
#[cfg(test)]
mod tests;
/// Every object's symbol tables, read once for a patch, and an unreadable input.
pub struct Tables<'a> {
    tables: Vec<Table<'a>>,
    /// An input that could not be read, if one could not.
    incomplete: Option<String>,
    lookup: OnceCell<Lookup>,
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
        Self { tables, incomplete, lookup: OnceCell::new() }
    }
    pub fn lookup(&self, par: &bald_par::Par) -> &Lookup {
        // rayon-in-once: a std::cell::OnceCell, which no other thread can reach.
        // The initializer runs on the caller's `Par`, as `Lookup::named`'s
        // does: the cell is built at most once, by whichever query comes first.
        self.lookup.get_or_init(|| {
            Lookup::new(par.iter(&self.tables).map(|table| Symbols {
                symtab: table.symtab,
                strtab: table.strtab,
                first_global: table.first_global,
                archive: table.member.name.is_some(),
            }))
        })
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
            // A longer name cannot match; the terminator lets the longest query's.
            let limit = names.iter().map(Vec::len).max().unwrap_or(0).saturating_add(1);
            // On every core: one took 190 ms over Zed's 15,000 members.
            let of = |table: &Table<'_>| -> Option<Vec<Vec<u8>>> {
                let mut used = Vec::new();
                if !table.member.selected_and_unchanged(|id| skip.contains(&id)) {
                    return Some(used);
                }
                let count = table.symtab.len() / SYMBOL_SIZE;
                for i in table.first_global.min(count)..count {
                    let symbol = Symbol::read(table.symtab, i * SYMBOL_SIZE)?;
                    if symbol.binding() == STB_LOCAL
                        || STRONG && symbol.binding() == bald_elf_types::STB_WEAK
                        || symbol.shndx != u32::from(SHN_UNDEF)
                    {
                        continue;
                    }
                    let end = (symbol.name as usize).saturating_add(limit).min(table.strtab.len());
                    if let Some(name) = string(&table.strtab[..end], symbol.name).filter(|n| names.contains(*n)) {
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
    /// `strict` instead takes a section's reference to the object's own name.
    pub fn live_references(
        &self,
        par: &bald_par::Par,
        names: &FxHashSet<Vec<u8>>,
        skip: &FxHashSet<usize>,
        (state, cache, kept): (Option<&bald_elf_replace_state::State>, &Loaded<'_>, Option<&Kept<'_>>),
    ) -> Option<FxHashSet<Vec<u8>>> {
        let strict = kept.is_some();
        let candidates =
            if strict { self.incomplete.is_none().then(|| names.clone())? } else { self.references(par, names, skip)? };
        let mut used = FxHashSet::default();
        if candidates.is_empty() {
            return Some(used);
        }
        let tables: Vec<_> =
            self.tables.iter().filter(|t| t.member.selected_and_unchanged(|id| skip.contains(&id))).collect();
        // Which of each object's symbols name one of them, told on every core.
        type Named<'t> = FxHashMap<u32, (&'t [u8], Option<usize>)>;
        let named = |table: &&Table<'t>| -> Option<Named<'t>> {
            let mut symbols = FxHashMap::default();
            for i in table.first_global..table.symtab.len() / SYMBOL_SIZE {
                let symbol = Symbol::read(table.symtab, i * SYMBOL_SIZE)?;
                if symbol.binding() != STB_LOCAL && (symbol.shndx == u32::from(SHN_UNDEF) || strict) {
                    let name = string(table.strtab, symbol.name)?;
                    if candidates.contains(name) {
                        // Only a strong definition is surely the one its own
                        // section's references reach: a weak or unique copy
                        // may have lost to another object's.
                        let own = symbol.in_section() && symbol.binding() == STB_GLOBAL;
                        symbols.insert(i as u32, (name, own.then_some(symbol.shndx as usize)));
                    }
                }
            }
            Some(symbols)
        };
        let records: FxHashMap<&str, &bald_elf_replace_state::Object> =
            state.iter().flat_map(|s| &s.objects).map(|o| (o.key.as_str(), o)).collect();
        // And what each live section names of them, or an object that records
        // no sections uses. Whether a section is kept is asked after.
        type Told<'t> = (Vec<&'t [u8]>, Vec<(usize, Vec<&'t [u8]>)>);
        let told = |par: &bald_par::Par, table: &&Table<'t>| -> Option<Told<'t>> {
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
                        if live.contains(&function) {
                            sections.push((function, names.into_iter().filter_map(named).collect()));
                        }
                    }
                } else if live.contains(&target) && loaded {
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
                if !names.is_empty() && kept.is_none_or(|kept| kept(key, target)) {
                    used.extend(names.into_iter().map(<[u8]>::to_vec));
                }
            }
        }
        Some(used)
    }
}
