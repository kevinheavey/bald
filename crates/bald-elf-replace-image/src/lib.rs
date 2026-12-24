use bald_elf_replace_arch::Machine;
use bald_elf_replace_elf::{DYN_SIZE, Dyn, Elf, Rela, STV_DEFAULT, Symbol, string, u64_at};
use bald_elf_replace_notes::Refusal as MetadataRefusal;
use bald_elf_types::{
    DT_NULL, DT_RELA, DT_RELACOUNT, DT_RELASZ, ET_DYN, PT_DYNAMIC, PT_GNU_EH_FRAME, PT_LOAD, PT_NULL, SHN_UNDEF,
    SHT_DYNSYM, SHT_RELA, SHT_SYMTAB, STB_LOCAL,
};
use bald_par::{Once, Par, RaceOnce};
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
use rustc_hash::{FxHashMap, FxHashSet};
mod copied;
#[cfg(test)]
mod tests;
/// Whether `.symtab`'s `symbol` was a global definition in its object.
fn eligible(symbol: &Symbol) -> bool {
    !(symbol.binding() == STB_LOCAL && symbol.visibility() == STV_DEFAULT) && symbol.shndx != u32::from(SHN_UNDEF)
}

type Named<'a> = Vec<(&'a [u8], Symbol)>;

/// Where the link's records put the global definitions of some names that
/// the image holds as plain locals: each found name with its address.
pub type Localized<'a> = Box<dyn Fn(&Par, &[&[u8]]) -> Vec<(Vec<u8>, u64)> + Send + Sync + 'a>;

/// Immutable parse and policy facts shared by every retry of this image.
pub struct ParsedImage<'a> {
    pub elf: Elf<'a>,
    pub symtab: Option<usize>,
    pub dynsym: Option<usize>,
    /// Position-independent: absolute addresses need dynamic relocations.
    pub pie: bool,
    /// The image's machine, if a patch supports it.
    pub machine: Option<Machine>,
    /// Indirect branches need landing pads: x86-64's IBT, AArch64's BTI.
    pub pads: bald_elf_replace_arch::LandingPadPolicy,
    pub dynamic: Option<Dynamic>,
    pub tls: Option<Tls>,
    pub tls_calls: bald_elf_replace_elf::TlsCalls,
}

impl<'a> std::ops::Deref for Image<'a> {
    type Target = ParsedImage<'a>;

    fn deref(&self) -> &Self::Target {
        &self.parsed
    }
}

/// Verification and lookup caches belong to one immutable parse.
///
/// ```compile_fail
/// use bald_elf_replace_image::Image;
/// fn replace<'a>(a: &mut Image<'a>, b: &mut Image<'a>) {
///     std::mem::swap(&mut a.elf, &mut b.elf);
/// }
/// ```
pub struct Image<'a> {
    parsed: ParsedImage<'a>,
    symbols: RaceOnce<Option<Vec<Symbol>>>,
    /// The symbols `globals` answers from, named once: a patch asks half a
    /// dozen times.
    named: RaceOnce<Option<Named<'a>>>,
    tags: RaceOnce<Vec<u16>>,
    relocations: RaceOnce<Vec<Rela>>,
    indirect: Once<Vec<(u64, u64)>>,
    /// Each procedure linkage entry, by the slot it jumps through.
    entries: RaceOnce<FxHashMap<u64, u64>>,
    copied: RaceOnce<Result<Vec<bald_elf_replace_image_dynamic::Definition<'a>>, String>>,
    /// Set for a link that writes global definitions as plain locals (a
    /// version script's, or hidden ones where the link exports
    /// dynamically): `globals` then answers for those too.
    localized: Option<Localized<'a>>,
    /// The names of functions patches have moved, each with its pinned
    /// address, where a jump to its body is, and the body's. `.symtab` and
    /// pointers name the body; `globals` answers with the address calls do.
    pub pinned: FxHashMap<Vec<u8>, (u64, u64)>,
    imported: RaceOnce<FxHashSet<&'a [u8]>>,
    /// What the image's link folded, if it folded identical sections.
    pub folds: Option<std::sync::Arc<bald_elf_replace_folds::Folds>>,
    /// What keeps the image's tables as they are, if its link collected
    /// unused sections and knew.
    pub kept: Option<std::sync::Arc<bald_elf_replace_kept::Kept>>,
    /// The current x86 input population remerged to these same properties.
    properties: bald_elf_replace_notes::Verified,
    /// Lazily test whether a checked GNU PIE proof has old call sources.
    pub has_gnu_hidden_calls: Option<&'a (dyn Fn() -> bool + Sync)>,
    /// What `localized` said of each name asked about.
    asked: bald_par::Mutex<FxHashMap<Vec<u8>, Option<Symbol>>>,
    /// What the table said of each name `globals` looked for: a patch asks
    /// of the same names over and over, and each look reads a million entries.
    looked: bald_par::Mutex<FxHashMap<Vec<u8>, Option<Option<Symbol>>>>,
}

/// The thread-local template: where it starts, where its initialized part
/// ends, its aligned end (the thread pointer in x86-64's variant II) and
/// its alignment. A thread-local symbol's value is an offset from `start`.
#[derive(Clone, Copy, Debug)]
pub struct Tls {
    pub start: u64,
    pub initialized: u64,
    pub end: u64,
    pub align: u64,
}

/// `.dynamic`: its entries, and where each lives in the file.
pub struct Dynamic {
    pub entries: Vec<(u64, Dyn)>,
}

impl Dynamic {
    pub fn get(&self, tag: u64) -> Option<(u64, u64)> {
        self.entries.iter().find(|(_, entry)| entry.tag == tag).map(|&(at, entry)| (at, entry.value))
    }
}

/// An import: its `.dynsym` index, and the GOT slots binding it.
#[derive(Clone, Copy, Debug, Default)]
pub struct Import {
    pub weak: bool,
    pub index: u32,
    pub address: u64,
    pub plt: Option<u64>,
    /// A `GLOB_DAT` slot: the address a GOT load reads.
    pub got: Option<u64>,
    /// A `JUMP_SLOT` slot: the address a PLT entry jumps through.
    pub plt_got: Option<u64>,
    /// The slot that holds a thread-local import's offset from the thread
    /// pointer, if the image reads one.
    pub thread_got: Option<u64>,
}

impl<'a> Image<'a> {
    /// A new resolver invalidates only the answers that relied on its predecessor.
    pub fn set_localized(&mut self, resolver: Option<Localized<'a>>) {
        if self.localized.is_some() {
            self.asked = bald_par::Mutex::default();
        }
        self.localized = resolver;
    }

    /// A PIE and a shared object can have the same ELF header. Even an
    /// inspection must get its TLS policy from the current link.
    ///
    /// ```compile_fail,E0061
    /// let _ = bald_elf_replace_image::Image::parse(&[]);
    /// ```
    pub fn parse(data: &'a [u8], tls_calls: bald_elf_replace_elf::TlsCalls) -> Result<Self, String> {
        Self::parse_with_rewrites(data, tls_calls, |_| false)
    }

    pub fn parse_with_rewrites(
        data: &'a [u8],
        tls_calls: bald_elf_replace_elf::TlsCalls,
        rewrites: impl FnOnce(u16) -> bool,
    ) -> Result<Self, String> {
        let elf = Elf::parse(data).ok_or("the output is not ELF64 little-endian")?;
        let symtab = (0..elf.sections.len()).find(|&i| elf.sections[i].kind == SHT_SYMTAB);
        let dynsym = (0..elf.sections.len()).find(|&i| elf.sections[i].kind == SHT_DYNSYM);
        let pie = elf.header.kind == ET_DYN;
        let dynamic = elf
            .segments
            .iter()
            .find(|s| s.kind == PT_DYNAMIC)
            .map(|segment| {
                let mut entries = Vec::new();
                let mut at = segment.offset;
                while at + DYN_SIZE as u64 <= segment.offset + segment.filesz {
                    let field = usize::try_from(at).ok()?;
                    let entry = Dyn { tag: u64_at(data, field)?, value: u64_at(data, field + 8)? };
                    if entry.tag == DT_NULL as u64 {
                        break;
                    }
                    entries.push((at, entry));
                    at += DYN_SIZE as u64;
                }
                Some(Dynamic { entries })
            })
            .map(|dynamic| dynamic.ok_or("the dynamic section is malformed"))
            .transpose()?;
        // (`DT_RELR`'s are re-placed: `bald_elf_replace_relr`. Android's are not.)
        if dynamic.as_ref().is_some_and(|d| d.get(0x6000000f).is_some() || d.get(0x60000011).is_some()) {
            return Err("packed dynamic relocations are not re-placed".into());
        }
        let machine = Machine::of(elf.header.machine);
        // GNU_PROPERTY_X86_FEATURE_1_AND's IBT; on AArch64,
        // GNU_PROPERTY_AARCH64_FEATURE_1_AND's BTI; on RISC-V,
        // GNU_PROPERTY_RISCV_FEATURE_1_AND's landing pads and shadow stack.
        let (guard, features) = match machine {
            Some(Machine::Aarch64) => (0xc0000000, 1),
            Some(Machine::Riscv64) => (0xc0000000, 7),
            Some(Machine::X86_64) | None => (0xc0000002, 1),
        };
        let ibt = elf
            .find(b".note.gnu.property")
            .and_then(|i| {
                bald_elf_types::parse_gnu_properties::<false>(elf.bytes(i)?, false, elf.sections[i].align, |_| true)
                    .ok()
            })
            .is_some_and(|properties| properties.iter().any(|&(kind, value)| kind == guard && value & features != 0));
        let tls = (elf.segments.iter()).find(|s| s.kind == bald_elf_types::PT_TLS).map(|s| Tls {
            start: s.vaddr,
            initialized: s.vaddr + s.filesz,
            end: s.vaddr + s.memsz.next_multiple_of(s.align.max(1)),
            align: s.align.max(1),
        });
        let mut pads = bald_elf_replace_arch::LandingPadPolicy::from_note(ibt);
        pads.include_rewrites(rewrites(elf.header.machine));
        Ok(Self {
            parsed: ParsedImage { elf, tls, tls_calls, machine, pads, symtab, dynsym, pie, dynamic },
            symbols: RaceOnce::new(),
            named: RaceOnce::new(),
            tags: RaceOnce::new(),
            relocations: RaceOnce::new(),
            indirect: Once::new(),
            entries: RaceOnce::new(),
            copied: RaceOnce::new(),
            localized: None,
            pinned: FxHashMap::default(),
            imported: RaceOnce::new(),
            folds: None,
            kept: None,
            properties: bald_elf_replace_notes::Verified::Unchecked,
            has_gnu_hidden_calls: None,
            asked: bald_par::Mutex::new(FxHashMap::default()),
            looked: bald_par::Mutex::default(),
        })
    }
    /// The output table is decoded outside the cell, on every available
    /// core. Two callers may both decode it, and one result is kept.
    pub fn symbols(&self, par: &Par) -> Option<&[Symbol]> {
        self.symbols.get_or_init(par, |par| self.elf.symbols(par, self.symtab?)).as_deref()
    }
    /// The global definitions of `names`: each name's `.symtab` entry that
    /// was global in its object. A hidden global is local in the output, but
    /// keeps its visibility. A name several objects define (weak copies)
    /// maps to `None`: the table does not say which one references bind to.
    pub fn globals(&self, par: &bald_par::Par, names: &FxHashSet<&[u8]>) -> FxHashMap<Vec<u8>, Option<Symbol>> {
        let mut found = FxHashMap::default();
        if names.is_empty() {
            return found;
        }
        let table = self.symtab.and_then(|table| self.elf.sections.get(table));
        let strings = table.and_then(|table| self.elf.bytes(usize::try_from(table.link).ok()?));
        let (Some(symbols), Some(strings)) = (self.symbols(par), strings) else {
            return found;
        };
        // A proof can ask for more names while these are being read.
        // Lock only when selecting queries and publishing results.
        let fresh: Vec<&[u8]> = self.looked.with(|looked| {
            names.iter().copied().filter(|name| !name.contains(&0) && !looked.contains_key(*name)).collect()
        });
        let hits: Vec<(&[u8], Symbol)> = if fresh.is_empty() {
            Vec::new()
        } else {
            // Different proofs ask for different names in the same image.
            // Remember a short fingerprint of each eligible definition,
            // then check names exactly on every possible match. Zero is
            // reserved for ineligible and unreadable symbols.
            use std::hash::BuildHasher as _;
            let tag = |name: &[u8]| (rustc_hash::FxBuildHasher.hash_one(name) as u16).max(1);
            let tags = self.tags.get_or_init(par, |par| {
                par.iter(symbols)
                    .map(|s| {
                        if !eligible(s) {
                            return 0;
                        }
                        string(strings, s.name).map_or(0, tag)
                    })
                    .collect()
            });
            let wanted: FxHashSet<&[u8]> = fresh.iter().copied().collect();
            let mut selected = vec![0u64; 1024];
            for name in &fresh {
                let t = tag(name) as usize;
                selected[t / 64] |= 1 << (t % 64);
            }
            let hit = |(i, &t): (usize, &u16)| {
                let t = t as usize;
                if selected[t / 64] & (1 << (t % 64)) == 0 {
                    return None;
                }
                let symbol = symbols[i];
                let name = string(strings, symbol.name)?;
                wanted.contains(name).then(|| (name, self.addressed(symbol)))
            };
            if tags.len() < 1 << 16 {
                tags.iter().enumerate().filter_map(hit).collect()
            } else {
                par.iter(tags).enumerate().filter_map(hit).collect()
            }
        };
        let mut said: FxHashMap<&[u8], Option<Symbol>> = FxHashMap::default();
        for (name, symbol) in hits {
            said.entry(name).and_modify(|seen| *seen = None).or_insert(Some(symbol));
        }
        self.looked.with(|looked| {
            looked.extend(fresh.iter().map(|name| (name.to_vec(), said.get(name).copied())));
            found.extend(names.iter().filter_map(|name| Some((name.to_vec(), (*looked.get(*name)?)?))));
        });
        self.add_copied_globals(par, names, &mut found);
        self.add_folded(names, &mut found);
        self.add_localized(par, names, &mut found);
        for (name, symbol) in found.iter_mut().filter(|_| !self.pinned.is_empty()) {
            if let (Some(symbol), Some(&(address, _))) = (symbol.as_mut(), self.pinned.get(name)) {
                symbol.value = address;
            }
        }
        found
    }
    /// A previous `globals` query's proof of regular-global provenance for a local name.
    /// `None` leaves unqueried names conservative; false excludes a regular-global origin.
    pub fn localized_provenance(&self, name: &[u8]) -> Option<bool> {
        self.asked.with(|asked| asked.get(name).map(Option::is_some))
    }
    /// The globals of sections the link folded, which its `.symtab` leaves
    /// out: each is where the section its own was folded into is.
    fn add_folded(&self, names: &FxHashSet<&[u8]>, found: &mut FxHashMap<Vec<u8>, Option<Symbol>>) {
        let Some(folds) = self.folds.as_deref().filter(|folds| !folds.names.is_empty()) else {
            return;
        };
        for name in names.iter().filter(|name| !found.contains_key(**name)).copied().collect::<Vec<_>>() {
            if let Some(named) = folds.named(name) {
                let within = |section: &&bald_elf_replace_elf::Section| {
                    section.flags & bald_elf_types::SHF_ALLOC != 0
                        && section.addr <= named.address
                        && named.address - section.addr < section.size.max(1)
                };
                let shndx = self.elf.sections.iter().position(|section| within(&section));
                let shndx = shndx.map_or(u32::from(bald_elf_types::SHN_ABS), |index| index as u32);
                let symbol = Symbol {
                    name: 0,
                    info: named.info,
                    other: named.other,
                    shndx,
                    value: named.address,
                    size: named.size,
                };
                found.insert(name.to_vec(), Some(symbol));
            }
        }
    }

    /// The names the table holds as plain locals that were global in their
    /// objects: the link's records say where each is, and the entry there
    /// of that name is its definition.
    fn add_localized(&self, par: &Par, names: &FxHashSet<&[u8]>, found: &mut FxHashMap<Vec<u8>, Option<Symbol>>) {
        let (Some(resolve), Some(table), Some(symbols)) = (&self.localized, self.symtab, self.symbols(par)) else {
            return;
        };
        // Locked only to pick names and record answers: resolving and reading
        // the imports may run on every core. Overlapping queries record the
        // same answers.
        // A name the image imports is no definition of its own.
        let imported = self.imported.get_or_init(par, |par| self.import_names_in(par));
        let fresh: Vec<&[u8]> = self.asked.with(|asked| {
            (names.iter().copied())
                .filter(|name| !found.contains_key(*name) && !asked.contains_key(*name) && !imported.contains(name))
                .collect()
        });
        let mut answers: Vec<(Vec<u8>, Option<Symbol>)> = fresh.iter().map(|name| (name.to_vec(), None)).collect();
        if !fresh.is_empty() {
            let mut places: FxHashMap<u64, Vec<Vec<u8>>> = FxHashMap::default();
            for (name, address) in resolve(par, &fresh) {
                places.entry(address).or_default().push(name);
            }
            let local = |s: &&Symbol| !places.is_empty() && s.binding() == STB_LOCAL && s.shndx != u32::from(SHN_UNDEF);
            for symbol in symbols.iter().filter(local) {
                let symbol = self.addressed(*symbol);
                let name = places.get(&symbol.value).and_then(|wanted| {
                    let name = self.elf.symbol_name(table, symbol)?;
                    wanted.iter().find(|wanted| wanted.as_slice() == name)
                });
                if let Some(name) = name {
                    answers.push((name.clone(), Some(symbol)));
                }
            }
        }
        self.asked.with(|asked| {
            // In order: a name's placeholder, then its definitions, the last winning.
            for (name, symbol) in answers {
                match symbol {
                    Some(_) => _ = asked.insert(name, symbol),
                    None => _ = asked.entry(name).or_insert(None),
                }
            }
            for name in names {
                if let Some(symbol) = asked.get(*name).copied().flatten().filter(|_| !found.contains_key(*name)) {
                    found.insert(name.to_vec(), Some(symbol));
                }
            }
        });
    }

    /// Every symbol `globals` answers from, with its name.
    pub fn named_globals(&self, par: &bald_par::Par) -> &[(&'a [u8], Symbol)] {
        self.named.get_or_init(par, |par| self.name_globals(par)).as_deref().unwrap_or_default()
    }

    fn name_globals(&self, par: &Par) -> Option<Named<'a>> {
        let symbols = self.symbols(par)?;
        let strings = self.elf.bytes(usize::try_from(self.elf.sections.get(self.symtab?)?.link).ok()?)?;
        let name = |symbol: &Symbol| Some((string(strings, symbol.name)?, self.addressed(*symbol)));
        Some(par.iter(symbols).filter(|symbol| eligible(symbol)).filter_map(name).collect())
    }

    /// `symbol` with a thread-local one's value its address.
    pub fn addressed(&self, mut symbol: Symbol) -> Symbol {
        if symbol.kind() == bald_elf_types::STT_TLS
            && let Some(tls) = self.tls
        {
            symbol.value = tls.start.wrapping_add(symbol.value);
        }
        symbol
    }

    /// The address of each of `names` that names one thread-local symbol of
    /// `.symtab`, local or global.
    pub fn thread_locals(&self, par: &bald_par::Par, names: &FxHashSet<&[u8]>) -> FxHashMap<Vec<u8>, u64> {
        if names.is_empty() {
            return FxHashMap::default();
        }
        let (Some(table), Some(tls)) = (self.symtab, self.tls) else {
            return FxHashMap::default();
        };
        let symbols = self.symbols(par).unwrap_or_default();
        let strings = (self.elf.sections.get(table))
            .and_then(|s| self.elf.bytes(usize::try_from(s.link).ok()?))
            .unwrap_or_default();
        let mut found: FxHashMap<Vec<u8>, Option<u64>> = FxHashMap::default();
        for symbol in symbols.iter().filter(|s| s.kind() == bald_elf_types::STT_TLS) {
            if let Some(name) = string(strings, symbol.name).filter(|n| names.contains(n)) {
                found
                    .entry(name.to_vec())
                    .and_modify(|seen| *seen = None)
                    .or_insert(Some(tls.start.wrapping_add(symbol.value)));
            }
        }
        (found.into_iter()).filter_map(|(name, at)| Some((name, at?))).collect()
    }

    pub fn import_names(&self, par: &bald_par::Par) -> FxHashSet<&'a [u8]> {
        self.imported.get_or_init(par, |par| self.import_names_in(par)).clone()
    }

    fn import_names_in(&self, par: &Par) -> FxHashSet<&'a [u8]> {
        let Some(table) = self.dynsym else {
            return FxHashSet::default();
        };
        let symbols = self.elf.symbols(par, table).unwrap_or_default();
        (symbols.iter().skip(1))
            .filter(|symbol| symbol.shndx == u32::from(SHN_UNDEF))
            .filter_map(|symbol| self.elf.symbol_name(table, *symbol))
            .chain(self.copy_definitions(par).unwrap_or_default().iter().map(|d| d.name))
            .collect()
    }

    /// The names of the definitions `.dynsym` exports that a dynamic
    /// relocation binds: a shared library's own references to them. A
    /// relocation at an address `gone` takes does not count.
    pub fn bound_exports(&self, par: &bald_par::Par, gone: &dyn Fn(u64) -> bool) -> Vec<&'a [u8]> {
        let Some(table) = self.dynsym else {
            return Vec::new();
        };
        self.elf.bound_exports(par, table, self.dynamic_relocations(par), gone)
    }

    /// A miss is conclusive only when the hash table covers the lookup.
    pub fn exported(&self, name: &[u8]) -> Result<Option<usize>, bald_elf_replace_elf::ScanRequired> {
        use bald_elf_replace_elf::ScanRequired;
        let table = self.dynsym.ok_or(ScanRequired)?;
        let symbols = self.elf.bytes(table).ok_or(ScanRequired)?;
        let names = self.elf.bytes(self.elf.sections[table].link as usize).ok_or(ScanRequired)?;
        let hash = self.elf.find(b".gnu.hash").and_then(|i| self.elf.bytes(i)).ok_or(ScanRequired)?;
        bald_elf_replace_elf::hashed(hash, symbols, names, name)
    }

    pub fn imports(&self, par: &bald_par::Par, names: &FxHashSet<&[u8]>) -> FxHashMap<Vec<u8>, Import> {
        self.bound::<false>(par, names)
    }

    /// The names among `names` that a shared library defines and exports
    /// at default visibility: whatever is loaded before it may define them
    /// instead, so its own references to them go through the slots and
    /// procedure linkage entries the loader binds, as those to imports do.
    pub fn preemptible(&self, par: &bald_par::Par, names: &FxHashSet<&[u8]>) -> FxHashMap<Vec<u8>, Import> {
        self.bound::<true>(par, names)
    }

    fn bound<const DEFINED: bool>(&self, par: &Par, names: &FxHashSet<&[u8]>) -> FxHashMap<Vec<u8>, Import> {
        let mut found: FxHashMap<Vec<u8>, Import> = FxHashMap::default();
        if names.is_empty() {
            return found;
        }
        let Some(table) = self.dynsym else {
            return found;
        };
        let strings = self.elf.sections[table].link as usize;
        let (Some(symbols), Some(strings)) = (self.elf.bytes(table), self.elf.bytes(strings)) else {
            return found;
        };
        let count = symbols.len() / bald_elf_replace_elf::SYMBOL_SIZE;
        // By the table the loader reads, where the image has one: each
        // definition by its name, as an import with a canonical linkage
        // entry, and other imports before the first that table hashes. A
        // library exports a hundred thousand; a patch asks this often.
        let hash = self.elf.find(b".gnu.hash").and_then(|index| self.elf.bytes(index));
        let quick: Option<Vec<usize>> = hash.and_then(|hash| {
            let first = if DEFINED { 1 } else { bald_elf_replace_elf::u32_at(hash, 4)? as usize };
            let hashed = names.iter().filter(|_| DEFINED || !self.pie);
            let named = hashed.map(|name| bald_elf_replace_elf::hashed(hash, symbols, strings, name).ok());
            Some((1..count.min(first)).chain(named.collect::<Option<Vec<_>>>()?.into_iter().flatten()).collect())
        });
        let mut by_index = FxHashMap::default();
        for index in quick.unwrap_or_else(|| (1..count).collect()) {
            let Some(symbol) = Symbol::read(symbols, index * bald_elf_replace_elf::SYMBOL_SIZE) else {
                continue;
            };
            let exported = symbol.visibility() == STV_DEFAULT
                && symbol.binding() != STB_LOCAL
                && !matches!(symbol.kind(), bald_elf_types::STT_TLS | bald_elf_types::STT_SECTION);
            if (symbol.shndx != u32::from(SHN_UNDEF)) != DEFINED || DEFINED && !exported {
                continue;
            }
            let Some(name) = bald_elf_replace_elf::string(strings, symbol.name) else {
                continue;
            };
            if names.contains(name) {
                let index = index as u32;
                by_index.insert(index, name);
                found.insert(
                    name.to_vec(),
                    Import {
                        index,
                        address: symbol.value,
                        weak: symbol.binding() == bald_elf_types::STB_WEAK,
                        ..Import::default()
                    },
                );
            }
        }
        let machine = self.machine.unwrap_or(Machine::X86_64);
        let kinds = machine.kinds();
        // Where a GOT slot's relocation is any pointer's (RISC-V), a slot
        // is one in the GOT: a variable that holds the address is the
        // program's to change.
        let table = self.elf.find(b".got").map(|index| self.elf.sections[index]);
        let slot = |rela: &Rela| {
            kinds.glob_dat != kinds.symbolic
                || rela.addend == 0
                    && table.is_some_and(|got| got.addr <= rela.offset && rela.offset - got.addr < got.size)
        };
        for rela in self.dynamic_relocations(par) {
            let Some(name) = by_index.get(&rela.sym) else {
                continue;
            };
            let Some(import) = found.get_mut(*name) else {
                continue;
            };
            if rela.kind == kinds.glob_dat {
                if slot(rela) {
                    import.got = Some(rela.offset);
                }
            } else if rela.kind == kinds.thread_offset {
                import.thread_got = Some(rela.offset);
            } else if rela.kind == kinds.jump_slot {
                import.plt_got = Some(rela.offset);
            }
        }
        // Match the image's self-contained PLT entries to their slots:
        // once, for a shared library has tens of thousands.
        let plt_slots = self.entries.get_or_init(par, |_| {
            let mut plt_slots = FxHashMap::default();
            for name in [b".plt".as_slice(), b".plt.sec", b".plt.got"] {
                let Some(index) = self.elf.find(name) else {
                    continue;
                };
                let section = self.elf.sections[index];
                let Some(bytes) = self.elf.bytes(index) else {
                    continue;
                };
                for (i, entry) in bytes.as_chunks::<16>().0.iter().enumerate() {
                    let at = section.addr + i as u64 * 16;
                    if let Some(slot) = machine.entry_slot(entry, at) {
                        plt_slots.insert(slot, at);
                    }
                }
            }
            plt_slots
        });
        for import in found.values_mut() {
            import.plt = import.plt_got.or(import.got).and_then(|slot| plt_slots.get(&slot).copied());
            // A slot bound on the first call is its own entry's alone.
            if machine.lazy_slots_are_private() {
                import.plt_got = None;
            }
        }
        found.extend(self.copied_imports(par, names).unwrap_or_default());
        found
    }

    /// The version required by an imported dynamic-symbol index.
    pub fn import_version(&self, index: u32) -> Result<Option<&'a [u8]>, String> {
        bald_elf_replace_image_dynamic::import_version(&self.elf, index)
    }

    /// A patch cannot leave stale process properties or stack permissions.
    pub fn check_metadata(&self, object: &Elf<'_>, had: Option<u64>) -> Result<(), MetadataRefusal> {
        bald_elf_replace_notes::check(&self.elf, object, had, &self.properties)
    }
    /// Accept a remerge only when every property payload is unchanged.
    pub fn verify_properties(&mut self, merged: &[(u32, Vec<u8>)]) -> Result<(), String> {
        bald_elf_replace_notes::verify(&self.elf, merged)?;
        self.properties = bald_elf_replace_notes::Verified::Remerged;
        Ok(())
    }

    pub fn properties_verified(&self) -> bool {
        !matches!(self.properties, bald_elf_replace_notes::Verified::Unchecked)
    }
    /// Every current selected object participated, including no-note direct inputs.
    pub fn verify_selected_properties(
        &mut self,
        merged: &[(u32, Vec<u8>)],
        inputs: FxHashSet<(usize, usize)>,
    ) -> Result<(), String> {
        self.verify_properties(merged)?;
        self.properties = bald_elf_replace_notes::Verified::SelectedStatic(inputs);
        Ok(())
    }

    /// The names among `names` that `.dynsym` defines: the image exports them.
    pub fn exports(&self, par: &bald_par::Par, names: &FxHashSet<&[u8]>) -> FxHashSet<Vec<u8>> {
        let Some(longest) = names.iter().map(|name| name.len()).max() else { return FxHashSet::default() };
        let Some(table) = self.dynsym else {
            return FxHashSet::default();
        };
        let Some(strings) = self.elf.bytes(self.elf.sections[table].link as usize) else { return FxHashSet::default() };
        let wanted = |symbol: &Symbol| {
            if symbol.shndx == u32::from(SHN_UNDEF) {
                return None;
            }
            let tail = strings.get(symbol.name as usize..)?;
            // A longer name cannot match, so require a terminator within
            // this prefix. A data-bound query needs at most sixteen bytes.
            let name = string(&tail[..tail.len().min(longest + 1)], 0)?;
            names.contains(name).then(|| name.to_vec())
        };
        let symbols = self.elf.symbols(par, table).unwrap_or_default();
        if symbols.len() < 1 << 16 {
            return symbols.iter().filter_map(wanted).collect();
        }
        par.iter(&symbols).filter_map(wanted).collect()
    }

    /// Every name that `.dynsym` defines.
    pub fn export_names(&self) -> FxHashSet<&'a [u8]> {
        let Some(table) = self.dynsym else { return FxHashSet::default() };
        let strings = self.elf.bytes(self.elf.sections[table].link as usize).unwrap_or_default();
        let symbols = self.elf.bytes(table).unwrap_or_default().chunks_exact(bald_elf_replace_elf::SYMBOL_SIZE);
        let defined = symbols.filter_map(|entry| Symbol::read(entry, 0)).filter(|s| s.shndx != u32::from(SHN_UNDEF));
        defined.filter_map(|symbol| string(strings, symbol.name)).collect()
    }

    /// The records of the `SHT_RELA` sections the dynamic loader reads that
    /// say something of a symbol, of a slot of the global offset table, or
    /// of anything but a plain address: a position-independent image has a
    /// million records that only add the load address to a word of data,
    /// which no patch asks about here (`rela_dyn` reads them all).
    pub fn dynamic_relocations(&self, par: &Par) -> &[Rela] {
        self.relocations.get_or_init(par, |par| {
            let dynsym = self.dynsym.map(|i| i as u32);
            let kinds = self.machine.unwrap_or(Machine::X86_64).kinds();
            let tables =
                [b".got".as_slice(), b".got.plt"].map(|name| self.elf.find(name).map(|i| self.elf.sections[i]));
            let slot = |at: u64| tables.iter().flatten().any(|table| table.addr <= at && at - table.addr < table.size);
            let told = |rela: &Rela| rela.sym != 0 || rela.kind != kinds.relative || slot(rela.offset);
            let mut indirect = Vec::new();
            let mut records = Vec::new();
            for (i, section) in self.elf.sections.iter().enumerate() {
                if section.kind != SHT_RELA || section.flags & bald_elf_types::SHF_ALLOC == 0 {
                    continue;
                }
                let table = self.elf.bytes(i).unwrap_or_default();
                let read = |record: &[u8]| Rela::read(record, 0).filter(told);
                let size = bald_elf_replace_elf::RELA_SIZE;
                let relas: Vec<Rela> = if table.len() < size << 16 {
                    table.chunks_exact(size).filter_map(read).collect()
                } else {
                    par.chunks_exact(table, size).filter_map(read).collect()
                };
                for rela in relas {
                    if rela.kind == kinds.irelative {
                        indirect.push((rela.addend as u64, rela.offset));
                    }
                    if Some(section.link) == dynsym {
                        records.push(rela);
                    }
                }
            }
            indirect.sort_unstable();
            let _ = self.indirect.set(indirect);
            records
        })
    }

    /// Each indirect function's resolver, in order, and the slot startup
    /// fills with what it returns.
    pub fn indirect(&self, par: &Par) -> &[(u64, u64)] {
        self.dynamic_relocations(par);
        self.indirect.get().map_or(&[], Vec::as_slice)
    }

    /// Canonical IFUNC symbols become FUNC/PLT addresses. The loader's
    /// resolver addends retain the ownership of their actual executable code.
    pub fn owns_indirect_resolver(&self, par: &Par, ranges: &[(u64, u64, bool)]) -> bool {
        let resolvers = self.indirect(par);
        ranges.iter().filter(|&&(_, size, executable)| executable && size != 0).any(|&(start, size, _)| {
            let after = resolvers.partition_point(|&(address, _)| address < start);
            resolvers.get(after).is_some_and(|&(address, _)| address < start.saturating_add(size))
        })
    }

    /// The `.rela.dyn` records `DT_RELA` names, as the loader reads them.
    pub fn rela_dyn(&self) -> Option<(u64, Vec<Rela>)> {
        self.rela_dyn_in(None)
    }
    pub fn rela_dyn_in(&self, par: Option<&Par>) -> Option<(u64, Vec<Rela>)> {
        let dynamic = self.dynamic.as_ref()?;
        let (_, address) = dynamic.get(DT_RELA as u64)?;
        let (_, size) = dynamic.get(DT_RELASZ as u64)?;
        let offset = self.elf.offset_of(address)?;
        let bytes = bald_elf_replace_elf::span(self.elf.data, offset, size)?;
        Some((address, Rela::records(par, bytes)?))
    }

    pub fn relative_count(&self) -> Option<u64> {
        Some(self.dynamic.as_ref()?.get(DT_RELACOUNT as u64)?.1)
    }

    pub fn loaded_end(&self) -> u64 {
        self.elf.segments.iter().filter(|s| s.kind == PT_LOAD).map(|s| s.vaddr + s.memsz).max().unwrap_or(0)
    }

    /// The program headers a patch may turn into segments.
    pub fn spare_segments(&self) -> Vec<usize> {
        (0..self.elf.segments.len()).filter(|&i| self.elf.segments[i].kind == PT_NULL).collect()
    }

    pub fn eh_frame_header(&self) -> Option<usize> {
        (0..self.elf.segments.len()).find(|&i| self.elf.segments[i].kind == PT_GNU_EH_FRAME)
    }

    pub fn thunk_size(&self) -> u64 {
        self.machine.map_or(u64::MAX, |machine| machine.thunk_size(self.pads.required()))
    }
}
