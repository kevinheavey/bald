//! Which dynamic relocations stay as the image has them, and what they name
//! once a patch renumbers `.dynsym` or takes an import out of it.
use bald_elf_replace_elf::{RELA_SIZE, Rela, Symbol, Writes};
use bald_elf_replace_image::Image;
use bald_elf_types::{DT_RELA, SHF_ALLOC, SHN_UNDEF, SHT_RELA, STB_GLOBAL};
use bald_par::Par;
use rustc_hash::{FxHashMap, FxHashSet};
use std::cell::{Cell, OnceCell};

/// An index for an entry the patch removed.
pub const GONE: u32 = u32::MAX;

/// Whether a patch can take an import out of the image, once nothing
/// refers to it: an earlier patch added it (`added`), or the loader binds
/// it only through entries a patch can write. It lays out `.rela.dyn`
/// again. An entry elsewhere has its place told to the procedure linkage
/// table, so it stays, and binds another import ([`relocations`]): only a
/// lazily bound slot's may.
pub struct Removable<'a, 'i> {
    par: &'a Par,
    image: &'a Image<'i>,
    added: &'a [Vec<u8>],
    /// How many names were looked for alone.
    asked: Cell<u32>,
    /// The names of `added`, and those of the image that can go.
    all: OnceCell<[FxHashSet<&'a [u8]>; 2]>,
}

impl<'a, 'i: 'a> Removable<'a, 'i> {
    pub fn new(par: &'a Par, image: &'a Image<'i>, added: &'a [Vec<u8>]) -> Self {
        Self { par, image, added, asked: Cell::new(0), all: OnceCell::new() }
    }

    pub fn has(&self, name: &[u8]) -> bool {
        // Most edits ask for a few names or none: less work than a set of all.
        if self.asked.get() < 8 {
            self.asked.set(self.asked.get() + 1);
            return self.added.iter().any(|import| import == name) || self.unbound(|other| other == name).is_some();
        }
        let sets = || [self.added.iter().map(Vec::as_slice).collect(), self.unbound(|_| true).unwrap_or_default()];
        self.all.get_or_init(sets).iter().any(|names| names.contains(name))
    }

    /// The `wanted` imports that the loader binds only through entries a patch can write, if any.
    fn unbound(&self, wanted: impl Fn(&[u8]) -> bool) -> Option<FxHashSet<&'a [u8]>> {
        let image = self.image;
        let table = image.dynsym?;
        let mut found: FxHashMap<&[u8], Option<u32>> = FxHashMap::default();
        for (index, symbol) in image.elf.symbols(self.par, table)?.iter().enumerate().skip(1) {
            if symbol.shndx == u32::from(SHN_UNDEF)
                && let Some(name) = image.elf.symbol_name(table, *symbol)
                && wanted(name)
            {
                // Another version of the name is another symbol, and one with an
                // address is what the program's pointers to it are.
                let plain = symbol.value == 0 && symbol.other == 0;
                found.entry(name).and_modify(|only| *only = None).or_insert(plain.then_some(index as u32));
            }
        }
        let mut free: FxHashSet<u32> = found.values().copied().flatten().collect();
        if free.is_empty() {
            return None;
        }
        let rewritten = image.dynamic.as_ref()?.get(DT_RELA as u64).map(|(_, at)| at);
        let lazy = image.machine?.kinds().jump_slot;
        for (i, section) in image.elf.sections.iter().enumerate() {
            if section.kind != SHT_RELA
                || section.flags & SHF_ALLOC == 0
                || section.link as usize != table
                || Some(section.addr) == rewritten
            {
                continue;
            }
            let bytes = image.elf.bytes(i)?;
            for at in (0..bytes.len() / RELA_SIZE).map(|n| n * RELA_SIZE) {
                let rela = Rela::read(bytes, at)?;
                if rela.kind != lazy {
                    free.remove(&rela.sym);
                }
            }
        }
        found.retain(|_, index| index.is_some_and(|index| free.contains(&index)));
        (!found.is_empty()).then(|| found.into_keys().collect())
    }
}

/// `sym` as `index` renumbers it.
pub fn renumbered(index: &[u32], sym: u32) -> Result<u32, String> {
    match index.get(sym as usize).copied() {
        Some(GONE) | None => Err("a dynamic relocation names an export that goes".into()),
        Some(now) => Ok(now),
    }
}

/// Renumber the symbols of the dynamic relocations that stay where they
/// are; the patch rewrites `.rela.dyn` itself. `gone` is sorted. The procedure linkage table
/// tells the loader an entry by its place, so that of an import that is
/// `gone` stays, though no code calls through its slot any more. It then
/// binds an import the slots of the same table bind already, which the
/// loader does whenever it does the other: on a first call, or at once.
pub fn relocations(
    image: &Image<'_>,
    table: usize,
    (symbols, index, gone): (&[Symbol], &[u32], &[u32]),
    writes: &mut Writes,
) -> Result<(), String> {
    let lazy = image.machine.map(|machine| machine.kinds().jump_slot);
    let rewritten = image.dynamic.as_ref().and_then(|dynamic| dynamic.get(DT_RELA as u64)).map(|(_, at)| at);
    for (i, section) in image.elf.sections.iter().enumerate() {
        if section.kind != SHT_RELA
            || section.flags & SHF_ALLOC == 0
            || section.link as usize != table
            || Some(section.addr) == rewritten
        {
            continue;
        }
        let bytes = image.elf.bytes(i).ok_or("a dynamic relocation table is malformed")?;
        let rows = || (0..bytes.len() / RELA_SIZE).map(|n| n * RELA_SIZE);
        let goes = |rela: &Rela| Some(rela.kind) == lazy && gone.binary_search(&rela.sym).is_ok();
        // One the loader must find in any case, called in the plain way.
        let stays = |rela: &Rela| {
            let symbol = symbols.get(rela.sym as usize);
            let plain =
                symbol.is_some_and(|s| s.shndx == u32::from(SHN_UNDEF) && s.binding() == STB_GLOBAL && s.other == 0);
            Some(rela.kind) == lazy && rela.sym != 0 && !goes(rela) && plain
        };
        let other = std::cell::LazyCell::new(|| rows().filter_map(|at| Rela::read(bytes, at)).find(stays));
        for at in rows() {
            let rela = Rela::read(bytes, at).ok_or("a dynamic relocation is malformed")?;
            let bound = match goes(&rela) {
                true => other.as_ref().ok_or("the image's last lazily bound import goes")?.sym,
                false => rela.sym,
            };
            let sym = renumbered(index, bound)?;
            if sym != rela.sym {
                let info = (u64::from(sym) << 32) | u64::from(rela.kind);
                writes.put(section.offset + at as u64 + 8, info.to_le_bytes().to_vec());
            }
        }
    }
    Ok(())
}
