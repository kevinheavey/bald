//! Inputs parsed as they are loaded.
//!
//! Mapping files takes a lock of the process, for which most workers of a
//! large link would wait: they parse what is mapped meanwhile.

use bald_coff as coff;
use bald_coff_archive as coff_archive;
use bald_pe_archive_names::Hashed;
use bald_pe_symbol_plan::SymbolPlan;
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
use rustc_hash::FxHashMap;

/// An archive's index, its order, and its members.
pub type Indexed<'a> = (coff_archive::SymbolIndex<'a>, coff_archive::Traversal, coff_archive::Members<'a>);

/// A symbol plan, and what its names' bytes are read for.
type Planned<'a> = (SymbolPlan<'a>, Vec<Hashed>);

/// By where their bytes are. A malformed input is not here, nor one whose
/// bytes the link replaced: it is parsed in its turn.
type Store<T> = Vec<bald_par::Mutex<FxHashMap<(usize, usize), T>>>;

pub struct Loaded<'a> {
    objects: Store<Box<coff::CoffObject<'a>>>,
    pub(crate) plans: Plans<'a>,
    archives: Store<(Indexed<'a>, Vec<Hashed>)>,
}

/// The symbol plans of objects parsed as they were loaded.
pub struct Plans<'a>(Store<Planned<'a>>);

fn store<T>() -> Store<T> {
    (0..64).map(|_| bald_par::Mutex::default()).collect()
}

fn shard<'s, T>(store: &'s Store<T>, data: &[u8]) -> &'s bald_par::Mutex<FxHashMap<(usize, usize), T>> {
    let address = data.as_ptr() as usize as u64;
    &store[(address.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 58) as usize]
}

fn keep<T: Send>(store: &Store<T>, data: &[u8], value: T) {
    shard(store, data).with(|shard| shard.insert((data.as_ptr() as usize, data.len()), value));
}

fn take<T: Send>(store: &Store<T>, data: &[u8]) -> Option<T> {
    shard(store, data).with(|shard| shard.remove(&(data.as_ptr() as usize, data.len())))
}

impl Default for Plans<'_> {
    fn default() -> Self {
        Self(store())
    }
}

impl Default for Loaded<'_> {
    fn default() -> Self {
        Self { objects: store(), plans: Plans::default(), archives: store() }
    }
}

impl<'a> Plans<'a> {
    /// `object`'s, unless a symbol has changed since.
    pub fn take(&self, object: &coff::CoffObject<'a>) -> Option<Planned<'a>> {
        take(&self.0, object.data).filter(|_| object.symbols.comdats().is_some())
    }
}

impl<'a> Loaded<'a> {
    /// Parse `data`, of an lld-link command, if it is a COFF object or an
    /// archive.
    pub fn parse(&self, par: &bald_par::Par, data: &'a [u8]) {
        if coff::is_coff(data) {
            let Ok(object) = coff::CoffObject::parse("", data) else { return };
            let plan = SymbolPlan::new(&object, false);
            let hashed = plan.names.iter().map(|name| Hashed::new(name)).collect();
            keep(&self.plans.0, data, (plan, hashed));
            keep(&self.objects, data, Box::new(object));
        } else if coff_archive::is_archive(data) {
            let Ok(archive) = coff_archive::Archive::parse_index(par, data) else { return };
            let hashed = par.iter(&archive.0).with_min_len(1024).map(|(name, _)| Hashed::new(name)).collect();
            keep(&self.archives, data, (archive, hashed));
        }
    }

    /// The object that `data` is, called `name`.
    pub fn object(&self, name: String, data: &'a [u8]) -> bald_error_core::Result<coff::CoffObject<'a>> {
        if let Some(mut object) = take(&self.objects, data) {
            object.name = name;
            return Ok(*object);
        }
        coff::CoffObject::parse(name, data)
    }

    /// The archive that `data` is, with what its index's names are read for.
    pub fn archive(&self, data: &'a [u8]) -> Option<(Indexed<'a>, Vec<Hashed>)> {
        take(&self.archives, data)
    }
}
