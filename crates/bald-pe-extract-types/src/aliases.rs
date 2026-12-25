//! The `/ALTERNATENAME`s and COFF weak names of an extraction's objects.
use crate::{ArchiveSymbols, ParsedCoff};
use anyhow::{Result, bail};
use bald_coff_directive_option::DirectiveOption;
use bald_pe_archive_names::ArchiveNames;
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
use std::sync::Arc;

/// An object, and the `/ALTERNATENAME` pair it declares.
type Declared<'a> = (usize, Result<(&'a [u8], &'a [u8])>);

type Name = Box<[u8]>;

/// Objects only accumulate within an extraction, and each default-library
/// round replays the last one's, new members aside in the same order, so
/// objects up to the first change are not read again (rescans of all of
/// Chromium's took 23 ms a pass, two passes a round).
#[derive(Clone, Default)]
pub struct ScannedAliases {
    /// Each scanned object's data address and length.
    objects: Vec<(usize, usize)>,
    /// How many `alternates` there were after each object's.
    alternates_after: Vec<usize>,
    /// Each source's first target, in directive order.
    alternates: Vec<(Name, Name)>,
    sources: rustc_hash::FxHashMap<Name, usize>,
    /// How many `weak_order` names there were after each object's.
    weak_after: Vec<usize>,
    weak_order: Vec<usize>,
    weak: rustc_hash::FxHashSet<usize>,
    /// The command line's objects and a restart's state with their definitions marked.
    pub eager_state: Option<(Vec<(usize, usize)>, bald_archive_extract::IdState)>,
}

fn key(object: &ParsedCoff<'_>) -> (usize, usize) {
    (object.data.as_ptr() as usize, object.data.len())
}

/// The two names of an `/ALTERNATENAME` `value` in `object`.
fn alternate<'v>(object: &str, value: &'v [u8]) -> Result<(&'v [u8], &'v [u8])> {
    match value.iter().position(|&byte| byte == b'=') {
        Some(equal) if equal != 0 && equal + 1 != value.len() => Ok((&value[..equal], &value[equal + 1..])),
        _ => bail!("{object}: /ALTERNATENAME has invalid argument `{}`", String::from_utf8_lossy(value)),
    }
}

/// An object, by its bytes, and the weak names it may be the first to have.
type Noted = ((usize, usize), Vec<usize>);

impl ScannedAliases {
    /// Forget the scans from the first object that is no longer `objects`'.
    pub fn sync(&mut self, par: &bald_par::Par, objects: &[ParsedCoff<'_>], summaries: &[Arc<ArchiveSymbols>]) {
        let known = self.objects.len().min(objects.len());
        // A summary's weak IDs are interned by the scan that first sees them.
        let stale = |at: usize| {
            self.objects[at] != key(&objects[at])
                || at < self.weak_after.len()
                    && summaries.get(at).is_none_or(|s| !s.weak_indices.is_empty() && s.weak_ids.get().is_none())
        };
        let Some(at) = par
            .into_iter(0..known)
            .with_min_len(256)
            .find_first(|&at| stale(at))
            .or((known < self.objects.len()).then_some(known))
        else {
            return;
        };
        self.objects.truncate(at);
        if self.alternates_after.len() > at {
            let keep = at.checked_sub(1).map_or(0, |last| self.alternates_after[last]);
            for (from, _) in self.alternates.drain(keep..) {
                self.sources.remove(&from);
            }
            self.alternates_after.truncate(at);
        }
        if self.weak_after.len() > at {
            let keep = at.checked_sub(1).map_or(0, |last| self.weak_after[last]);
            for id in self.weak_order.drain(keep..) {
                self.weak.remove(&id);
            }
            self.weak_after.truncate(at);
        }
    }

    fn note(&mut self, at: usize, object: &ParsedCoff<'_>) {
        if at == self.objects.len() {
            self.objects.push(key(object));
        }
    }

    /// Fold in the `/ALTERNATENAME`s of the objects not yet scanned, as
    /// `coff::alternate_names` reads them.
    pub fn scan_alternates(
        &mut self,
        par: &bald_par::Par,
        objects: &[ParsedCoff<'_>],
        summaries: &[Arc<ArchiveSymbols>],
    ) -> Result<()> {
        const BLOCK: usize = 256;
        let start = self.alternates_after.len();
        // Objects repeat the same few pairs: each block's are read in
        // parallel, and only the first of them kept.
        let rows: Vec<_> = objects.iter().zip(summaries).skip(start).collect();
        let read: Vec<Vec<Declared<'_>>> = (par.chunks(&rows, BLOCK).enumerate())
            .map(|(block, rows)| {
                let mut seen = rustc_hash::FxHashSet::default();
                let mut read = Vec::new();
                for (at, (object, symbols)) in rows.iter().enumerate() {
                    // The summary knows whether there are any: most objects have none.
                    let declares = symbols.alternate_names.then_some(object).into_iter();
                    for value in declares.flat_map(|object| object.directive_values(DirectiveOption::AlternateName)) {
                        if seen.insert(value) {
                            read.push((start + block * BLOCK + at, alternate(&object.name, value)));
                        }
                    }
                }
                read
            })
            .collect();
        let mut read = read.into_iter().flatten().peekable();
        for (at, (object, _)) in rows.into_iter().enumerate() {
            let at = start + at;
            self.note(at, object);
            while let Some((_, pair)) = read.next_if(|&(by, _)| by == at) {
                let (from, to) = pair?;
                match self.sources.get(from) {
                    Some(&previous) if *self.alternates[previous].1 != *to => bail!(
                        "conflicting /ALTERNATENAME for `{}`: `{}` and `{}`",
                        String::from_utf8_lossy(from),
                        String::from_utf8_lossy(&self.alternates[previous].1),
                        String::from_utf8_lossy(to)
                    ),
                    Some(_) => {}
                    None => {
                        self.sources.insert(from.into(), self.alternates.len());
                        self.alternates.push((from.into(), to.into()));
                    }
                }
            }
            self.alternates_after.push(self.alternates.len());
        }
        Ok(())
    }

    /// Fold in the COFF weak names of the objects not yet scanned.
    pub fn scan_weak<'a>(
        &mut self,
        par: &bald_par::Par,
        objects: &[ParsedCoff<'a>],
        summaries: &[Arc<ArchiveSymbols>],
        names: &mut ArchiveNames<'a>,
    ) {
        const BLOCK: usize = 256;
        let start = self.weak_after.len();
        // Most objects have no weak names or repeat others': where all have
        // their IDs, each block's first ones are found in parallel.
        let rows: Vec<_> = objects.iter().zip(summaries).skip(start).collect();
        let known = |(_, symbols): &(&ParsedCoff<'a>, &Arc<ArchiveSymbols>)| {
            symbols.weak_indices.is_empty() || symbols.weak_ids.get().is_some()
        };
        if par.iter(&rows).all(known) {
            let blocks: Vec<Vec<Noted>> = (par.chunks(&rows, BLOCK))
                .map(|rows| {
                    let mut seen = rustc_hash::FxHashSet::default();
                    let mut new = |&id: &usize| seen.insert(id);
                    (rows.iter())
                        .map(|(object, symbols)| {
                            let ids = symbols.weak_ids.get().map_or(&[][..], Vec::as_slice);
                            (key(object), ids.iter().copied().filter(&mut new).collect())
                        })
                        .collect()
                })
                .collect();
            for (at, (object, ids)) in (start..).zip(blocks.into_iter().flatten()) {
                if at == self.objects.len() {
                    self.objects.push(object);
                }
                for id in ids {
                    if self.weak.insert(id) {
                        self.weak_order.push(id);
                    }
                }
                self.weak_after.push(self.weak_order.len());
            }
            return;
        }
        for (at, (object, symbols)) in objects.iter().zip(summaries).enumerate().skip(start) {
            self.note(at, object);
            let ids = symbols.weak_ids.get_or_init(|| {
                (symbols.weak_indices.iter())
                    .map(|&index| names.intern(object.symbol_name(&object.symbols.at(index))))
                    .collect()
            });
            for &id in ids {
                if self.weak.insert(id) {
                    self.weak_order.push(id);
                }
            }
            self.weak_after.push(self.weak_order.len());
        }
    }

    /// Each source's first target, in directive order.
    pub fn alternates(&self) -> Vec<(&[u8], &[u8])> {
        self.alternates.iter().map(|(from, to)| (&**from, &**to)).collect()
    }

    pub fn weak(&self) -> &rustc_hash::FxHashSet<usize> {
        &self.weak
    }
}
