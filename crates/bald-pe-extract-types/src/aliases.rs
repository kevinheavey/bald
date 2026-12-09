//! The `/ALTERNATENAME`s and COFF weak names of an extraction's objects.
use crate::{ArchiveSymbols, ParsedCoff, names::ArchiveNames};
use anyhow::{Result, bail};
use bald_coff_directive_option::DirectiveOption;
use std::sync::Arc;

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

impl ScannedAliases {
    /// Forget the scans from the first object that is no longer `objects`'.
    pub fn sync(&mut self, objects: &[ParsedCoff<'_>], summaries: &[Arc<ArchiveSymbols>]) {
        let known = self.objects.len().min(objects.len());
        // A summary's weak IDs are interned by the scan that first sees them.
        let stale = |at: usize| {
            self.objects[at] != key(&objects[at])
                || at < self.weak_after.len()
                    && summaries.get(at).is_none_or(|s| !s.weak_indices.is_empty() && s.weak_ids.get().is_none())
        };
        let Some(at) = (0..known).find(|&at| stale(at)).or((known < self.objects.len()).then_some(known)) else {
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
    pub fn scan_alternates(&mut self, objects: &[ParsedCoff<'_>], summaries: &[Arc<ArchiveSymbols>]) -> Result<()> {
        let start = self.alternates_after.len();
        for (at, (object, symbols)) in objects.iter().zip(summaries).enumerate().skip(start) {
            self.note(at, object);
            for value in object.directive_values(DirectiveOption::AlternateName).filter(|_| symbols.alternate_names) {
                let (from, to) = match value.iter().position(|&byte| byte == b'=') {
                    Some(equal) if equal != 0 && equal + 1 != value.len() => (&value[..equal], &value[equal + 1..]),
                    _ => bail!(
                        "{}: /ALTERNATENAME has invalid argument `{}`",
                        object.name,
                        String::from_utf8_lossy(value)
                    ),
                };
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
        objects: &[ParsedCoff<'a>],
        summaries: &[Arc<ArchiveSymbols>],
        names: &mut ArchiveNames<'a>,
    ) {
        let start = self.weak_after.len();
        for (at, (object, symbols)) in objects.iter().zip(summaries).enumerate().skip(start) {
            self.note(at, object);
            let ids = symbols.weak_ids.get_or_init(|| {
                (symbols.weak_indices.iter())
                    .map(|&index| names.intern(object.symbol_name(&object.symbols[index])))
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

/// The names the input objects' weak externals satisfy for lld-link's
/// archive extraction. lld-link pulls no member for a name an object already gives a
/// weak alias, even when another object references it strongly. Only when
/// both the strong reference and the defining archive precede the first weak
/// alias on the command line was the member already queued.
pub fn weak_definitions(
    objects: &[ParsedCoff<'_>],
    summaries: &[Arc<ArchiveSymbols>],
    slots: &[usize],
    reference_slots: &[usize],
    definers: &[Option<(usize, u64)>],
    names: &mut ArchiveNames<'_>,
) -> Vec<usize> {
    // Each weak name's earliest command-line position.
    let mut first_weak: rustc_hash::FxHashMap<usize, usize> = Default::default();
    for ((object, symbols), &slot) in objects.iter().zip(summaries).zip(slots) {
        if symbols.weak_indices.is_empty() {
            continue;
        }
        let ids = symbols.weak_ids.get_or_init(|| {
            (symbols.weak_indices.iter())
                .map(|&index| names.intern(object.symbol_name(&object.symbols[index])))
                .collect()
        });
        for &id in ids {
            first_weak.entry(id).and_modify(|first| *first = (*first).min(slot)).or_insert(slot);
        }
    }
    if first_weak.is_empty() {
        return Vec::new();
    }
    for ((object, symbols), &slot) in objects.iter().zip(summaries).zip(reference_slots) {
        // Members committed before codegen loaded after the command line;
        // their archive slot is not the arrival of their undefineds.
        // A generated object's definitions stand for the original IR, but
        // its newly emitted references arrive after the native weak aliases.
        if object.origin.archive_name_len() != 0 {
            continue;
        }
        for id in &symbols.undefined {
            if let Some(&weak) = first_weak.get(id)
                && let Some((archive, _)) = definers.get(*id).copied().flatten()
                && slot.max(archive) < weak
            {
                first_weak.remove(id);
            }
        }
    }
    first_weak.into_keys().collect()
}
