#![forbid(unsafe_code)]

//! The members and names that a PE link's exports reach during extraction.

use anyhow::Result;
use bald_archive_extract::{IdState, SymbolIds as _};
use bald_pe_archive_names::ArchiveNames;
use bald_pe_extract_types::{ArchiveSymbols, ExportRoots, ParsedCoff};
use bald_pe_names::prefixes::Prefixes;
use bald_pe_write_types::{find_mangle_by as find_mangle, lld_decorated};
use rustc_hash::{FxHashMap, FxHashSet};
use std::{borrow::Cow, sync::Arc};

type Member = (usize, u64);

#[derive(Default)]
pub struct Ordered {
    pub ordered: Vec<usize>,
    seen: FxHashSet<usize>,
}
impl Ordered {
    pub fn insert(&mut self, id: usize) -> bool {
        if !self.seen.insert(id) {
            return false;
        }
        self.ordered.push(id);
        true
    }
}

pub struct Candidates<'a, 'data> {
    pub names: &'a mut ArchiveNames<'data>,
    pub index: &'a [Option<(usize, u64)>],
    pub state: &'a mut IdState,
    pub claims: &'a FxHashSet<usize>,
    /// The weak names of all objects read.
    pub weak: &'a FxHashSet<usize>,
    /// The command line's objects.
    pub eager: &'a [Arc<ArchiveSymbols>],
    pub aliases: &'a [(&'a [u8], &'a [u8])],
    /// The members loaded before the late roots, and the entry point's.
    pub early: &'a FxHashSet<Member>,
    pub entry: Option<Member>,
}

/// An export's name and, unless a command-line input declares it, the member that does.
pub type Root<'a> = (usize, Cow<'a, [u8]>, Option<Member>);
fn native(
    (root, target): (usize, &[u8]),
    options: ExportRoots<'_>,
    names: &mut ArchiveNames<'_>,
    known: impl Fn(usize) -> bool,
    missing: &mut FxHashSet<usize>,
    pending: &mut bool,
    // A buffer, and the known names a decorated spelling can match, which are
    // the same for each root.
    (symbol, decorated): (&mut Vec<u8>, &mut Option<Prefixes>),
) -> usize {
    if known(root) || options.i386 && options.msvc && lld_decorated(target, options.mingw) {
        return root;
    }
    symbol.clear();
    if options.i386 {
        symbol.push(b'_');
    }
    symbol.extend_from_slice(target);
    let prefix = if options.i386 {
        let id = names.intern(symbol);
        if known(id) {
            return id;
        }
        missing.insert(id);
        id
    } else {
        root
    };
    if options.msvc || options.i386 && options.fixup {
        let names = &*names;
        let decorated = decorated.get_or_insert_with(|| {
            let known = names.iter().filter(|&(id, name)| name.contains(&b'@') && known(id));
            Prefixes::new(known.map(|(id, _)| id))
        });
        let name = |id| names.name(id).unwrap();
        let found = find_mangle(symbol, options.i386, !options.msvc, |prefix| decorated.first(prefix, name))
            .or_else(|| options.msvc.then(|| decorated.undecorated(symbol, options.i386, name))?);
        if let Some(id) = found {
            return id;
        }
        *pending = true;
    }
    if options.gnu { prefix } else { root }
}

pub fn activate(
    roots: &[Root<'_>],
    options: ExportRoots<'_>,
    candidates: Candidates<'_, '_>,
    missing: &mut FxHashSet<usize>,
    (active, late): (&mut Ordered, &mut FxHashMap<Member, Vec<usize>>),
    pending: &mut bool,
) -> Result<bool> {
    let Candidates { names, index, state, claims, weak, eager, aliases, early, entry } = candidates;
    let aliases: FxHashSet<_> = aliases.iter().map(|&(from, _)| names.intern(from)).collect();
    *pending = false;
    let mut added = false;
    let mut symbol = Vec::new();
    let mut decorated = None;
    for &(root, ref target, by) in roots {
        let id = native(
            (root, target),
            options,
            names,
            |id| {
                state.is_defined(id)
                    || claims.contains(&id)
                    || index.get(id).is_some_and(Option::is_some)
                    || weak.contains(&id)
                    || aliases.contains(&id)
            },
            missing,
            pending,
            (&mut symbol, &mut decorated),
        );
        // A command-line object's weak name keeps libraries out. A member's
        // does only if it loads before the exports are looked up, which the
        // next pass finds out by looking them up at their place.
        if weak.contains(&id) && eager.iter().any(|object| object.additional_defined().contains(&id)) {
            continue;
        }
        let provider = index.get(id).copied().flatten();
        let late_by = by.filter(|by| !early.contains(by));
        if state.is_defined(id) || claims.contains(&id) {
            // Another late root may have loaded this one. The next pass must
            // load it at its place, unless that is where it did.
            let in_place = |member| early.contains(&member) || Some(member) == late_by || Some(member) == entry;
            if provider.is_none_or(in_place) {
                continue;
            }
        }
        if provider.is_none() {
            // No lazy provider: let an export activate a directive alias in
            // this same round, after every export's native root was queued.
            state.reference(id)?;
            missing.insert(id);
        }
        // An alias's fallback may have to come from a library, in another pass.
        if provider.is_some() || aliases.contains(&id) {
            added |= match late_by {
                None => active.insert(id),
                Some(by) => {
                    let ids = late.entry(by).or_default();
                    let new = !ids.contains(&id);
                    if new {
                        ids.push(id);
                    }
                    new
                }
            };
        }
    }
    Ok(added)
}

/// Resolve GNU export spellings before its input-event walk, so even an
/// i386 decorated reference keeps the DEF file's original arrival position.
pub fn gnu(
    roots: &[Root<'_>],
    options: ExportRoots<'_>,
    names: &mut ArchiveNames<'_>,
    index: &[Option<(usize, u64)>],
    objects: &[ParsedCoff<'_>],
    summaries: &[Arc<ArchiveSymbols>],
    (missing, pending): (&mut FxHashSet<usize>, &mut bool),
) -> Vec<usize> {
    if !options.i386 {
        return roots.iter().map(|r| r.0).collect();
    }
    let mut definitions: FxHashSet<_> = summaries.iter().flat_map(|s| s.defined.iter().copied()).collect();
    for (object, symbols) in objects.iter().zip(summaries) {
        definitions
            .extend(symbols.weak_indices.iter().map(|&i| names.intern(object.symbol_name(&object.symbols.at(i)))));
    }
    let mut symbol = Vec::new();
    let mut decorated = None;
    roots
        .iter()
        .map(|(root, target, _)| {
            native(
                (*root, target),
                options,
                names,
                |id| definitions.contains(&id) || index.get(id).is_some_and(Option::is_some),
                missing,
                pending,
                (&mut symbol, &mut decorated),
            )
        })
        .collect()
}
