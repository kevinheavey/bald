#![forbid(clippy::pub_use)]
use bald_input_types::{GsymMeta, LazyRows, RawInput};
use bald_layout_dyn_common::needed::NeededLibraries;
use rayon::iter::{IndexedParallelIterator, ParallelIterator};
use rustc_hash::FxHashMap;

pub fn annotate<'link>(par: &bald_par::Par, raw: &mut [RawInput<'link>], needed: &NeededLibraries<'link>) {
    annotate_inputs(par, raw, needed, false);
}

/// After plugin discovery, a native link only uses these answers to keep
/// earlier archives closed. The raw and materialized scans both pass the
/// member and DSO ranks through to `ScanOrder::backward` in the seed scan.
pub fn annotate_native<'link>(par: &bald_par::Par, raw: &mut [RawInput<'link>], needed: &NeededLibraries<'link>) {
    annotate_inputs(par, raw, needed, true);
}

fn annotate_inputs<'link>(
    par: &bald_par::Par,
    raw: &mut [RawInput<'link>],
    needed: &NeededLibraries<'link>,
    native: bool,
) {
    // Unconditional command-line definitions already participate in ordinary
    // selection. Only indirect or conditional providers need this extra lookup.
    if needed.libraries.is_empty()
        && raw.iter().all(|input| match input {
            RawInput::Dso(dso) => !dso.as_needed,
            RawInput::Object(_) | RawInput::Lto(_) | RawInput::Member(_) => true,
        })
    {
        return;
    }
    // A member whose rank will be assigned later might come first.
    let mut first = if native { u32::MAX } else { 0 };
    let libraries: Vec<_> = raw
        .iter()
        .filter_map(|input| match input {
            RawInput::Dso(dso) => Some(&**dso),
            RawInput::Member(member) => {
                first = first.min(member.rank);
                None
            }
            RawInput::Object(_) | RawInput::Lto(_) => None,
        })
        .chain(needed.libraries.iter())
        .collect();
    if first == u32::MAX || !libraries.iter().any(|library| !library.needed.is_empty()) {
        return;
    }
    let mut by_name = FxHashMap::default();
    for (index, library) in libraries.iter().enumerate() {
        by_name.entry(library.soname.as_slice()).or_insert(index);
    }
    let dependencies: Vec<Vec<usize>> = libraries
        .iter()
        .map(|library| library.needed.iter().filter_map(|name| by_name.get(name).copied()).collect())
        .collect();
    // Search only as far as a reference needs. Materializing every library's
    // complete closure makes a command line naming a dependency chain quadratic,
    // even when every reference binds directly to the next library.
    let on_line = &libraries[..libraries.len() - needed.libraries.len()];
    // A few imports at the end of the line (often just libc and libgcc)
    // do not justify scanning the archive metadata. Keep walking their
    // dependencies when a later library doesn't need the filter either.
    let last = on_line.iter().filter(|dso| dso.refs.len() >= 128).map(|dso| latest(dso.rank)).max().unwrap_or_default();
    let names = (native && first < last).then(|| EarlierNames::collect(raw, last));
    let resolved: Vec<rustc_hash::FxHashSet<&'link [u8]>> = par
        .iter(on_line)
        .enumerate()
        .map(|(index, library)| {
            if dependencies[index].is_empty() || (library.rank != 0 && library.rank <= first) {
                return Default::default();
            }
            let names = names.as_ref().filter(|names| latest(library.rank) <= names.through);
            let mut visited = vec![0usize; libraries.len()];
            let mut generation = 0usize;
            let mut pending = Vec::new();
            library
                .refs
                .iter()
                .filter(|reference| {
                    reference.kind == bald_dynamic::DsoRefKind::Strong
                        && names.is_none_or(|names| names.may_contain(reference.name))
                })
                .filter_map(|reference| {
                    generation += 1;
                    pending.clear();
                    pending.extend_from_slice(&dependencies[index]);
                    while let Some(dependency) = pending.pop() {
                        if visited[dependency] == generation {
                            continue;
                        }
                        visited[dependency] = generation;
                        if libraries[dependency].definition(reference.name).is_some() {
                            return Some(reference.name);
                        }
                        pending.extend_from_slice(&dependencies[dependency]);
                    }
                    None
                })
                .collect()
        })
        .collect();
    drop(libraries);
    let mut resolved = resolved.into_iter();
    for input in raw {
        if let RawInput::Dso(dso) = input {
            dso.extraction_resolved = resolved.next().unwrap_or_default();
        }
    }
}

/// Copied libraries may not have their scan rank yet. To rule out an
/// earlier provider for one of them, cover every member that could be
/// earlier. ScanOrder::backward compares u32 ranks strictly.
fn latest(rank: u32) -> u32 {
    if rank == 0 { u32::MAX } else { rank }
}

/// One bit per routing sample, including non-definitions. A hit still
/// needs the dependency walk. A miss excludes every earlier member for
/// DSOs up to and including `through`.
struct EarlierNames {
    words: Vec<u64>,
    through: u32,
}

impl EarlierNames {
    const BITS: usize = 1 << 16;

    fn collect(raw: &[RawInput<'_>], mut through: u32) -> Self {
        let mut words = vec![0; Self::BITS / 64];
        // Bound extra work even for archives with millions of symbols.
        let mut remaining = 8192;
        for input in raw {
            let RawInput::Member(member) = input else { continue };
            if member.rank >= through || member.symbols.lazy().is_empty() {
                continue;
            }
            let rows = member.symbols.metadata();
            // Deferred native rows come from the same scan as their names.
            // Ready rows can have partial metadata. A default version can
            // also supply a plain name or a single-@ alias missing here.
            if rows.len() > remaining
                || !matches!(member.symbols.lazy(), LazyRows::Deferred(_))
                || rows[0].flags & GsymMeta::MEMBER_NAMES_HOLD_AT != 0
            {
                // Members at the same rank are never earlier. A lower
                // rank can still appear later in the input slice.
                through = member.rank;
                continue;
            }
            remaining -= rows.len();
            for row in rows {
                let bit = row.h as usize & (Self::BITS - 1);
                words[bit / 64] |= 1u64 << (bit % 64);
            }
        }
        Self { words, through }
    }

    fn may_contain(&self, name: &[u8]) -> bool {
        let bit = bald_input_name::name_bytes_hash(name) as usize & (Self::BITS - 1);
        self.words[bit / 64] & (1u64 << (bit % 64)) != 0
    }
}

#[cfg(test)]
mod tests {
    use super::{EarlierNames, latest};
    use bald_input_types::{LazySym, MemberSymbols, MemberUnit, RawInput};

    fn partial(rank: u32) -> MemberUnit<'static> {
        MemberUnit {
            grouped: false.into(),
            has_deplibs: false,
            name: "lib.a(child.o)",
            archive_name_len: 5,
            rank,
            read_until: Default::default(),
            data: &[],
            symbols: MemberSymbols::checked(&[LazySym::StrongDef(b"child")], &[]),
        }
    }

    #[test]
    fn a_partial_member_limits_which_imports_can_skip_the_walk() {
        let early = partial(4);
        let late = partial(8);
        let raw = [RawInput::Member(&late), RawInput::Member(&early)];
        let names = EarlierNames::collect(&raw, latest(0));
        assert!(!names.may_contain(b"child"));
        // A DSO at the member's rank cannot refer backwards to it.
        assert_eq!(names.through, latest(4));
        assert!(latest(6) > names.through);
        assert!(latest(0) > names.through);
    }

    #[test]
    fn a_member_without_a_rank_might_be_first() {
        let unknown = partial(0);
        let names = EarlierNames::collect(&[RawInput::Member(&unknown)], latest(0));
        assert_eq!(names.through, 0);
        assert!(latest(0) > names.through);
    }
}
