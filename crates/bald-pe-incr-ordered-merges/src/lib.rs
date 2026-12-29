//! Whether an incremental link's output-section merges keep the ordered
//! coordinates its patch state relies on.

use bald_coff::CoffObject;
use bald_coff_types::{
    IMAGE_SCN_ALIGN_MASK, IMAGE_SCN_CNT_CODE, IMAGE_SCN_CNT_UNINITIALIZED_DATA, IMAGE_SCN_MEM_EXECUTE,
};
use bald_pe_write_prepare::Prepared;
use bald_pe_write_types::OutputSectionId;
use rayon::prelude::*;

// A native data registry has an ordered-group proof even when several such
// namespaces share an output. Loader-owned tables and executable storage do
// not gain admission through this path.
fn ordered_registry(
    par: &bald_par::Par,
    prepared: &Prepared<'_>,
    objects: &[CoffObject<'_>],
    name: &[u8],
    target: OutputSectionId,
    owners: &[u32],
) -> bool {
    // Callback rows already carry an ordered proof even with one subsection;
    // the target may also hold ordinary data or reserved capacity.
    let crt = name == b".CRT" && prepared.outsecs[target.index()].name == b".rdata";
    if matches!(name, b".idata" | b".didat" | b".edata" | b".00cfg" | b".pdata" | b".tls")
        || name == b".CRT" && !crt
        || prepared.outsecs[target.index()].chars & IMAGE_SCN_MEM_EXECUTE != 0
    {
        return false;
    }
    // Per object with such a section (`owners`, in order): none outside the
    // registry, its first row's section, and whether another follows.
    let rows = par.iter(owners).map(|&owner| {
        let (object, placements) = (&objects[owner as usize], &prepared.placements[owner as usize]);
        let mut first: Option<(&[u8], bool)> = None;
        for (si, placement) in placements.iter().enumerate().filter(|(_, p)| !p.dropped() && !p.folded) {
            let section = object.section_name_at(si);
            if bald_pe_write_plan::canonical(section) != name {
                continue;
            }
            if placement.out != target
                || object.sections[si].characteristics & (IMAGE_SCN_CNT_CODE | IMAGE_SCN_MEM_EXECUTE) != 0
                || if crt {
                    !bald_coff_types::section_family::is_crt_table(section)
                } else {
                    bald_pe_incr_refs::policy::group_of(section) != Some(name)
                }
            {
                return None;
            }
            let row = first.get_or_insert((section, false));
            row.1 |= row.0 != section;
        }
        Some(first)
    });
    let Some(rows) = rows.collect::<Option<Vec<_>>>() else { return false };
    let mut rows = rows.into_iter().flatten();
    rows.next().is_some_and(|(first, joined)| crt || joined || rows.any(|(other, joined)| joined || other != first))
}

/// Admit generated directories tracked by image coordinates, native ordered
/// registries, and special namespaces renamed into empty storage.
/// Only merged GNU import members have a fallback when a patch would move them.
pub fn ordered_renames(
    par: &bald_par::Par,
    prepared: &Prepared<'_>,
    objects: &[CoffObject<'_>],
    gnu_tables: bool,
) -> bool {
    let mut targets = std::collections::BTreeSet::new();
    // The inputs' canonical section names, gathered once: Debug links have
    // millions of sections, and each merge below would otherwise scan them.
    let names = std::cell::OnceCell::new();
    let names = || names.get_or_init(|| input_names(par, objects));
    for (source, merged) in prepared.merged.iter().enumerate() {
        let Some(merged) = merged else {
            continue;
        };
        let name = prepared.outsecs[source].name.as_slice();
        // These ordinary input aliases are already represented by the
        // recorder's contribution coordinates and `merges` table. Deferring
        // their placement must not disable the native proof that an eager
        // default merge produced (including the empty .bss every object has).
        let target = prepared.outsecs[merged.target.index()].name.as_slice();
        // So are the C runtime's guard pointers, which every MSVC-CRT image
        // merges; a patch never changes an object that contributes them.
        if (name == b".bss" && target == b".data")
            || (name == b".xdata" && target == b".rdata")
            || (name == b".00cfg" && target == b".rdata")
        {
            continue;
        }
        // The runtime lists keep their geometry through the input invariant
        // checks (`bald_pe_incr_refs::policy::runtime_list`), and their
        // sentinels lie outside input-owned slots.
        let list = target == b".rdata"
            && (prepared.symbols.ctor_list.is_some_and(|list| list.out.index() == source)
                || prepared.symbols.dtor_list.is_some_and(|list| list.out.index() == source));
        if list && (gnu_tables || understood_lists(par, prepared, objects, names())) {
            continue;
        }
        // GNU CRT shape changes require script-symbol replay; the ordered
        // proof rejects those edits while retaining ordinary body patches.
        if gnu_tables && target == b".rdata" && name == b".CRT" {
            continue;
        }
        // Image-coordinate proofs cover generated tables without input storage.
        if matches!(name, b".idata" | b".didat" | b".edata") && !names().contains_key(name) {
            continue;
        }
        // GNU import libraries' `.idata$N` members, merged into `.rdata` as
        // lld-link does, keep their contribution coordinates: a patch that
        // changes which members a link selects declines on that dependency.
        if name == b".idata" && target == b".rdata" {
            continue;
        }
        // Ordinary contributions already keep canonical output coordinates,
        // including zero storage following a transitive .data -> .rdata merge.
        if matches!((name, target), (b".rdata", b".text") | (b".data", b".rdata") | (b".bss", b".rdata")) {
            continue;
        }
        if names().get(name).is_some_and(|owners| ordered_registry(par, prepared, objects, name, merged.target, owners))
        {
            continue;
        }
        if !matches!(name, b".tls" | b".CRT")
            || prepared.original_size(merged.target) != 0
            || !targets.insert(merged.target)
        {
            return false;
        }
        if par.iter(&prepared.placements).enumerate().any(|(owner, placements)| {
            placements.iter().enumerate().any(|(si, placement)| {
                !placement.dropped()
                    && placement.out == merged.target
                    && bald_pe_write_plan::canonical(objects[owner].section_name_at(si)) != name
            })
        }) {
            return false;
        }
    }
    true
}

/// Every input section's canonical name, kept or not, with the objects
/// that have a section of that name, in order.
fn input_names<'a>(par: &bald_par::Par, objects: &'a [CoffObject<'a>]) -> rustc_hash::FxHashMap<&'a [u8], Vec<u32>> {
    let mut names = par
        .iter(objects)
        .enumerate()
        .fold(rustc_hash::FxHashMap::<&[u8], Vec<u32>>::default, |mut names, (oi, object)| {
            for si in 0..object.sections.len() {
                let owners = names.entry(bald_pe_write_plan::canonical(object.section_name_at(si))).or_default();
                if owners.last() != Some(&(oi as u32)) {
                    owners.push(oi as u32);
                }
            }
            names
        })
        .reduce(rustc_hash::FxHashMap::default, |mut a, b| {
            for (name, owners) in b {
                a.entry(name).or_default().extend(owners);
            }
            a
        });
    par.iter_mut(&mut names).for_each(|(_, owners)| owners.sort_unstable());
    names
}

/// Whether every input section in LLD's runtime lists is one a patch keeps
/// in its place, with an alignment of its own: BFD's default for an i386
/// section without one is not LLD's, and the invariants do not tell them apart.
fn understood_lists(
    par: &bald_par::Par,
    prepared: &Prepared<'_>,
    objects: &[CoffObject<'_>],
    names: &rustc_hash::FxHashMap<&[u8], Vec<u32>>,
) -> bool {
    let listed = |name: &[u8]| name.starts_with(b".ctor") || name.starts_with(b".dtor");
    let mut owners: Vec<u32> =
        names.iter().filter(|(name, _)| listed(name)).flat_map(|(_, owners)| owners).copied().collect();
    owners.sort_unstable();
    owners.dedup();
    par.iter(&owners).all(|&owner| {
        let (object, placements) = (&objects[owner as usize], &prepared.placements[owner as usize]);
        placements.iter().enumerate().filter(|(_, placement)| !placement.dropped()).all(|(si, _)| {
            let name = object.section_name_at(si);
            let chars = object.sections[si].characteristics;
            !listed(name)
                || bald_pe_incr_refs::policy::runtime_list(name)
                    && chars & (IMAGE_SCN_CNT_CODE | IMAGE_SCN_CNT_UNINITIALIZED_DATA) == 0
                    && !(prepared.i386 && chars & IMAGE_SCN_ALIGN_MASK == 0)
        })
    })
}
