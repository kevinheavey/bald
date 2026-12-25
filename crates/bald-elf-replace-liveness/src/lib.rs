//! Which sections of the objects that a patch lays out stay.
use bald_elf_replace_eh::Selected;
use bald_elf_replace_image::Image;
use bald_elf_replace_object::Object;
use bald_elf_replace_plan_definitions::{Definitions, Provided};
use bald_par::ParIteratorExt as _;
use rayon::prelude::{IndexedParallelIterator as _, ParallelIterator as _};
use rustc_hash::{FxHashMap, FxHashSet};

/// An object that a patch lays out.
#[derive(Clone, Copy)]
pub struct Input<'a> {
    pub object: &'a Object<'a>,
    /// The proof of the whole static link says already which sections stay.
    pub proved: bool,
    /// For an unchanged object: where the sections are that the image has.
    pub present: Option<&'a FxHashMap<usize, u64>>,
    /// The signatures of the groups that it takes over from other objects.
    pub takes: &'a FxHashSet<Vec<u8>>,
}

/// Which sections stay, and the unwind records of those.
pub type Live = (Vec<bool>, Option<Selected>);
/// Live sections, including definitions used by other changed objects' live sections.
pub fn liveness(
    par: &bald_par::Par,
    objects: &[Input<'_>],
    discarded: Vec<Vec<bool>>,
    definitions: &[Definitions],
    (exports, gc): (Option<&FxHashSet<Vec<u8>>>, bool),
    image: &Image<'_>,
) -> Result<Vec<Live>, String> {
    let pic = image.pie;
    // The complete static GC proof already followed the relocations, and
    // admits only unwind records without additional reachability edges.
    if objects.iter().all(|input| input.proved && input.present.is_none()) {
        return par
            .into_iter(discarded)
            .zip(objects)
            .map_par(|par, (mut live, &Input { object, .. })| {
                for (i, kept) in live.iter_mut().enumerate() {
                    *kept = !*kept && !object.ignored_by_patch(i);
                }
                let eh = object
                    .elf
                    .find(b".eh_frame")
                    .map(|index| {
                        bald_elf_replace_live::select(
                            par,
                            object,
                            index,
                            &|section| live.get(section) == Some(&true),
                            pic,
                        )
                    })
                    .transpose()?;
                Ok((live, eh))
            })
            .collect();
    }
    let mut roots: Vec<Vec<usize>> = Vec::with_capacity(objects.len());
    let mut definers = FxHashMap::default();
    for (k, &Input { object, proved, present, takes }) in objects.iter().enumerate() {
        let mut exported = vec![false; object.elf.sections.len()];
        for (name, &Provided { section, .. }) in &definitions[k].defined {
            exported[section] |= exports.is_some_and(|added| added.contains(name));
            definers.entry(name.as_slice()).or_insert((k, section));
        }
        // A group an unchanged object takes over is kept for its names, which
        // objects the patch leaves alone use.
        let taken = |i: usize| {
            object.group_of[i].is_some_and(|group| takes.contains(object.groups[group].signature))
                && present.is_some_and(|present| !present.contains_key(&i))
        };
        roots.push(
            (0..object.elf.sections.len())
                .filter(|&i| !object.ignored_by_patch(i) && !discarded[k][i])
                .filter(|&i| present.is_none() || taken(i))
                .filter(|&i| {
                    proved
                        || !gc
                        || !definitions[k].pinned_in[i].is_empty()
                        || exported[i]
                        || object.intrinsic_gc_root(i)
                })
                .collect(),
        );
    }
    let uses = |k: usize, section: usize, ask: bald_elf_replace_settle::Ask<'_>| {
        let object = objects[k].object;
        for rela in object.applied_relocations_of(par, section, image.tls_calls) {
            let index = rela.sym as usize;
            if object.symbols.get(index).is_none_or(|symbol| symbol.binding() == bald_elf_types::STB_LOCAL) {
                continue;
            }
            if let Some(&(j, at)) = definers.get(object.symbol_name(index))
                && j != k
                && !objects[j].present.is_some_and(|p| p.contains_key(&at))
            {
                ask(j, at);
            }
        }
    };
    bald_elf_replace_settle::settle(
        par,
        roots,
        &bald_elf_replace_settle::Kept {
            keep: &|par, k, roots| {
                let Input { object, present, .. } = objects[k];
                let present = |section: usize| present.is_some_and(|p| p.contains_key(&section));
                // A global this object's definition of lost to another's keeps that other.
                let follows = |at: usize| {
                    let symbol = object.symbols[at];
                    let local = symbol.binding() == bald_elf_types::STB_LOCAL || !symbol.in_section();
                    local || definitions[k].defined.contains_key(object.symbol_name(at))
                };
                bald_elf_replace_live::with_unwind(
                    par,
                    object,
                    (&discarded[k], &present),
                    roots.to_vec(),
                    &follows,
                    pic,
                )
            },
            sections: &|k| objects[k].object.elf.sections.len(),
            has: &|live: &Live, section| live.0[section],
            uses: &uses,
            whole: &|_, _, _| {},
        },
    )
}
