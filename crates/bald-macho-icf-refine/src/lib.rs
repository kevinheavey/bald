use bald_macho_atoms::Folds;
use bald_macho_input::MachoObject;

use bald_macho_icf_candidates::Candidates;
use bald_macho_icf_types::equality::equivalent;
use bald_macho_icf_types::{RefinementTarget, hash};

pub fn fold(par: &bald_par::Par, objects: &[MachoObject], candidates: Candidates) -> Folds {
    let atoms = candidates.atoms();
    let prepared = candidates.prepared();
    let unwind = candidates.unwind_by_object();
    let mut folds = Folds::of_objects(par, objects.iter().map(|object| object.sections.len()));
    let has_plain = unwind.iter().any(|object| !object.plain.is_empty());
    let coarse = vec![0; atoms.len()];
    let (initial, _) = {
        bald_icf_partition::partition(
            par,
            atoms.len(),
            |i| prepared[i].0,
            |a, b| {
                a == b
                    || equivalent(
                        objects,
                        &coarse,
                        unwind,
                        has_plain,
                        (atoms[a], atoms[b]),
                        (&prepared[a].1, &prepared[b].1),
                    )
            },
        )
    };
    // The exact initial partition is final when every dependency has a
    // static identity. Exception type-info imports commonly take this path.
    let dynamic = prepared
        .iter()
        .any(|(_, targets)| targets.iter().any(|target| matches!(target, RefinementTarget::Candidate(_, _))));
    let classes = if !dynamic {
        initial
    } else {
        bald_icf_partition::refine_classes(
            par,
            initial,
            |i| {
                prepared[i].1.iter().filter_map(|t| match t {
                    RefinementTarget::Candidate(id, _) => Some(*id),
                    RefinementTarget::Local(..)
                    | RefinementTarget::Name(_)
                    | RefinementTarget::Slot(_)
                    | RefinementTarget::Constant(_)
                    | RefinementTarget::Metadata(_)
                    | RefinementTarget::Missing => None,
                })
            },
            |i, classes| {
                prepared[i].1.iter().fold(classes[i] as u64, |h, t| match t {
                    RefinementTarget::Candidate(id, _) => hash(h, classes[*id] as u64),
                    RefinementTarget::Local(..)
                    | RefinementTarget::Name(_)
                    | RefinementTarget::Slot(_)
                    | RefinementTarget::Constant(_)
                    | RefinementTarget::Metadata(_)
                    | RefinementTarget::Missing => h,
                })
            },
            |a, b, classes| {
                prepared[a].1.iter().zip(&prepared[b].1).all(|(a, b)| {
                    match (a, b) {
                        (RefinementTarget::Candidate(a, _), RefinementTarget::Candidate(b, _)) => {
                            classes[*a] == classes[*b]
                        }
                        _ => true, // Static target identities already share an exact partition.
                    }
                })
            },
        )
    };
    use rayon::prelude::*;
    let pairs: Vec<_> = (par.iter(&classes).enumerate())
        .filter(|&(i, &representative)| i != representative as usize)
        .map(|(i, &representative)| (atoms[i], atoms[representative as usize]))
        .collect();
    folds.extend_unique(par, &pairs);
    // Hundreds of thousands of small vectors take one thread long to free.
    par.spawn(move |_| drop(candidates));
    folds
}
