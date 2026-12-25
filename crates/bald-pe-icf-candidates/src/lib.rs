#![forbid(unsafe_code)]

use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_SCN_ALIGN_MASK, IMAGE_SCN_MEM_EXECUTE, IMAGE_SCN_MEM_WRITE, IMAGE_SCN_TYPE_NO_PAD};
use bald_icf_partition::partition;
use bald_parallel_write::runs;
use bald_pe_comdat::Comdat;
use bald_pe_icf_types::{CandidateId, Candidates, Node};
use bald_pe_write_types::InputSectionRef;
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
use rustc_hash::FxHasher;
use std::hash::{Hash, Hasher};
mod retained;
pub fn eligible(object: &CoffObject<'_>, si: usize, role: &Option<Comdat<'_>>) -> bool {
    let chars = object.sections[si].characteristics;
    !(role.is_none() || object.is_droppable_section(si) || chars & IMAGE_SCN_MEM_WRITE != 0)
}

pub fn build_reusing<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    roles: &[Vec<Option<Comdat<'a>>>],
    kept: &[Vec<bool>],
    unique: Option<&[Vec<bool>]>,
    phase: &mut dyn FnMut(&str),
    reuse: Option<&bald_relink_reuse::Session>,
) -> Option<Candidates> {
    // Each object's candidates and alignment bits in parallel; ids follow
    // input order.
    struct Found {
        sections: Vec<usize>,
        alignment_and: u32,
        alignment_or: u32,
    }
    let found: Vec<Found> = (par.iter(objects).enumerate())
        .map(|(oi, object)| {
            let mut found = Found { sections: Vec::new(), alignment_and: u32::MAX, alignment_or: 0 };
            for si in 0..object.sections.len() {
                if !kept[oi][si] || unique.is_some_and(|unique| unique[oi][si]) || !eligible(object, si, &roles[oi][si])
                {
                    continue;
                }
                found.sections.push(si);
                let alignment = object.sections[si].characteristics & (IMAGE_SCN_ALIGN_MASK | IMAGE_SCN_TYPE_NO_PAD);
                found.alignment_and &= alignment;
                found.alignment_or |= alignment;
            }
            found
        })
        .collect();
    // Where each object's nodes start.
    let mut starts = Vec::with_capacity(objects.len());
    let mut node_count = 0usize;
    let mut alignment_and = u32::MAX;
    let mut alignment_or = 0;
    for found in &found {
        starts.push(node_count);
        node_count += found.sections.len();
        alignment_and &= found.alignment_and;
        alignment_or |= found.alignment_or;
    }
    let end_node = u32::try_from(node_count).expect("too many PE ICF candidates");
    if node_count < 2 {
        return None;
    }
    let runs = par.iter(&found).enumerate().map(|(oi, found)| {
        let node = move |&si: &usize| Node { input: InputSectionRef::from_indices_unchecked(oi, si), children: 0..0 };
        found.sections.iter().map(node)
    });
    let nodes = runs::collect(runs, |i| starts.get(i).copied().unwrap_or(node_count));
    let base = |i: usize| {
        let input = nodes[i].input;
        let object = &objects[input.object().index()];
        let si = input.section().index();
        let header = &object.sections[si];
        (
            object.header.machine,
            object.section_name_at(si),
            header.characteristics & !(IMAGE_SCN_ALIGN_MASK | IMAGE_SCN_TYPE_NO_PAD),
            header.virtual_size,
            header.size_of_raw_data,
            object.relocs(si).len(),
            object.section_data(header),
        )
    };
    // What the relocations are is left to `bald-pe-icf-targets`, which reads
    // those of the sections that have equals here.
    let seeds: Vec<u64> = par
        .iter(&nodes)
        .enumerate()
        .map(|(i, node)| {
            let input = node.input;
            let object = &objects[input.object().index()];
            retained::seed(reuse, object, input.section(), || {
                let mut h = FxHasher::default();
                base(i).hash(&mut h);
                h.finish()
            })
        })
        .collect();
    let (classes, class_count) = partition(par, nodes.len(), |i| seeds[i], |a, b| base(a) == base(b));
    if class_count == nodes.len() {
        phase("pe-icf-base");
        return None;
    }
    // An all-unique link never needs the per-section index. Allocate
    // it only once we know there are classes to refine.
    let ids: Vec<Vec<CandidateId>> = par
        .iter(objects)
        .zip(&found)
        .zip(&starts)
        .map(|((object, found), &start)| {
            let mut ids = vec![CandidateId::ABSENT; object.sections.len()];
            for ((_, id), &si) in CandidateId::range(start as u32, end_node).zip(&found.sections) {
                ids[si] = id;
            }
            ids
        })
        .collect();
    phase("pe-icf-base");
    Some(Candidates { ids, nodes, classes, uniform_alignment: alignment_and == alignment_or })
}

/// Code, unwind metadata and vtables fold regardless of address significance in ICF All.
pub fn ignores_significance(object: &CoffObject<'_>, si: usize, role: &Option<Comdat<'_>>) -> bool {
    is_code_or_unwind(object, si)
        || matches!(role, Some(Comdat::Leader { key, .. }) if key.starts_with(b"??_7") || key.starts_with(b"_ZTV"))
}

/// Unwind metadata has a `$` and more in its name on i386: `.xdata$x`.
pub fn is_code_or_unwind(object: &CoffObject<'_>, si: usize) -> bool {
    object.sections[si].characteristics & IMAGE_SCN_MEM_EXECUTE != 0
        || matches!(object.section_name_at(si).split(|&byte| byte == b'$').next(), Some(b".pdata" | b".xdata"))
}
