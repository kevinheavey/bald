use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_SCN_ALIGN_MASK, IMAGE_SCN_MEM_EXECUTE, IMAGE_SCN_MEM_WRITE, IMAGE_SCN_TYPE_NO_PAD};
use bald_icf_partition::partition;
use bald_parallel_write::UninitVec;
use bald_pe_comdat::Comdat;
use bald_pe_icf_types::{Candidates, Node};
use bald_pe_write_types::InputSectionRef;
use rayon::iter::{IndexedParallelIterator as _, IntoParallelRefIterator as _, ParallelIterator as _};
use rustc_hash::FxHasher;
use std::hash::{Hash, Hasher};
mod retained;
pub fn eligible(object: &CoffObject<'_>, si: usize, role: &Option<Comdat<'_>>) -> bool {
    let chars = object.sections[si].characteristics;
    !(role.is_none() || object.is_droppable_section(si) || chars & IMAGE_SCN_MEM_WRITE != 0)
}

/// Code, unwind metadata and vtables fold regardless of address significance in ICF All.
pub fn ignores_significance(object: &CoffObject<'_>, si: usize, role: &Option<Comdat<'_>>) -> bool {
    object.sections[si].characteristics & IMAGE_SCN_MEM_EXECUTE != 0
        || matches!(object.section_name_at(si), b".pdata" | b".xdata")
        || matches!(role, Some(Comdat::Leader { key, .. }) if key.starts_with(b"??_7") || key.starts_with(b"_ZTV"))
}

pub fn build_reusing<'a>(
    objects: &'a [CoffObject<'a>],
    roles: &[Vec<Option<Comdat<'a>>>],
    kept: &[Vec<bool>],
    unique: Option<&[Vec<bool>]>,
    phase: &mut dyn FnMut(&str),
    reuse: Option<&bald_relink_reuse::Session>,
) -> Option<Candidates<'a>> {
    // Each object's candidates, relocation count and alignment bits in
    // parallel; ids and target ranges follow input order.
    struct Found {
        sections: Vec<usize>,
        targets: usize,
        alignment_and: u32,
        alignment_or: u32,
    }
    let found: Vec<Found> = (objects.par_iter().enumerate())
        .map(|(oi, object)| {
            let sections: Vec<usize> = (0..object.sections.len())
                .filter(|&si| {
                    kept[oi][si] && unique.is_none_or(|unique| !unique[oi][si]) && eligible(object, si, &roles[oi][si])
                })
                .collect();
            let mut found = Found { sections, targets: 0, alignment_and: u32::MAX, alignment_or: 0 };
            for &si in &found.sections {
                let alignment = object.sections[si].characteristics & (IMAGE_SCN_ALIGN_MASK | IMAGE_SCN_TYPE_NO_PAD);
                found.alignment_and &= alignment;
                found.alignment_or |= alignment;
                found.targets =
                    found.targets.checked_add(object.relocs(si).len()).expect("too many PE ICF relocations");
            }
            found
        })
        .collect();
    // Where each object's nodes and targets start.
    let mut starts = Vec::with_capacity(objects.len());
    use bald_pe_icf_types::CandidateId;
    struct Starts {
        node: usize,
        target: usize,
    }
    let (mut node_count, mut target_count) = (0usize, 0usize);
    let mut alignment_and = u32::MAX;
    let mut alignment_or = 0;
    for found in &found {
        starts.push(Starts { node: node_count, target: target_count });
        node_count += found.sections.len();
        target_count = target_count.checked_add(found.targets).expect("too many PE ICF relocations");
        alignment_and &= found.alignment_and;
        alignment_or |= found.alignment_or;
    }
    u32::try_from(node_count).expect("too many PE ICF candidates");
    let mut nodes = UninitVec::new(node_count);
    let writer = nodes.writer();
    let ids: Vec<Vec<CandidateId>> = (objects.par_iter().zip(&found).zip(&starts).enumerate())
        .map(|(oi, ((object, found), &Starts { node: first, mut target }))| {
            let mut ids = vec![CandidateId::ABSENT; object.sections.len()];
            for (at, &si) in (first..).zip(&found.sections) {
                ids[si] = CandidateId::from_index(at);
                let end = target + object.relocs(si).len();
                // SAFETY: each object writes only its own range of node slots,
                // and the ranges cover every slot exactly once.
                unsafe {
                    writer.write(
                        at,
                        Node {
                            input: InputSectionRef::from_indices_unchecked(oi, si),
                            targets: target..end,
                            children: Vec::new(),
                        },
                    )
                };
                target = end;
            }
            ids
        })
        .collect();
    // SAFETY: the objects' ranges together initialized every slot.
    let nodes = unsafe { nodes.assume_init() };
    drop(found);
    if nodes.len() < 2 {
        return None;
    }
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
            object.section_data(header),
        )
    };
    let relocs = |i: usize| {
        let input = nodes[i].input;
        objects[input.object().index()].relocs(input.section().index()).map(|r| (r.virtual_address, r.rtype))
    };
    let seeds: Vec<u64> = nodes
        .par_iter()
        .enumerate()
        .map(|(i, node)| {
            let input = node.input;
            let object = &objects[input.object().index()];
            retained::seed(reuse, object, input.section().index(), || {
                let mut h = FxHasher::default();
                base(i).hash(&mut h);
                for r in relocs(i) {
                    r.hash(&mut h);
                }
                h.finish()
            })
        })
        .collect();
    let (classes, class_count) =
        partition(nodes.len(), |i| seeds[i], |a, b| base(a) == base(b) && relocs(a).eq(relocs(b)));
    phase("pe-icf-base");
    if class_count == nodes.len() {
        return None;
    }
    Some(Candidates { ids, nodes, classes, uniform_alignment: alignment_and == alignment_or })
}
