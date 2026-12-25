#![forbid(unsafe_code)]

use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_SCN_ALIGN_MASK, IMAGE_SCN_MEM_EXECUTE, IMAGE_SCN_MEM_WRITE, IMAGE_SCN_TYPE_NO_PAD};
use bald_icf_partition::partition;
use bald_parallel_write::runs;
use bald_pe_comdat::Comdat;
use bald_pe_icf_types::{CandidateId, Candidates, Node};
use bald_pe_write_types::InputSectionRef;
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
pub fn eligible(object: &CoffObject<'_>, si: usize, role: &Option<Comdat>) -> bool {
    let chars = object.sections[si].characteristics;
    !(role.is_none() || object.is_droppable_section(si) || chars & IMAGE_SCN_MEM_WRITE != 0)
}

pub fn build<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    roles: &[Vec<Option<Comdat>>],
    kept: &[Vec<bool>],
    unique: Option<&[Vec<bool>]>,
    phase: &mut dyn FnMut(&str),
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
    // What the relocations are is left to `bald-pe-icf-targets`, which reads
    // those of the sections that have equals here.
    let digests: Vec<u128> = par
        .iter(&nodes)
        .map(|node| digest(&objects[node.input.object().index()], node.input.section().index()))
        .collect();
    let (classes, class_count) = partition(par, nodes.len(), |i| digests[i] as u64, |a, b| digests[a] == digests[b]);
    drop(digests);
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

/// A section's machine, name, attributes but for its alignment, sizes, count of
/// relocations and contents, in 128 bits of XXH3. Sections with equal digests
/// are taken to be equal, as merged strings are: that two others of ten
/// million have one has a probability of about 10^-25. Comparing the contents
/// read all of them once more, a sixth of what folding took.
fn digest(object: &CoffObject<'_>, si: usize) -> u128 {
    let header = &object.sections[si];
    let mut words = [0u8; 48];
    words[..16].copy_from_slice(&twox_hash::XxHash3_128::oneshot(object.section_data(header)).to_le_bytes());
    for (slot, word) in words[16..].as_chunks_mut::<4>().0.iter_mut().zip([
        u32::from(object.header.machine),
        header.characteristics & !(IMAGE_SCN_ALIGN_MASK | IMAGE_SCN_TYPE_NO_PAD),
        header.virtual_size,
        header.size_of_raw_data,
        object.relocs(si).len() as u32,
    ]) {
        slot.copy_from_slice(&word.to_le_bytes());
    }
    let name = object.section_name_at(si);
    if name.len() <= 11 {
        words[36] = name.len() as u8;
        words[37..37 + name.len()].copy_from_slice(name);
        return twox_hash::XxHash3_128::oneshot(&words);
    }
    words[36] = u8::MAX;
    twox_hash::XxHash3_128::oneshot(&[&words[..], name].concat())
}

fn vtable(name: &[u8]) -> bool {
    name.starts_with(b"??_7") || name.starts_with(b"_ZTV")
}

/// Code, unwind metadata and vtables fold regardless of address significance in ICF All.
pub fn ignores_significance(object: &CoffObject<'_>, si: usize, role: &Option<Comdat>) -> bool {
    is_code_or_unwind(object, si) || matches!(role, Some(Comdat::Leader { key, .. }) if vtable(key.name(object)))
}

/// Unwind metadata has a `$` and more in its name on i386: `.xdata$x`.
pub fn is_code_or_unwind(object: &CoffObject<'_>, si: usize) -> bool {
    object.sections[si].characteristics & IMAGE_SCN_MEM_EXECUTE != 0
        || matches!(object.section_name_at(si).split(|&byte| byte == b'$').next(), Some(b".pdata" | b".xdata"))
}

#[cfg(test)]
mod tests {
    use super::digest;
    use bald_coff::CoffObject;
    use bald_coff_types::{IMAGE_SCN_CNT_CODE, IMAGE_SCN_MEM_WRITE, SectionHeader};

    #[test]
    fn digests_differ_in_all_but_alignment() {
        let mut data = vec![0u8; 20 + 64];
        data[..2].copy_from_slice(&0x8664u16.to_le_bytes());
        data[50] = 1;
        let mut object = CoffObject::parse("digests.obj", &data).unwrap();
        let section = |name: &[u8; 8], start: u32, size, characteristics| {
            let mut header = SectionHeader::default();
            (header.name, header.pointer_to_raw_data) = (*name, start);
            (header.size_of_raw_data, header.characteristics) = (size, characteristics);
            header
        };
        for header in [
            section(b".text\0\0\0", 20, 16, IMAGE_SCN_CNT_CODE),
            section(b".text\0\0\0", 60, 16, IMAGE_SCN_CNT_CODE | 0x0050_0000),
            section(b".text$a\0", 20, 16, IMAGE_SCN_CNT_CODE),
            section(b".text\0\0\0", 20, 8, IMAGE_SCN_CNT_CODE),
            section(b".text\0\0\0", 40, 16, IMAGE_SCN_CNT_CODE),
            section(b".text\0\0\0", 20, 16, IMAGE_SCN_CNT_CODE | IMAGE_SCN_MEM_WRITE),
        ] {
            object.sections.push(header);
        }
        let digests: Vec<u128> = (0..6).map(|section| digest(&object, section)).collect();
        assert_eq!(digests[0], digests[1]);
        for at in 2..6 {
            assert!(!digests[..at].contains(&digests[at]), "{at}");
        }
    }
}
