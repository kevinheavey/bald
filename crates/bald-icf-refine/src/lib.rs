mod differences;

use bald_elf_types::Arch;
use bald_icf_relocations::{field, preserved};
use bald_icf_types::target_record::{CompactTarget, TargetContext};
use bald_icf_types::{FdeRef, fde_identity_end, h};
use bald_icf_unwind::{Cand, FdeIndex, Frame};
use bald_input_types::{FileRef, ObjectFile, SectionId};
use bald_reloc_records::Relocations;
use rayon::iter::{IndexedParallelIterator, ParallelIterator};

// A rejected candidate can only equal itself. Sharing one seed would
// put all rejects on a single collision chain and compare every pair.
// Spread their indices across shards, keeping the IDs available to
// other candidates' relocations. Real candidates still compare exactly.
fn initial_seed(index: usize, candidate: Option<&Cand>) -> u64 {
    candidate.map_or_else(|| h(0, index as u64), |c| c.seed)
}

pub fn refine_classes(
    par: &bald_par::Par,
    files: &[FileRef],
    fde_indexes: &[Option<FdeIndex<'_>>],
    candidates: &[Option<Cand>],
    arch: Arch,
    target_context: &TargetContext,
) -> Vec<u32> {
    let dependencies = |i: usize| {
        candidates[i]
            .iter()
            .flat_map(|c| c.targets.iter())
            .filter_map(|t| t.candidate(target_context).map(|(id, _)| id.index()))
    };
    let with_targets =
        |i, seed, classes: &[u32]| dependencies(i).fold(seed, |hash, target| h(hash, u64::from(classes[target])));
    // Foldable targets necessarily have equal structural seeds. Use their
    // low words as the first target classes, so callers of visibly different
    // functions skip the expensive byte and unwind comparisons. Collisions
    // merely defer a split to exact refinement, including on cycles.
    let has_edges = (0..candidates.len()).any(|i| dependencies(i).next().is_some());
    let seed = |i: usize| initial_seed(i, candidates[i].as_ref());
    let coarse = if has_edges {
        par.into_iter(0..candidates.len()).with_min_len(2048).map(|i| seed(i) as u32).collect()
    } else {
        Vec::new()
    };
    let hash = |i| if has_edges { with_targets(i, seed(i), &coarse) } else { seed(i) };
    // Start by comparing exact contents under the coarse target classes.
    // Save differing target IDs during that walk. Only the relationship
    // between those IDs can invalidate a successful comparison later.
    let trace = candidates.len() >= 65_536 && has_edges;
    let equal = |node: usize, first: usize, edges: &mut Vec<differences::Edge>| {
        if node == first {
            return true;
        }
        let (Some(a), Some(b)) = (&candidates[node], &candidates[first]) else { return false };
        candidates_equal(files, fde_indexes, &coarse, arch, (a, b), target_context, |x, y| {
            if trace {
                differences::remember(edges, node, first, x, y);
            }
        })
    };
    let (mut classes, work) = if trace {
        bald_icf_initial::partition_with(par, candidates.len(), hash, equal)
    } else {
        let equal = |a, b| equal(a, b, &mut Vec::new());
        let (classes, _) = if candidates.len() >= 65_536 {
            bald_icf_initial::partition(par, candidates.len(), hash, equal)
        } else {
            bald_icf_partition::partition(par, candidates.len(), hash, equal)
        };
        (classes, Vec::new())
    };
    drop(coarse);
    if !has_edges {
        return classes;
    }
    let hash = |i: usize, classes: &[u32]| with_targets(i, u64::from(classes[i]), classes);
    // Initial equality already established static identity and offsets.
    let same = |a: usize, b: usize, classes: &[u32]| match (&candidates[a], &candidates[b]) {
        (Some(a), Some(b)) => a.targets.iter().zip(&b.targets).all(|(a, b)| {
            if a.same_record(*b) {
                return true;
            }
            match (a.candidate(target_context), b.candidate(target_context)) {
                (Some((a, _)), Some((b, _))) => classes[a.index()] == classes[b.index()],
                _ => true,
            }
        }),
        _ => a == b,
    };
    let rebuild = |node: usize, first: usize, edges: &mut Vec<differences::Edge>| {
        if let (Some(a), Some(b)) = (&candidates[node], &candidates[first]) {
            for (x, y) in a.targets.iter().zip(&b.targets) {
                if !x.same_record(*y)
                    && let (Some((x, _)), Some((y, _))) = (x.candidate(target_context), y.candidate(target_context))
                {
                    differences::remember(edges, node, first, x, y);
                }
            }
        }
    };
    if trace && differences::refine(par, &mut classes, work, hash, same, rebuild) {
        return classes;
    }
    bald_icf_partition::refine_classes(par, classes, dependencies, hash, same)
}

fn streams_equal(
    left: &ObjectFile,
    left_section: SectionId,
    right: &ObjectFile,
    right_section: SectionId,
    arch: Arch,
) -> bool {
    let (Ok(left_bytes), Ok(right_bytes)) =
        (left.section_bytes(left_section.index()), right.section_bytes(right_section.index()))
    else {
        return false;
    };
    let (Ok(left_relas), Ok(right_relas)) =
        (left.relas_for(left_section.index()), right.relas_for(right_section.index()))
    else {
        return false;
    };
    relocated_bytes_equal(arch, (left_bytes, &left_relas), (right_bytes, &right_relas))
}

#[inline]
fn relocated_bytes_equal(
    arch: Arch,
    (left_bytes, left_relas): (&[u8], &Relocations<'_>),
    (right_bytes, right_relas): (&[u8], &Relocations<'_>),
) -> bool {
    if left_bytes.len() != right_bytes.len() || left_relas.len() != right_relas.len() {
        return false;
    }
    // After grouping, most pairs already match byte for byte, including
    // every preserved instruction bit. Check the sites in one pass. Symbol
    // identities and addends are compared through the resolved targets.
    if left_bytes == right_bytes {
        return left_relas.iter().zip(right_relas).all(|(a, b)| a.r_offset == b.r_offset && a.rtype() == b.rtype());
    }
    if left_relas.is_empty() {
        return false;
    }
    // Different input bytes can still match where relocation overwrites them.
    let mut position = 0usize;
    for (left_rela, right_rela) in left_relas.iter().zip(right_relas) {
        if left_rela.r_offset != right_rela.r_offset || left_rela.rtype() != right_rela.rtype() {
            return false;
        }
        let offset = left_rela.r_offset as usize;
        if left_bytes.get(position..offset.min(left_bytes.len()))
            != right_bytes.get(position..offset.min(right_bytes.len()))
        {
            return false;
        }
        if preserved(arch, left_rela.rtype(), left_bytes, offset)
            != preserved(arch, right_rela.rtype(), right_bytes, offset)
        {
            return false;
        }
        position = position.max(offset + field(arch, left_rela.rtype()).0);
    }
    left_bytes.get(position.min(left_bytes.len())..) == right_bytes.get(position.min(right_bytes.len())..)
}

/// The relocations of `relas` inside one record's bytes `start..end`.
fn within(
    relas: bald_reloc_records::Relocations<'_>,
    start: usize,
    end: usize,
) -> impl Iterator<Item = bald_elf_abi::Rela> {
    relas.iter().filter(move |rela| (start..end).contains(&(rela.r_offset as usize)))
}

/// Whether two CFI records are readable and equal once each relocated field
/// is reduced to its offset, type and preserved bits (the candidates'
/// targets compare what the fields point at) and an FDE's pc_begin to its
/// offset into the function. An FDE's length (bytes
/// 0..4, which counts padding), its CIE pointer (4..8, which depends on
/// section layout) and its trailing `DW_CFA_nop` padding are not compared.
/// Compared in place: ICF compares hundreds of thousands of records.
fn cfi_records_equal<const IS_FDE: bool>(
    (left_object, left_index): (&ObjectFile, &FdeIndex<'_>),
    left_fde: &FdeRef,
    left: (u32, u32),
    (right_object, right_index): (&ObjectFile, &FdeIndex<'_>),
    right_fde: &FdeRef,
    right: (u32, u32),
    arch: Arch,
) -> bool {
    // Candidates of one file mostly share a CIE.
    if !IS_FDE && std::ptr::eq(left_object, right_object) && left_fde.eh_shndx == right_fde.eh_shndx && left == right {
        return true;
    }
    let (Ok(left_bytes), Some(left_relas), Ok(right_bytes), Some(right_relas)) = (
        left_object.section_bytes(left_fde.eh_shndx.index()),
        left_index.relocations(left_object, left_fde.eh_shndx),
        right_object.section_bytes(right_fde.eh_shndx.index()),
        right_index.relocations(right_object, right_fde.eh_shndx),
    ) else {
        return false;
    };
    let (left_start, right_start) = (left.0 as usize, right.0 as usize);
    let left_end = (left_start + left.1 as usize).min(left_bytes.len());
    let right_end = (right_start + right.1 as usize).min(right_bytes.len());
    let (Some(left_fields), Some(right_fields)) = (
        left_fde.checked_record_relocations(&left_relas, !IS_FDE),
        right_fde.checked_record_relocations(&right_relas, !IS_FDE),
    ) else {
        return false;
    };
    let mut left_fields = within(left_fields, left_start, left_end);
    let mut right_fields = within(right_fields, right_start, right_end);
    // Offsets from each record's start; relocated fields sit at the same
    // offsets in equal records, so the bytes between them line up.
    let mut position = if IS_FDE { 8 } else { 0 };
    loop {
        let (left_rela, right_rela) = match (left_fields.next(), right_fields.next()) {
            (None, None) => break,
            (Some(left_rela), Some(right_rela)) => (left_rela, right_rela),
            _ => return false,
        };
        let offset = left_rela.r_offset as usize - left_start;
        // pc_begin: where in the function the record starts.
        let anchor = |object: &ObjectFile, rela: &bald_elf_abi::Rela| {
            let symbol = object.symbols.get(rela.sym() as usize)?;
            Some(symbol.st_value.wrapping_add(rela.r_addend as u64))
        };
        if IS_FDE && offset == 8 && anchor(left_object, &left_rela) != anchor(right_object, &right_rela) {
            return false;
        }
        if offset != right_rela.r_offset as usize - right_start
            || left_rela.rtype() != right_rela.rtype()
            || left_bytes.get(left_start + position.min(offset)..left_start + offset)
                != right_bytes.get(right_start + position.min(offset)..right_start + offset)
            || preserved(arch, left_rela.rtype(), left_bytes, left_start + offset)
                != preserved(arch, right_rela.rtype(), right_bytes, right_start + offset)
        {
            return false;
        }
        position = position.max(offset + field(arch, left_rela.rtype()).0);
    }
    let (left_end, right_end) = if IS_FDE {
        (
            fde_identity_end(left_bytes, left_start + position, left_end),
            fde_identity_end(right_bytes, right_start + position, right_end),
        )
    } else {
        (left_end, right_end)
    };
    left_bytes.get((left_start + position).min(left_end)..left_end)
        == right_bytes.get((right_start + position).min(right_end)..right_end)
}

fn targets_equal(classes: &[u32], left: &CompactTarget, right: &CompactTarget, context: &TargetContext) -> bool {
    if left.same_record(*right) {
        return true;
    }
    match (left.candidate(context), right.candidate(context)) {
        (Some((left, left_offset)), Some((right, right_offset))) => {
            classes[left.index()] == classes[right.index()] && left_offset == right_offset
        }
        _ => left.same_static(*right, context),
    }
}

fn candidates_equal(
    files: &[FileRef],
    fde_indexes: &[Option<FdeIndex<'_>>],
    classes: &[u32],
    arch: Arch,
    (left, right): (&Cand, &Cand),
    target_context: &TargetContext,
    mut watch: impl FnMut(bald_icf_types::CandidateId, bald_icf_types::CandidateId),
) -> bool {
    let a = left.frames.section();
    let b = right.frames.section();
    let left_object = &files[a.file().index()];
    let right_object = &files[b.file().index()];
    let left_section = &left_object.sections[a.section().index()];
    let right_section = &right_object.sections[b.section().index()];
    if left_section.sh_size != right_section.sh_size
        || (left_section.sh_flags ^ right_section.sh_flags)
            & !(bald_elf_types::SHF_GROUP | bald_elf_types::SHF_INFO_LINK)
            != 0
        || left.targets.len() != right.targets.len()
        || left.lsda.is_some() != right.lsda.is_some()
    {
        return false;
    }
    if !streams_equal(left_object, a.section(), right_object, b.section(), arch) {
        return false;
    }
    if let (Some(left_lsda), Some(right_lsda)) = (left.lsda, right.lsda)
        && !streams_equal(left_object, left_lsda, right_object, right_lsda, arch)
    {
        return false;
    }
    let Some(((left_index, left_fdes), (right_index, right_fdes))) = left.frames.pair(&right.frames, fde_indexes)
    else {
        return false;
    };
    if left_fdes.len() != right_fdes.len() {
        return false;
    }
    for (left_fde, right_fde) in left_fdes.iter().zip(right_fdes.iter()) {
        // PcOnly is selected solely by relocation counts, offset and
        // kind. A disagreement on that choice already prevents a fold.
        let (left_fde, right_fde) = match (left_fde, right_fde) {
            (Frame::PcOnly(left), Frame::PcOnly(right)) => {
                if left != right {
                    return false;
                }
                continue;
            }
            (Frame::Relocated(left), Frame::Relocated(right)) => (left, right),
            _ => return false,
        };
        if !cfi_records_equal::<true>(
            (left_object, left_index),
            left_fde,
            (left_fde.off, left_fde.len),
            (right_object, right_index),
            right_fde,
            (right_fde.off, right_fde.len),
            arch,
        ) || !cfi_records_equal::<false>(
            (left_object, left_index),
            left_fde,
            (left_fde.cie_off, left_fde.cie_len),
            (right_object, right_index),
            right_fde,
            (right_fde.cie_off, right_fde.cie_len),
            arch,
        ) {
            return false;
        }
    }
    for (a, b) in left.targets.iter().zip(&right.targets) {
        if a.same_record(*b) {
            continue;
        }
        if !targets_equal(classes, a, b, target_context) {
            return false;
        }
        if let (Some((x, _)), Some((y, _))) = (a.candidate(target_context), b.candidate(target_context))
            && x.index() != y.index()
        {
            watch(x, y);
        }
    }
    true
}

#[cfg(test)]
mod tests {
    #[test]
    fn equal_bytes_still_require_the_same_relocation_sites() {
        use bald_elf_abi::Rela;
        use bald_elf_types::{Arch, R_X86_64_32, R_X86_64_PC32};
        use bald_reloc_records::{CompactRela, Relocations};

        let bytes = [0; 8];
        let row = Rela { r_offset: 2, r_info: u64::from(R_X86_64_PC32), r_addend: -4 };
        let rows = [row];
        let left = (&bytes[..], &Relocations::Full(&rows));
        let matches = |data: &[u8], other| {
            let compact = [CompactRela::encode(other).unwrap()];
            super::relocated_bytes_equal(Arch::X86_64, left, (data, &Relocations::Compact(&compact)))
        };
        assert!(matches(&bytes, row));
        assert!(!matches(&bytes, Rela { r_offset: 3, ..row }));
        assert!(!matches(&bytes, Rela { r_info: u64::from(R_X86_64_32), ..row }));
        assert!(!super::relocated_bytes_equal(Arch::X86_64, left, (&bytes, &Relocations::Full(&[]))));
        // The PC32 field is fully overwritten. A difference just past it
        // survives relocation and must keep the sections apart.
        let mut changed = bytes;
        changed[5] = 1;
        assert!(matches(&changed, row));
        changed[6] = 1;
        assert!(!matches(&changed, row));
    }

    #[test]
    fn rejected_candidates_do_not_share_a_collision_chain() {
        let mut seeds: Vec<_> = (0..65_536).map(|id| super::initial_seed(id, None)).collect();
        seeds.sort_unstable();
        assert!(seeds.windows(2).all(|pair| pair[0] != pair[1]));
        // The high byte selects the partition shard.
        assert_ne!(seeds[0] >> 56, seeds[seeds.len() - 1] >> 56);
    }

    #[test]
    fn large_candidate_offsets_follow_class_splits() {
        use super::targets_equal;
        use bald_icf_types::target_record::{CompactTarget, TargetContext};
        use bald_icf_types::{CandidateId, Target};
        let ctx = TargetContext::new([]).unwrap();
        let record = |id, off| CompactTarget::from_view(Target::Cand(CandidateId::from_usize_unchecked(id), off), &ctx);
        for offset in [(1 << 27) - 1, 1 << 27, u64::MAX / 2, 1 << 63, u64::MAX] {
            let a = record(0, offset);
            let b = record(1, offset);
            let other = record(1, offset.wrapping_add(1));
            assert!(targets_equal(&[0, 0], &a, &b, &ctx));
            assert!(!targets_equal(&[0, 1], &a, &b, &ctx));
            assert!(!targets_equal(&[0, 0], &a, &other, &ctx));
            assert!(targets_equal(&[0, 1], &a, &record(0, offset), &ctx));
        }
    }

    #[test]
    fn stable_target_hash_collisions_do_not_mean_equal_targets() {
        use super::targets_equal;
        use bald_icf_types::target_record::{CompactTarget, TargetContext};
        use bald_icf_types::{Target, h};
        let context = TargetContext::new([]).unwrap();
        let record = |value, extra| CompactTarget::from_view(Target::Absolute(value, extra), &context);
        let a = 17;
        let b = 29;
        let addend = h(2, a) ^ h(2, b);
        assert_eq!(h(h(2, a), 0), h(h(2, b), addend));
        assert!(!targets_equal(&[], &record(a, 0), &record(b, addend), &context));
        assert!(targets_equal(&[], &record(a, 0), &record(a, 0), &context));
    }
}
