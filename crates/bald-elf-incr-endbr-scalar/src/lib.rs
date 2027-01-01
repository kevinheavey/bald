use bald_binary_read::endian::{ByteOrder, Le};
use bald_failure::Failure;
pub mod coverage;
mod numeric;
#[cfg(test)]
mod tests;
pub mod writes;
use bald_elf_incr_cet_state::key;
use bald_elf_incr_endbr_codec::{Member, Reference, Targets};
use bald_input_cache_fingerprint::PatchBlobView;
use bald_input_cache_patch::{FieldTarget, FieldWrite, PatchFile, PatchMode};
use bald_input_types::SectionId;
use bald_relink_state_map::Tree;
use numeric::{Scalar, TargetDelta};
use writes::Writes;

fn nonallocated(sections: &[bald_elf_abi::Shdr], offset: u64, width: u64) -> bool {
    let Some(end) = offset.checked_add(width) else {
        return false;
    };
    let mut covered = false;
    for section in sections {
        if section.sh_type == bald_elf_types::SHT_NOBITS {
            continue;
        }
        let Some(section_end) = section.sh_offset.checked_add(section.sh_size) else {
            return false;
        };
        if section.sh_flags & bald_elf_types::SHF_ALLOC != 0 {
            if offset < section_end && section.sh_offset < end {
                return false;
            }
        } else {
            covered |= offset >= section.sh_offset && end <= section_end;
        }
    }
    covered
}
/// Keep a relocation's selected binding and addend together. Retain both
/// operands for the wide displacement check even when their sum wraps.
#[derive(Clone, Copy)]
struct BoundTarget {
    address: u64,
    addend: i64,
}

impl BoundTarget {
    #[inline(always)]
    fn resolve(member: &Member, row: &[u8; 24]) -> Option<Self> {
        let index = Le::get_at::<u32>(row, 12);
        let at = member.bindings.binary_search_by_key(&index, |row| row.index).ok()?;
        Some(Self { address: member.bindings[at].address, addend: Le::get_at::<i64>(row, 16) })
    }

    #[inline(always)]
    fn value(self) -> u64 {
        self.address.wrapping_add_signed(self.addend)
    }

    #[inline(always)]
    fn repair(self, old: Self, scalar: Scalar, field: &[u8], offset: u64) -> Option<Writes> {
        let delta = TargetDelta::between(old, self);
        let (value, changed) = scalar.adjust(field, delta)?;
        Some(if changed {
            Writes::One(FieldWrite {
                output_offset: offset,
                value,
                width: scalar.width() as u8,
                target: FieldTarget::Section,
            })
        } else {
            Writes::Empty
        })
    }
}
fn target(sections: &[bald_elf_abi::Shdr], address: u64, tree: &Tree<'_>) -> Option<Targets> {
    for section in sections {
        if section.sh_flags & bald_elf_types::SHF_EXECINSTR == 0 || section.sh_type == bald_elf_types::SHT_NOBITS {
            continue;
        }
        if address < section.sh_addr || address >= section.sh_addr.checked_add(section.sh_size)? {
            continue;
        }
        let offset = section.sh_offset.checked_add(address - section.sh_addr)?;
        return Targets::from_slice(if tree.get(key(offset))?.is_some() { std::slice::from_ref(&offset) } else { &[] });
    }
    Targets::from_slice(&[])
}
fn overlaps(tree: &Tree<'_>, offset: u64, end: u64) -> Option<bool> {
    Some(!tree.range(key(offset.saturating_sub(3)), key(end))?.is_empty())
}

pub struct Repair {
    pub reference: Reference,
    pub writes: Writes,
}
pub struct Context<'a, 'tree> {
    pub surviving: u8,
    pub loader: Option<bald_elf_incr_loader::View<'a>>,
    pub allocated: bool,
    pub file: &'a PatchFile,
    pub image: &'a [u8],
    pub tree: &'a Tree<'tree>,
    pub headers: &'a (bald_elf_image_headers::Header, Vec<bald_elf_abi::Shdr>),
}
pub fn prepare(
    member: &Member,
    blob: &PatchBlobView<'_>,
    context: Context<'_, '_>,
    reference: Option<&Reference>,
    coordinate: (u32, u32, bool),
    rows: (&[u8], &[u8]),
) -> Option<Repair> {
    let Context { surviving, loader, allocated, file, image, tree, headers } = context;
    let (section, ordinal, executable) = coordinate;
    let (old, new): (&[u8; 24], &[u8; 24]) = (rows.0.try_into().ok()?, rows.1.try_into().ok()?);
    if old[..8] != new[..8] {
        return None;
    }
    let kind = Le::get_at::<u32>(new, 8);
    let old_kind = Le::get_at::<u32>(old, 8);
    let scalar = Scalar::transition(old_kind, kind)?;
    let width = scalar.width();
    // Position-independent absolute pointers can have a separate dynamic
    // relocation addend. Do not change only the image field in that case.
    let dynamic_absolute = matches!(scalar, Scalar::Absolute64 | Scalar::Unsigned32 | Scalar::Signed32)
        && headers.0.file_type != bald_elf_types::ET_EXEC;
    if dynamic_absolute && (headers.0.file_type != bald_elf_types::ET_DYN || allocated && scalar != Scalar::Absolute64)
    {
        return None;
    }
    let previous = BoundTarget::resolve(member, old)?;
    let selected = BoundTarget::resolve(member, new)?;
    let old_targets = if allocated { target(&headers.1, previous.address, tree)? } else { Targets::from_slice(&[])? };
    let targets = if allocated { target(&headers.1, selected.address, tree)? } else { Targets::from_slice(&[])? };
    match reference {
        Some(prior) if !prior.plain || prior.executable != executable || prior.targets != old_targets => {
            return None;
        }
        None if !old_targets.is_empty() => return None,
        _ => {}
    }
    let (output, size) = *blob.jobs.get(&SectionId::from_u32(section))?;
    let relative = Le::get_at::<u64>(old, 0);
    if relative.checked_add(width as u64)? > size {
        return None;
    }
    let offset = output.checked_add(relative)?;
    let end = offset.checked_add(width as u64)?;
    // A nonallocated source can be placed into an allocated output section by
    // a script. Prove the complete physical field outside all allocated output
    // ranges before allowing an absolute repair without loader metadata.
    if dynamic_absolute && !allocated && !nonallocated(&headers.1, offset, width as u64) {
        return None;
    }
    // Numeric repairs initially qualify unchanged contribution bodies. A body
    // rewrite needs a separate post-copy provenance proof, never overlapping
    // generic writes or landing-pad preimages silently.
    if file.outputs().any(|section| {
        section.out_off.is_some_and(|start| {
            let len = match section.mode {
                PatchMode::Resize { slot, .. } => slot,
                PatchMode::FieldWrites { .. } => 0,
                PatchMode::Window { .. } | PatchMode::Gaps { .. } => section.size,
            };
            start < end && start.checked_add(len).is_none_or(|end| offset < end)
        })
    }) {
        return None;
    }
    // A four-byte landing pad overlaps this field exactly when its start
    // lies in [offset - 3, end). Seek that same authenticated interval once
    // instead of repeating a point proof for each byte of every scalar.
    // The upper bound also keeps unrelated later payloads unopened.
    if overlaps(tree, offset, end)? {
        return None;
    }
    let at = usize::try_from(offset).ok()?;
    let field = image.get(at..at.checked_add(width)?)?;
    if dynamic_absolute && allocated {
        let expected = previous.value().to_le_bytes();
        if field.iter().enumerate().any(|(index, byte)| surviving & (1 << index) != 0 && *byte != expected[index]) {
            return None;
        }
    }
    let full_mask = ((1u16 << width) - 1) as u8;
    if surviving & !full_mask != 0 {
        return None;
    }
    let writes = if surviving == 0 {
        Writes::Empty
    } else if surviving != full_mask {
        let place = headers.1.iter().find_map(|s| {
            (s.sh_type != bald_elf_types::SHT_NOBITS && offset >= s.sh_offset && offset - s.sh_offset < s.sh_size)
                .then(|| s.sh_addr.checked_add(offset - s.sh_offset))
                .flatten()
        })?;
        Writes::fragments(
            offset,
            surviving,
            field,
            scalar.encode(previous.value(), place)?.to_le_bytes(),
            scalar.encode(selected.value(), place)?.to_le_bytes(),
        )?
    } else {
        selected.repair(previous, scalar, field, offset)?
    };

    let writes = if dynamic_absolute && allocated {
        let place = headers.1.iter().find_map(|section| {
            (section.sh_flags & bald_elf_types::SHF_ALLOC != 0
                && section.sh_type != bald_elf_types::SHT_NOBITS
                && offset >= section.sh_offset
                && end <= section.sh_offset.checked_add(section.sh_size)?)
            .then(|| section.sh_addr.checked_add(offset - section.sh_offset))
            .flatten()
        })?;
        let site = loader?.get(section, ordinal)?;
        let metadata = bald_elf_incr_loader::repair(site, image, place, previous.value(), selected.value())?;
        writes.with_metadata(metadata.metadata())
    } else {
        writes
    };
    Some(Repair {
        reference: Reference {
            section,
            ordinal,
            targets,
            direct: executable && kind == bald_elf_types::R_X86_64_PLT32,
            plain: true,
            executable,
        },
        writes,
    })
}

pub fn threaded(reference: &Reference, row: &[u8], tree: &Tree<'_>) -> Result<(), Failure> {
    if reference.targets.len() != 1 || Le::get_at::<i64>(row, 16) != -4 {
        return Err(Failure::Unproven);
    }
    let offset = *reference.targets.iter().next().ok_or(Failure::Unproven)?;
    bald_elf_incr_cet_state::Record::decode(&tree.get(key(offset)).ok_or(Failure::Unproven)?.ok_or(Failure::Unproven)?)
        .ok_or(Failure::Unproven)?
        .current
        .raw
        .then_some(())
        .ok_or(Failure::Unproven)
}
