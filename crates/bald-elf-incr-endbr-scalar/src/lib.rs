use bald_binary_read::endian::{ByteOrder, Le};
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
    fn resolve(member: &Member, row: &[u8]) -> Option<Self> {
        let index = Le::read::<u32>(row, 12)?;
        let at = member.bindings.binary_search_by_key(&index, |row| row.index).ok()?;
        Some(Self { address: member.bindings[at].address, addend: Le::read::<i64>(row, 16)? })
    }

    #[inline(always)]
    fn value(self) -> u64 {
        self.address.wrapping_add_signed(self.addend)
    }

    #[inline(always)]
    fn repair(self, old: Self, scalar: Scalar, field: &[u8], offset: u64) -> Option<Writes> {
        let delta = TargetDelta::between(old.address, old.addend, self.address, self.addend);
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
// The Kani fixture compiles the same transition against bounded indexes.
include!("prepare.rs");

pub fn threaded(reference: &Reference, row: &[u8], tree: &Tree<'_>) -> Option<()> {
    if reference.targets.len() != 1 || Le::read::<i64>(row, 16)? != -4 {
        return None;
    }
    let offset = *reference.targets.iter().next()?;
    bald_elf_incr_cet_state::Record::decode(&tree.get(key(offset))??)?.current.raw.then_some(())
}

#[cfg(kani)]
mod proofs;
