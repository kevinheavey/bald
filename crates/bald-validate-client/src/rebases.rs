//! The ordinary field checker proves each unbiased pointer from its
//! original input. Here require exactly one matching loader adjustment.
use bald_validate_elf::{Elf, ReadError, dynamic::Tables};
use object::elf;
use std::collections::BTreeMap;

pub(super) fn check(
    objects: &[Elf<'_>],
    image: &Elf<'_>,
    view: &mut Tables<'_>,
    address: impl Fn(usize, usize) -> Option<u64>,
) -> Result<usize, ReadError> {
    if image.kind != elf::ET_DYN {
        return Ok(0);
    }
    let mut pointers = BTreeMap::new();
    for (file, obj) in objects.iter().enumerate() {
        for r in obj.relas.iter().filter(|r| r.kind == elf::R_X86_64_64) {
            let Some(base) = address(file, r.section) else { continue };
            let site = base.checked_add(r.offset).ok_or("client pointer overflow")?;
            if obj.sections[r.section].flags & 3 != 3 || !site.is_multiple_of(8) {
                return Err(ReadError::Unsupported("non-writable or unaligned PIE pointer".into()));
            }
            let word = image
                .sections
                .iter()
                .find_map(|s| {
                    if s.flags & 3 != 3 {
                        return None;
                    }
                    let index = usize::try_from(site.checked_sub(s.addr)?).ok()?;
                    s.data.get(index..)?.first_chunk::<8>()
                })
                .ok_or("client pointer outside writable sections")?;
            if pointers.insert(site, u64::from_le_bytes(*word)).is_some() {
                return Err("duplicate client pointer".into());
            }
        }
    }
    let count = pointers.len();
    if count > 0 {
        view.tags.require(elf::DT_RELACOUNT, count as u64)?;
        let rows = view.section(b".rela.dyn").ok_or("missing client relative records")?.data.as_chunks::<24>().0;
        for r in rows.get(..count).ok_or("truncated client relative records")? {
            let word = |at| u64::from_le_bytes(r[at..at + 8].try_into().unwrap());
            if word(8) != u64::from(elf::R_X86_64_RELATIVE) || pointers.remove(&word(0)) != Some(word(16)) {
                return Err("wrong client rebase site or addend".into());
            }
        }
    }
    Ok(count)
}
