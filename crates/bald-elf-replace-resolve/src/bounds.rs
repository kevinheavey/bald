//! A discontiguous re-placement cannot extend the original text, data or BSS
//! bounds.
use bald_elf_replace_image::Image;
use bald_elf_replace_object::Object;
use bald_elf_replace_plan::{Old, Plan};
use bald_elf_types::{SHF_ALLOC, SHF_EXECINSTR, SHF_TLS, SHF_WRITE, SHT_NOBITS};
use std::cell::OnceCell;

pub(super) fn data_bound(name: &[u8]) -> bool {
    bald_elf_reserved_symbols::DATA_BOUNDS.contains(&name)
}

/// The first of the bounds the image exports that the patch's code or data
/// would lie beyond. A library of the link, one loaded later, or `dlsym` can
/// read them, and nothing the link knows says that none does.
pub(super) fn exported_escape<'a>(
    exported: &'a [Vec<u8>],
    (code, data): (&OnceCell<bool>, &OnceCell<bool>),
    image: &Image<'_>,
    objects: &[(&Object<'_>, &Old)],
    plan: &Plan,
) -> Option<&'a [u8]> {
    exported.iter().map(Vec::as_slice).find(|name| match bald_elf_reserved_symbols::TEXT_ENDS.contains(name) {
        true => *code.get_or_init(|| escaped_code(image, objects, plan)),
        false => *data.get_or_init(|| escaped(image, objects, plan)),
    })
}

/// Whether some code lies outside the sections the image's full link put its
/// code in, which end at `etext`.
pub(super) fn escaped_code(image: &Image<'_>, objects: &[(&Object<'_>, &Old)], plan: &Plan) -> bool {
    let patched = image.elf.find(b".bald.text");
    if patched.is_some_and(|i| image.elf.sections[i].size != 0) {
        return true;
    }
    let code = SHF_ALLOC | SHF_EXECINSTR;
    objects.iter().zip(&plan.objects).any(|((object, _), laid)| {
        object.elf.sections.iter().enumerate().any(|(i, section)| {
            laid.live[i]
                && section.size != 0
                && section.flags & code == code
                && laid.address[i].is_some_and(|address| {
                    !image.elf.sections.iter().enumerate().any(|(k, old)| {
                        Some(k) != patched
                            && old.flags & code == code
                            && old.addr <= address
                            && address
                                .checked_add(section.size)
                                .is_some_and(|end| end <= old.addr.saturating_add(old.size))
                    })
                })
        })
    })
}

/// Called lazily, only when a live relocation actually observes a data bound.
/// Pinned data in its original storage and edits containing only code remain
/// patchable; appended initialized data and BSS cannot share disjoint original
/// ranges with their retained counterparts.
pub(super) fn escaped(image: &Image<'_>, objects: &[(&Object<'_>, &Old)], plan: &Plan) -> bool {
    // A previous bound-free patch can have moved storage before this edit
    // first reads the bounds. Its appended section is outside the old ranges.
    if image.elf.find(b".bald.data").is_some_and(|i| image.elf.sections[i].size != 0) {
        return true;
    }
    objects.iter().zip(&plan.objects).any(|((object, _), laid)| {
        object.elf.sections.iter().enumerate().any(|(i, section)| {
            if !laid.live[i]
                || section.size == 0
                || section.flags & (SHF_ALLOC | SHF_WRITE | SHF_TLS) != SHF_ALLOC | SHF_WRITE
            {
                return false;
            }
            let Some(address) = laid.address[i] else { return false };
            let zeroed = section.kind == SHT_NOBITS || object.section_name(i).starts_with(b".bss");
            !image.elf.sections.iter().any(|old| {
                old.flags & (SHF_ALLOC | SHF_WRITE | SHF_TLS) == SHF_ALLOC | SHF_WRITE
                    && (old.kind == SHT_NOBITS) == zeroed
                    && old.addr <= address
                    && address.checked_add(section.size).is_some_and(|end| end <= old.addr.saturating_add(old.size))
            })
        })
    })
}
