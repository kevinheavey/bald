//! Early checks for edits to initializer arrays and the thread-local template.
use bald_elf_replace::Changed;
use bald_elf_replace_image::Image;
use bald_elf_replace_inputs::Shelf;
use bald_elf_types::{SHF_TLS, SHT_FINI_ARRAY, SHT_INIT_ARRAY, SHT_PREINIT_ARRAY};

fn edited<'a, 'link>(changed: &'a [Changed<'link>]) -> impl Iterator<Item = &'a Changed<'link>> {
    changed.iter().filter(|c| c.old.present.is_none() && c.old.was.is_none())
}
pub(crate) fn check_arrays(image: &Image<'_>, changed: &[Changed<'_>]) -> Result<(), String> {
    edited(changed).try_for_each(|c| arrays(image, c))
}
pub struct TemplateChecked<'a>(pub(super) Vec<Changed<'a>>);
impl<'a> TemplateChecked<'a> {
    pub fn changes(&mut self) -> &mut Vec<Changed<'a>> {
        &mut self.0
    }
}
/// Check the previous link's template backoff once, before planning can
/// record a new attempt and restart with the template's other users.
pub fn template<'a>(changed: Vec<Changed<'a>>, shelf: &Shelf<'_, '_, '_>) -> Result<TemplateChecked<'a>, String> {
    let new = |c: &Changed<'_>| c.old.tls_shape.is_none() && c.old.ranges.is_empty() && c.old.globals.is_empty();
    let reshaped = |c: &Changed<'_>| {
        let has = c.object.elf.sections.iter().any(|section| section.flags & SHF_TLS != 0);
        let shape = bald_elf_replace_tls::shape(&c.object);
        c.old.tls_shape.is_some_and(|had| had != shape) || new(c) && has
    };
    if edited(&changed).any(reshaped) {
        if bald_elf_replace_spaced::Record::of(shelf.context.cache_read().cache_path()).template_waits() {
            return Err("thread-local data changes each thread's block, which was not laid out again last time".into());
        }
        crate::template::few(shelf.loaded, shelf.state)?;
    }
    Ok(TemplateChecked(changed))
}

/// An array of initializers is in the link's order. A changed object's
/// entries go where its entries were: one that had none has no place for
/// its first, and one that has none left leaves a place nothing fills.
fn arrays(image: &Image<'_>, c: &Changed<'_>) -> Result<(), String> {
    for kind in [SHT_INIT_ARRAY, SHT_FINI_ARRAY, SHT_PREINIT_ARRAY] {
        let Some(table) = image.elf.sections.iter().position(|section| section.kind == kind) else {
            continue;
        };
        let (section, name) = (image.elf.sections[table], image.elf.section_name(table).unwrap_or_default());
        let within = |&(at, size, _): &(u64, u64, bool)| {
            size != 0 && at < section.addr.saturating_add(section.size) && section.addr < at.saturating_add(size)
        };
        let had = c.old.replaced().iter().any(within);
        let of_kind = |i: &usize| c.object.elf.sections[*i].kind == kind && c.object.elf.sections[*i].size != 0;
        let mut has = (0..c.object.elf.sections.len()).filter(of_kind);
        // (One in a group may be another object's to keep: the plan tells.)
        if !had && has.clone().any(|i| c.object.group_of[i].is_none()) {
            return Err(format!("{} is ordered by its place in the image", String::from_utf8_lossy(name)));
        }
        if had && has.next().is_none() {
            let name = String::from_utf8_lossy(name);
            return Err(format!("a removed contribution belongs to an ordered output section, {name}"));
        }
    }
    Ok(())
}
