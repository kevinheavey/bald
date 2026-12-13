//! The ordinary field checker proves each unbiased pointer from its
//! original input. Here require exactly one matching loader adjustment.
use bald_validate_elf::{Elf, ReadError, dynamic::Tables};
use bald_validate_pie::{Mode, Rebases};
use object::elf;

pub(super) fn check(
    objects: &[Elf<'_>],
    image: &Elf<'_>,
    view: &mut Tables<'_>,
    address: impl Fn(usize, usize) -> Option<u64>,
    mode: Mode,
) -> Result<(usize, usize), ReadError> {
    if image.kind != elf::ET_DYN {
        if mode == Mode::Relr || view.section(b".relr.dyn").is_some() {
            return Err("unexpected packed relocations in fixed executable".into());
        }
        return Ok((0, 0));
    }
    let mut pointers = Rebases::new(mode);
    for (file, obj) in objects.iter().enumerate() {
        for r in obj.relas.iter().filter(|r| r.kind == elf::R_X86_64_64) {
            let Some(base) = address(file, r.section) else { continue };
            let source = obj.sections.get(r.section).ok_or("missing client relocation source")?;
            pointers.insert(source, base, r, image)?;
        }
    }
    pointers.check_client(view)
}
