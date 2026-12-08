//! Cold x86 relocation diagnostics; scalar arguments keep site records out of hot loops.
use anyhow::Result;
use bald_elf_x86_64::rtype_name;
use bald_input_types::ObjectFile;
use bald_output_apply_types::RelocationLayout;
#[inline(always)]
pub fn range_error<const INSPECT: bool>(
    layout: &RelocationLayout<'_, '_>,
    obj: &ObjectFile<'_>,
    (rtype, sym_idx, shndx, offset): (u32, usize, usize, u64),
    what: &str,
) -> Result<()> {
    if INSPECT {
        report_range_error(layout, obj, rtype, sym_idx, shndx, offset, what)
    } else {
        Err(located_reloc_err(obj, rtype, sym_idx, shndx, offset, what))
    }
}
#[cold]
#[inline(never)]
fn report_range_error(
    layout: &RelocationLayout<'_, '_>,
    obj: &ObjectFile<'_>,
    rtype: u32,
    sym_idx: usize,
    shndx: usize,
    offset: u64,
    what: &str,
) -> Result<()> {
    let error = located_reloc_err(obj, rtype, sym_idx, shndx, offset, what);
    bald_elf_error_policy::report(layout.report_errors, layout.lld, error)
}
/// [`reloc_err`] naming the section and offset, as `objdump -r` lists the
/// relocation (GNU ld PR 10957).
#[cold]
#[inline(never)]
fn located_reloc_err(
    obj: &ObjectFile,
    rtype: u32,
    sym_idx: usize,
    shndx: usize,
    offset: u64,
    what: &str,
) -> anyhow::Error {
    let section = obj.sections.get(shndx).map_or(&b""[..], |shdr| obj.section_name(shdr));
    bald_error::implementation::message(format!(
        "{}:({}+{offset:#x}): relocation {} against `{}` {}",
        obj.name,
        String::from_utf8_lossy(section),
        rtype_name(rtype),
        obj.sym_display_name(sym_idx),
        what
    ))
}

#[cold]
#[inline(never)]
pub fn reloc_err(obj: &ObjectFile, rtype: u32, sym_idx: usize, what: &str) -> anyhow::Error {
    bald_error::implementation::message(format!(
        "{}: relocation {} against `{}` {}",
        obj.name,
        rtype_name(rtype),
        obj.sym_display_name(sym_idx),
        what
    ))
}
#[cold]
#[inline(never)]
pub fn unsupported_relocation(name: &str, rtype: u32) -> anyhow::Error {
    bald_error::unsupported(format!("{name}: unsupported relocation {}", rtype_name(rtype)))
}
