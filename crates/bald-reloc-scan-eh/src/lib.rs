//! The scan of `.eh_frame` relocations that most ELF targets share.
use anyhow::Result;
use bald_eh_field::EhField;
use bald_got_key::GotEntry;
use bald_input_types::SectionRelocationId;
use bald_layout_types::ImportKind;
use bald_reloc_records::Relocations;
use bald_reloc_scan_loop::{FileCx, Site, demands::Demands};

/// The [`RelocScan::eh_frame`](bald_reloc_scan_loop::RelocScan::eh_frame) targets with a writable `.eh_frame`
/// relocation set share. The frame writer applies these itself and
/// `.eh_frame` is read-only, so none can become a dynamic relocation: as in
/// lld, a PIC output refuses an absolute pointer to anything that moves
/// ("recompile with -fPIC"), and a shared library a PC-relative one to a
/// preemptible symbol; an executable's import gets a canonical PLT entry or
/// a copy. `field` sorts the target's types; `name` names them.
///
/// Only globals are looked at: nearly every relocation names a local (an
/// FDE's function or LSDA), which the frame writer checks as it classifies
/// every field. Sixteen relocations are tested with one compare of their
/// largest `r_info`, whose high half carries the symbol.
///
/// Out of line: inlined into `scan_sections` it slowed the main loop more.
#[inline(never)]
pub fn scan_eh_frame(
    cx: &FileCx<'_>,
    shndx: usize,
    out: &mut Demands,
    name: fn(u32) -> String,
    field: impl Fn(u32) -> EhField,
) -> Result<()> {
    let mut section = EhSection::new(shndx);
    let relas = cx.obj.relas_for(shndx)?;
    // With LLD only global references require a dynamic scan. Every
    // relocation in the checked run refers to a local definition.
    if cx.common.lld && cx.obj.local_frames.is_some_and(|run| run.all_local(shndx, &relas, cx.obj.first_global)) {
        return Ok(());
    }
    // Below this, `r_info` names a local symbol.
    let first_global = (cx.obj.first_global as u64) << 32;
    let mut scan = |range: std::ops::Range<usize>| -> Result<()> {
        for index in range {
            if relas.at(index).r_info >= first_global
                || cx.common.pic
                    && !cx.common.lld
                    && bald_eh_frame_policy::absolute_cfi(cx.obj.e_machine, relas.at(index).rtype())
            {
                let field = field(relas.at(index).rtype());
                section.relocation(cx, &relas, index, field, name, out)?;
            }
        }
        Ok(())
    };
    let chunks = relas.len() / 16;
    for chunk in 0..chunks {
        let rela = relas.slice(chunk * 16..(chunk + 1) * 16);
        let largest = rela.iter().fold(0, |largest, rela| largest.max(rela.r_info));
        if largest >= first_global
            || cx.common.pic
                && !cx.common.lld
                && rela.iter().any(|r| bald_eh_frame_policy::absolute_cfi(cx.obj.e_machine, r.rtype()))
        {
            scan(chunk * 16..(chunk + 1) * 16)?;
        }
    }
    scan(chunks * 16..relas.len())
}

/// Keep lazy conversion decisions attached to their input section. Scanners may still skip batches
/// before visiting a site.
pub struct EhSection {
    shndx: usize,
    relative_fields: bald_eh_frame_policy::ConvertedFields,
}
impl EhSection {
    #[inline]
    pub fn new(shndx: usize) -> Self {
        Self { shndx, relative_fields: bald_eh_frame_policy::ConvertedFields::new(shndx) }
    }

    /// One relocation of the section's table `relas` that may need something. See [`scan_eh_frame`].
    #[cold]
    #[inline(never)]
    pub fn relocation(
        &mut self,
        cx: &FileCx<'_>,
        relas: &Relocations<'_>,
        index: usize,
        field: EhField,
        name: fn(u32) -> String,
        out: &mut Demands,
    ) -> Result<()> {
        let shndx = self.shndx;
        let site = Site { cx, shndx, relas, index, rela: &relas.at(index), alloc: true };
        match field {
            EhField::Indirect if site.dso().is_some() => {
                if site.rela.r_addend == 0 {
                    out.got_address(&site);
                } else {
                    let id = SectionRelocationId::from_usize_unchecked(shndx, index);
                    out.got.push(GotEntry::AddrAt(cx.file, id));
                    if let Some(global) = site.interposable() {
                        out.import(global, ImportKind::Got);
                    }
                }
                Ok(())
            }
            EhField::Absolute | EhField::Indirect => {
                let common = cx.common;
                let pic = common.pic
                    && (common.lld
                        || !self.relative_fields.contains(
                            cx.obj,
                            *site.rela,
                            common.resolution,
                            common.resolution.file_globals[cx.file.index()],
                        )?);
                if pic && !cx.common.lld && bald_eh_frame_policy::absolute_cfi(cx.obj.e_machine, site.rtype()) {
                    if site.moves() || site.interposable().is_some() {
                        out.absolute.push(SectionRelocationId::from_usize_unchecked(shndx, index));
                        out.absolute_word(&site);
                    }
                    return Ok(());
                }
                out.absolute_field(&site, pic, name)
            }
            EhField::PcRelative => out.pc_relative(&site, name),
            EhField::Other => Ok(()),
        }
    }
}
