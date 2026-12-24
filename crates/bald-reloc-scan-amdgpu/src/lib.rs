//! AMDGCN code objects use PC-relative addressing for code and kernel
//! descriptors. Only explicit GOT references or 64-bit pointers can
//! require a loader relocation. There is no PLT or copy relocation.

use anyhow::Result;
use bald_eh_field::EhField;
use bald_elf_abi::Rela;
use bald_elf_amdgpu::{Expr, R_AMDGPU_ABS64, R_AMDGPU_NONE, expression, rtype_name};
use bald_input_types::{FileId, ObjectFile};
use bald_layout_placement::ScanTargets;
use bald_reloc_records::Relocations;
use bald_reloc_scan::{ScanCommonInputs, ScanResult, pic_error};
use bald_reloc_scan_eh::scan_eh_frame;
use bald_reloc_scan_loop::demands::Demands;
use bald_reloc_scan_loop::{FileCx, Ifunc, RelocScan, Site, scan_file};

pub fn scan(
    common: &ScanCommonInputs<'_>,
    file: FileId,
    obj: &ObjectFile,
    placements: ScanTargets<'_>,
) -> Result<ScanResult> {
    scan_file(&mut Amdgpu, common, file, obj, placements)
}

struct Amdgpu;

impl RelocScan for Amdgpu {
    type Class = (Expr, u32);
    type Section<'a> = ();

    const IFUNC: Ifunc = Ifunc::Refuse("AMDGPU");

    #[inline(always)]
    fn section(&self, _: &FileCx<'_>, _: usize, _: &Relocations<'_>) -> Result<()> {
        Ok(())
    }

    #[inline(always)]
    fn classify<const IFUNCS: bool>(&self, cx: &FileCx<'_>, rela: &Rela, _: bool) -> Result<Option<Self::Class>> {
        let kind = rela.rtype();
        match expression(kind) {
            Some(expr) => Ok(Some((expr, kind))),
            None if kind == R_AMDGPU_NONE => Ok(None),
            None => Err(bald_error::unsupported(format!(
                "{}: unsupported input relocation {}",
                cx.obj.name,
                rtype_name(kind)
            ))),
        }
    }

    #[inline(always)]
    fn absolute(&self, (_, kind): Self::Class) -> bool {
        kind == R_AMDGPU_ABS64
    }

    #[inline(always)]
    fn scan(&mut self, (expr, kind): Self::Class, site: &Site<'_>, _: &mut (), out: &mut Demands) -> Result<usize> {
        match expr {
            Expr::GotPc => out.got_address(site),
            Expr::Absolute if kind == R_AMDGPU_ABS64 => out.absolute_word(site),
            Expr::Absolute if site.dso().is_none() => out.absolute_field(site, site.cx.common.pic, rtype_name)?,
            Expr::Pc if site.pc_relative_dso(rtype_name)?.is_none() => {}
            Expr::Absolute | Expr::Pc => {
                return Err(pic_error(
                    rtype_name,
                    site.cx.obj,
                    kind,
                    site.si(),
                    "cannot bind directly to an AMDGPU import",
                ));
            }
        }
        Ok(0)
    }

    #[inline]
    fn eh_frame(&mut self, cx: &FileCx<'_>, shndx: usize, out: &mut Demands) -> Result<()> {
        scan_eh_frame(cx, shndx, out, rtype_name, |kind| match expression(kind) {
            Some(Expr::Absolute) => EhField::Absolute,
            Some(Expr::Pc) => EhField::PcRelative,
            Some(Expr::GotPc) | None => EhField::Other,
        })
    }
}
