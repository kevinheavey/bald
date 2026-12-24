pub mod tls_models;
use anyhow::{Result, bail};
use bald_elf_abi::Rela;
use bald_elf_types::{
    R_X86_64_8, R_X86_64_16, R_X86_64_32, R_X86_64_32S, R_X86_64_64, R_X86_64_CODE_4_GOTPC32_TLSDESC,
    R_X86_64_CODE_4_GOTPCRELX, R_X86_64_CODE_4_GOTTPOFF, R_X86_64_CODE_5_GOTPC32_TLSDESC, R_X86_64_CODE_5_GOTPCRELX,
    R_X86_64_CODE_5_GOTTPOFF, R_X86_64_CODE_6_GOTPC32_TLSDESC, R_X86_64_CODE_6_GOTPCRELX, R_X86_64_CODE_6_GOTTPOFF,
    R_X86_64_DTPOFF32, R_X86_64_DTPOFF64, R_X86_64_GOT32, R_X86_64_GOT64, R_X86_64_GOTOFF64, R_X86_64_GOTPC32,
    R_X86_64_GOTPC32_TLSDESC, R_X86_64_GOTPC64, R_X86_64_GOTPCREL, R_X86_64_GOTPCREL64, R_X86_64_GOTPCRELX,
    R_X86_64_GOTPLT64, R_X86_64_GOTTPOFF, R_X86_64_NONE, R_X86_64_PC8, R_X86_64_PC16, R_X86_64_PC32, R_X86_64_PC64,
    R_X86_64_PLT32, R_X86_64_PLTOFF64, R_X86_64_REX_GOTPCRELX, R_X86_64_TLSDESC_CALL, R_X86_64_TLSGD, R_X86_64_TLSLD,
    R_X86_64_TPOFF32, R_X86_64_TPOFF64, SHF_EXECINSTR, SHF_WRITE, STT_FILE,
};
use bald_elf_x86_64::rtype_name;
use bald_got_key::{GotEntry, GotTarget};
use bald_input_types::{FileId, GlobalId, InputSymbolId, ObjectFile, SectionRelocationId, SymbolId};
use bald_layout_placement::ScanTargets;
use bald_layout_types::ImportKind;
use bald_reloc_records::Relocations;
use bald_reloc_scan::x86_errors::{local_relative, shared_local_exec, symbol_name, unsupported_relocation};
use bald_reloc_scan::{
    GF_BASE_REL, GF_DYNAMIC, GF_INTERPOSABLE, GF_UNDEFINED_WEAK, ScanCommonInputs, ScanResult, X86ScanOptions,
    absolute_global, absolute_pc_error, dynamic_pc32, gotpcrel_relaxable, gottpoff_relaxable, local_zero_weak,
    nocopy_object_word, pic_error, target_of, tlsdesc_relaxable, tlsgd_form, tlsld_form,
};
use bald_reloc_scan_loop::demands::Demands;
use bald_reloc_scan_loop::{FileCx, RelocScan, Site, scan_sections};
use bald_reloc_scan_split::split_sections;
use bald_reloc_scan_x86_64_classes::{
    RC_ABS64, RC_FULL, RC_KNOWN, RC_PIE_ABS, RC_SYMBOL, RCLASS, RK_ABSDIRECT, RK_ABSREF, RK_DIRECT, RK_DTPOFF_SH,
    RK_MASK, RK_PLTCALL, RK_SHIFT, RK_SIZE, RK_TLSERR,
};
use bald_undefined_references::refused::Collector;
use bald_x86_got_relax::{GotUse, classify_gotpcrel_for, evex_gottpoff_add};
use rayon::prelude::*;
#[derive(Clone, Copy)]
struct X86<'a> {
    placements: ScanTargets<'a>,
    options: X86ScanOptions<'a>,
    classes: &'static [u8; 256],
}
/// The section being scanned: relaxation reads its instructions.
struct X86Section<'a> {
    bytes: &'a [u8],
    executable: bool,
    /// A writable section's absolute pointers to an import stay dynamic
    /// relocations: GNU ld makes no canonical PLT entry or copy for them.
    /// So does lld's in any section under `-z notext`.
    writable: bool,
}
impl RelocScan for X86<'_> {
    /// The relocation type's class byte.
    type Class = u8;
    type Section<'a> = X86Section<'a>;
    #[inline(always)]
    fn section<'a>(&self, cx: &FileCx<'a>, shndx: usize, relas: &'a Relocations<'a>) -> Result<X86Section<'a>> {
        if relas.is_empty() {
            return Ok(X86Section { bytes: &[], executable: false, writable: false });
        }
        Ok(X86Section {
            bytes: cx.obj.section_bytes(shndx)?,
            executable: cx.obj.sections[shndx].sh_flags & SHF_EXECINSTR != 0,
            writable: cx.obj.sections[shndx].sh_flags & SHF_WRITE != 0 || cx.common.notext_words,
        })
    }
    #[inline(always)]
    fn classify<const IFUNCS: bool>(&self, cx: &FileCx<'_>, rela: &Rela, _: bool) -> Result<Option<u8>> {
        Ok(Some(self.class_of(cx.obj, rela)?))
    }
    #[inline(always)]
    fn absolute(&self, class: u8) -> bool {
        class & RC_ABS64 != 0
    }
    #[inline(always)]
    fn resolves(&self, cx: &FileCx<'_>, class: u8) -> bool {
        class & (RC_FULL | RC_PIE_ABS | RC_SYMBOL) != 0
            || cx.common.gnu_hidden_calls && (class >> RK_SHIFT) & RK_MASK == RK_PLTCALL
    }
    #[inline(always)]
    fn scan(&mut self, class: u8, s: &Site<'_>, section: &mut X86Section<'_>, out: &mut Demands) -> Result<usize> {
        self.site(class, s, section, out)
    }

    #[inline]
    fn eh_frame(&mut self, cx: &FileCx<'_>, shndx: usize, out: &mut Demands) -> Result<()> {
        bald_reloc_scan_eh_x86_64::scan(cx, shndx, out, self.placements)
    }
}
/// GNU ld's read-only word naming a library's object under `-z nocopyreloc`
/// ([`nocopy_object_word`]): a symbolic text relocation, not a copy.
#[cold]
#[inline(never)]
fn nocopy_word(out: &mut Demands, global: GlobalId) {
    out.import(global, ImportKind::AbsRef);
    out.import(global, ImportKind::TextWord);
}
/// A loader-bound SIZE field; keep the rare arm outside the scan loop.
#[cold]
#[inline(never)]
fn loader_site(out: &mut Demands, shndx: usize, index: usize, global: GlobalId, kind: ImportKind) {
    out.absolute.push(SectionRelocationId::from_usize_unchecked(shndx, index));
    out.import(global, kind);
}
/// A PIE's unresolved weak reference may need loader lookup.
#[inline(always)]
fn loader_weak(cx: &FileCx<'_>, flags: u8) -> bool {
    cx.common.pic && flags & GF_UNDEFINED_WEAK != 0
}
#[cold]
fn direct_binding_error(cx: &FileCx<'_>, relocation: &Rela) -> anyhow::Error {
    let si = SymbolId::from_u32(relocation.sym()).index();
    pic_error(
        rtype_name,
        cx.obj,
        relocation.rtype(),
        si,
        if cx.shared {
            "cannot bind to a preemptible symbol in a shared library"
        } else if cx.ignored_undefined(cx.global(si)) {
            "cannot bind to an undefined symbol the loader may bind in a PIE"
        } else {
            "cannot bind to an undefined weak symbol the loader may bind in a PIE"
        },
    )
}
/// Provider-free weak imports retain link-time zero DTPOFF fields.
#[inline]
fn unresolved_weak(cx: &FileCx<'_>, global: GlobalId) -> bool {
    matches!(cx.common.resolution.globals[global.index()].def,
        bald_resolve_types::Definition::Dynamic { source, weak: true, .. } if source.dso().is_none())
}
#[inline(always)]
fn record_interposable_import(
    s: Full<'_>,
    section: &X86Section<'_>,
    global: GlobalId,
    out: &mut Demands,
    site: SectionRelocationId,
) -> Result<()> {
    match s.rtype {
        _ if local_relative(s.flags, s.rtype) => {}
        R_X86_64_PC32
            if s.cx.common.pic
                && !s.shared()
                && s.flags & GF_DYNAMIC != 0
                && nocopy_object_word(s.cx.common, global) =>
        {
            out.has_pc_relative_imports = true;
            out.absolute.push(site);
            out.import(global, ImportKind::AbsRef);
            out.import(global, ImportKind::TextWord);
        }
        R_X86_64_PC32 | R_X86_64_PC64
            if !s.cx.common.lld
                && (s.shared()
                    || loader_weak(s.cx, s.flags)
                    || section.writable
                        && s.flags & GF_DYNAMIC != 0
                        && !dynamic_pc32(s.cx.common.resolution, global))
                && (s.rtype == R_X86_64_PC64 || section.writable) =>
        {
            out.has_pc_relative_imports = true;
            out.absolute.push(site);
            out.import(global, ImportKind::AbsRef);
        }
        R_X86_64_GOTPCREL
        | R_X86_64_GOTPCRELX
        | R_X86_64_REX_GOTPCRELX
        | R_X86_64_CODE_4_GOTPCRELX
        | R_X86_64_CODE_5_GOTPCRELX
        | R_X86_64_CODE_6_GOTPCRELX
        | R_X86_64_GOT32
        | R_X86_64_GOT64
        | R_X86_64_GOTPCREL64
        | R_X86_64_GOTPLT64 => out.import(global, ImportKind::Got),
        R_X86_64_PC32 | R_X86_64_PC64 | R_X86_64_PC16 | R_X86_64_PC8 | R_X86_64_GOTOFF64
            if s.shared() || loader_weak(s.cx, s.flags) =>
        {
            // Absolute symbols select this full path; keep the preemption check.
            bald_elf_error_policy::report(
                s.cx.common.report_errors.filter(|_| s.cx.common.lld),
                s.cx.common.lld,
                direct_binding_error(s.cx, s.rela),
            )?;
            out.import(global, ImportKind::AbsRef);
        }
        R_X86_64_GOTOFF64 => out.import(global, ImportKind::Direct),
        R_X86_64_GOTTPOFF
        | R_X86_64_CODE_4_GOTTPOFF
        | R_X86_64_CODE_5_GOTTPOFF
        | R_X86_64_CODE_6_GOTTPOFF
        | R_X86_64_TLSGD
        | R_X86_64_GOTPC32_TLSDESC
        | R_X86_64_CODE_4_GOTPC32_TLSDESC
        | R_X86_64_CODE_5_GOTPC32_TLSDESC
        | R_X86_64_CODE_6_GOTPC32_TLSDESC => out.import(global, ImportKind::Tls),
        R_X86_64_TLSLD | R_X86_64_DTPOFF32 | R_X86_64_DTPOFF64
            if s.shared() && (s.flags & GF_DYNAMIC == 0 || unresolved_weak(s.cx, global)) => {}
        R_X86_64_TLSLD | R_X86_64_TPOFF32 | R_X86_64_TPOFF64 | R_X86_64_DTPOFF32 | R_X86_64_DTPOFF64
            if !s.shared() && s.flags & GF_DYNAMIC == 0 => {}
        R_X86_64_TPOFF32 | R_X86_64_TPOFF64
            if !s.shared() && (!s.cx.common.lld || !s.cx.common.pic) && s.flags & GF_UNDEFINED_WEAK != 0 => {}
        R_X86_64_TLSLD | R_X86_64_TPOFF32 | R_X86_64_TPOFF64 | R_X86_64_DTPOFF32 | R_X86_64_DTPOFF64 => {
            return Err(unsupported_imported_tls(s.cx.obj, s.rela));
        }
        R_X86_64_NONE | R_X86_64_TLSDESC_CALL => {}
        R_X86_64_PLT32 | R_X86_64_PLTOFF64 if s.flags & bald_reloc_scan::GF_RELAXABLE == 0 => {
            out.import(global, ImportKind::PltCall)
        }
        R_X86_64_PLT32 | R_X86_64_PLTOFF64 => {}
        R_X86_64_64 if s.shared() || section.writable => out.import(global, ImportKind::AbsRef),
        R_X86_64_64 if s.flags & GF_DYNAMIC != 0 && nocopy_object_word(s.cx.common, global) => {
            nocopy_word(out, global);
        }
        R_X86_64_64 | R_X86_64_32 | R_X86_64_32S => {
            out.import(global, ImportKind::AbsRef);
            out.import(global, ImportKind::Direct);
        }
        _ => out.import(global, ImportKind::Direct),
    }
    Ok(())
}
/// Scan only calls that an executable's GD/LD relaxation will remove.
/// Check the instruction sequence and the relocation that resolves its call.
#[inline(never)]
fn scan_tls_call(
    cx: &FileCx<'_>,
    rela: &Rela,
    section: &X86Section<'_>,
    next: Option<&Rela>,
    out: &mut Demands,
    site: SectionRelocationId,
) -> Result<usize> {
    let si = rela.sym() as usize;
    let gidx = cx.global(si);
    let s = Full {
        cx,
        rela,
        rtype: rela.rtype(),
        si,
        gidx,
        flags: gidx.map_or(0, |global| cx.global_flags[global.index()]),
    };
    if let Some(global) = s.interposable() {
        record_interposable_import(s, section, global, out, site)?;
    }
    let bytes = section.bytes;
    let (distance, large, indirect) = if s.rtype == R_X86_64_TLSGD {
        match tlsgd_form(bytes, s.rela.r_offset, s.cx.obj.elf32) {
            Some(bald_reloc_scan::GdForm::Small) => (8, false, matches!(bytes[s.rela.r_offset as usize + 7], 0x15)),
            Some(bald_reloc_scan::GdForm::Large) => (6, true, false),
            None => bail!(
                "{}: unrecognized TLSGD code sequence for {} (cannot relax)",
                s.cx.obj.name,
                symbol_name(s.cx.obj, s.rela)
            ),
        }
    } else {
        debug_assert_eq!(s.rtype, R_X86_64_TLSLD);
        match tlsld_form(bytes, s.rela.r_offset) {
            Some(bald_reloc_scan::LdForm::Direct) => (5, false, false),
            Some(bald_reloc_scan::LdForm::Indirect) => (6, false, true),
            Some(bald_reloc_scan::LdForm::Large) => (6, true, false),
            None => bail!("{}: unrecognized TLSLD code sequence (cannot relax to LE)", s.cx.obj.name),
        }
    };
    let valid = next.is_some_and(|next| {
        let kind = if large {
            next.rtype() == R_X86_64_PLTOFF64
        } else if indirect {
            matches!(next.rtype(), R_X86_64_GOTPCREL | R_X86_64_GOTPCRELX)
        } else {
            matches!(next.rtype(), R_X86_64_PC32 | R_X86_64_PLT32)
        };
        kind && next.r_offset == s.rela.r_offset + distance
            && next.r_addend == if large { 0 } else { -4 }
            && s.cx
                .obj
                .symbols
                .get(next.sym() as usize)
                .is_some_and(|symbol| s.cx.obj.sym_name(symbol) == b"__tls_get_addr")
    });
    if !valid {
        bail!("{}: {} has no matching __tls_get_addr resolver relocation", s.cx.obj.name, rtype_name(s.rtype));
    }
    if s.rtype == R_X86_64_TLSGD && (s.shared() || s.interposable().is_some()) {
        out.got.push(GotEntry::TpOff(s.got_target()));
    }
    Ok(1)
}

/// A relocation on the full path, rebuilt from the loop's `Site` there and
/// only there: passing the `Site` itself to these helpers would make every
/// relocation, on the fast path too, spill it to the stack.
#[derive(Clone, Copy)]
struct Full<'a> {
    cx: &'a FileCx<'a>,
    rela: &'a Rela,
    rtype: u32,
    si: usize,
    gidx: Option<GlobalId>,
    flags: u8,
}

impl Full<'_> {
    #[inline(always)]
    fn shared(&self) -> bool {
        self.cx.shared
    }

    #[inline(always)]
    fn interposable(&self) -> Option<GlobalId> {
        self.gidx.filter(|_| {
            self.flags & GF_INTERPOSABLE != 0
                && (self.flags & bald_reloc_scan::GF_IFUNC == 0 || self.rtype == R_X86_64_64)
        })
    }

    /// Whether GNU ld gives this field zero for an undefined weak symbol in code.
    #[inline(always)]
    fn settled_weak(&self, executable: bool) -> bool {
        !self.shared()
            && !self.cx.common.lld
            && executable
            && self.flags & GF_UNDEFINED_WEAK != 0
            && matches!(self.rtype, R_X86_64_64 | R_X86_64_32 | R_X86_64_32S | R_X86_64_PC64)
    }

    #[inline(always)]
    fn got_target(&self) -> GotTarget {
        target_of(self.gidx, InputSymbolId::new(self.cx.file, SymbolId::from_u32(self.rela.sym())))
    }
}

/// Whether GNU PIE code reaches an undefined weak symbol directly, which the
/// loader may still bind.
#[inline(always)]
fn weak_without_plt(s: &Site<'_>, section: &X86Section<'_>) -> bool {
    !s.cx.common.lld
        && s.cx.common.pic
        && !s.shared()
        && section.executable
        && matches!(s.rtype(), R_X86_64_PC32 | R_X86_64_PC64 | R_X86_64_PC16 | R_X86_64_PC8 | R_X86_64_GOTOFF64)
        && s.flags() & GF_UNDEFINED_WEAK != 0
        && !s.cx.ignored_undefined(s.gidx())
}

impl X86<'_> {
    /// The class of a known relocation type.
    #[inline(always)]
    fn class_of(&self, obj: &ObjectFile<'_>, rela: &Rela) -> Result<u8> {
        let rtype = rela.rtype();
        let class = self.classes.get(rtype as usize).copied().unwrap_or(0);
        if class & RC_KNOWN == 0 {
            return Err(unsupported_relocation(obj, rela));
        }
        Ok(class)
    }

    /// What one relocation needs, by its class. Returns 1 if the next one
    /// belongs to it, else 0.
    #[inline(always)]
    fn site(&self, class: u8, s: &Site<'_>, section: &X86Section<'_>, out: &mut Demands) -> Result<usize> {
        if (class >> RK_SHIFT) & RK_MASK == RK_PLTCALL {
            out.local_call(s);
        }
        if weak_without_plt(s, section) {
            return Err(direct_binding_error(s.cx, s.rela));
        }
        if class & (RC_FULL | RC_PIE_ABS) == 0 {
            return match s.interposable() {
                Some(global) => self.import_need(class, global, s, section, out),
                None => Ok(0),
            };
        }
        let site = SectionRelocationId::from_usize_unchecked(s.shndx, s.index);
        if self.rewrites_call(s) {
            // Only executable GD/LD rewrites consume the following call.
            // Keep their state and validation out of unrelated scan paths.
            return scan_tls_call(s.cx, s.rela, section, s.relas.get(s.index + 1).as_ref(), out, site);
        }
        self.full(
            Full { cx: s.cx, rela: s.rela, rtype: s.rtype(), si: s.si(), gidx: s.gidx(), flags: s.flags() },
            section,
            out,
            site,
        )
    }

    /// Whether a TLS access loses its call to the resolver.
    #[inline(always)]
    fn rewrites_call(&self, s: &Site<'_>) -> bool {
        if !s.shared() {
            return matches!(s.rtype(), R_X86_64_TLSGD | R_X86_64_TLSLD);
        }
        s.rtype() == R_X86_64_TLSGD
            && self.options.initial_exec.is_some_and(|targets| {
                targets.contains(&target_of(
                    s.gidx(),
                    InputSymbolId::new(s.cx.file, SymbolId::from_usize_unchecked(s.si())),
                ))
            })
    }

    /// What a relocation without a GOT slot needs if its symbol can be bound elsewhere.
    #[inline(always)]
    fn import_need(
        &self,
        class: u8,
        global: GlobalId,
        s: &Site<'_>,
        section: &X86Section<'_>,
        out: &mut Demands,
    ) -> Result<usize> {
        let kind = (class >> RK_SHIFT) & RK_MASK;
        // Non-PIC and GNU PIE code references settle weak symbols locally.
        if (!s.cx.common.pic
            || (!s.shared()
                && !s.cx.common.lld
                && section.executable
                && (matches!(kind, RK_ABSREF | RK_ABSDIRECT) || s.rtype() == R_X86_64_PC64)))
            && s.flags() & GF_UNDEFINED_WEAK != 0
            && matches!(kind, RK_DIRECT | RK_ABSREF | RK_ABSDIRECT)
        {
            if s.cx.common.lld || self.options.publish_weak {
                out.relaxed_imports.push(global);
            }
            if !s.cx.common.lld && section.executable {
                out.import(global, ImportKind::WeakCodeZero);
            }
            return Ok(0);
        }
        match kind {
            RK_DIRECT
                if match s.rtype() {
                    R_X86_64_PC32 => self.options.symbolic_ifuncs.is_some_and(|ids| ids.contains(&global)),
                    R_X86_64_PC64 => s.cx.x86_pc64_uses_plt(&self.options, global),
                    _ => false,
                } =>
            {
                out.import(global, ImportKind::PltCall);
            }
            RK_DIRECT if local_relative(s.flags(), s.rtype()) => {}
            RK_DIRECT
                if self.options.pie
                    && s.rtype() == R_X86_64_PC32
                    && s.flags() & GF_DYNAMIC != 0
                    && nocopy_object_word(s.cx.common, global) =>
            {
                out.has_pc_relative_imports = true;
                loader_site(out, s.shndx, s.index, global, ImportKind::AbsRef);
                out.import(global, ImportKind::TextWord);
            }
            RK_DIRECT
                if !s.cx.common.lld
                    && (s.shared()
                        || loader_weak(s.cx, s.flags())
                        || section.writable
                            && s.flags() & GF_DYNAMIC != 0
                            && !dynamic_pc32(s.cx.common.resolution, global))
                    && (s.rtype() == R_X86_64_PC64 || section.writable && s.rtype() == R_X86_64_PC32) =>
            {
                out.has_pc_relative_imports = true;
                loader_site(out, s.shndx, s.index, global, ImportKind::AbsRef);
            }
            RK_DIRECT
                if (s.shared() || loader_weak(s.cx, s.flags()))
                        && matches!(
                            s.rtype(),
                            R_X86_64_PC32 | R_X86_64_PC64 | R_X86_64_PC16 | R_X86_64_PC8 | R_X86_64_GOTOFF64
                        )
                        // ld.lld refuses these even when undefined symbols are ignored.
                        && (s.shared() || s.cx.common.lld || !s.cx.ignored_undefined(s.gidx())) =>
            {
                bald_elf_error_policy::report(
                    s.cx.common.report_errors.filter(|_| s.cx.common.lld),
                    s.cx.common.lld,
                    direct_binding_error(s.cx, s.rela),
                )?;
                out.import(global, ImportKind::AbsRef);
            }
            RK_DIRECT => out.import(global, ImportKind::Direct),
            RK_ABSREF => out.import(global, ImportKind::AbsRef),
            RK_ABSDIRECT
                if (section.writable || !s.cx.common.lld && loader_weak(s.cx, s.flags()))
                    && (s.rtype() == R_X86_64_64 || s.cx.obj.elf32 && s.rtype() == R_X86_64_32) =>
            {
                out.import(global, ImportKind::AbsRef);
            }
            RK_ABSDIRECT
                if (s.rtype() == R_X86_64_64 || s.cx.obj.elf32 && s.rtype() == R_X86_64_32)
                    && s.flags() & GF_DYNAMIC != 0
                    && nocopy_object_word(s.cx.common, global) =>
            {
                nocopy_word(out, global);
            }
            RK_ABSDIRECT => {
                out.import(global, ImportKind::AbsRef);
                out.import(global, ImportKind::Direct);
            }
            RK_PLTCALL if s.flags() & bald_reloc_scan::GF_RELAXABLE != 0 => {}
            RK_PLTCALL => out.import(global, ImportKind::PltCall),
            // In GNU mode a protected definition's size binds within its own DSO.
            RK_SIZE
                if !s.cx.common.lld
                    && s.flags() & GF_DYNAMIC == 0
                    && s.cx.common.resolution.globals[global.index()].visibility() == 3 => {}
            // Undefined weak SIZE fields are link-time zero, including GNU PIE.
            RK_SIZE if s.flags() & GF_UNDEFINED_WEAK != 0 && (!s.cx.common.pic || !s.cx.common.lld && !s.shared()) => {
                if s.cx.common.lld {
                    out.relaxed_imports.push(global);
                }
            }
            // LLD read-only SIZE fields require a copy or canonical PLT.
            RK_SIZE if s.cx.common.lld && !s.shared() && !section.writable && s.flags() & GF_DYNAMIC != 0 => {
                out.import(global, ImportKind::Size);
                out.import(global, ImportKind::Direct);
            }
            RK_SIZE => loader_site(out, s.shndx, s.index, global, ImportKind::Size),
            RK_DTPOFF_SH if s.flags() & GF_DYNAMIC == 0 || unresolved_weak(s.cx, global) => {}
            RK_TLSERR if !s.shared() && s.flags() & GF_DYNAMIC == 0 => {}
            RK_TLSERR
                if !s.shared()
                    && (!s.cx.common.lld || !s.cx.common.pic)
                    && s.flags() & GF_UNDEFINED_WEAK != 0
                    && matches!(s.rtype(), R_X86_64_TPOFF32 | R_X86_64_TPOFF64) => {}
            RK_DTPOFF_SH | RK_TLSERR => return Err(unsupported_imported_tls(s.cx.obj, s.rela)),
            _ => {}
        }
        Ok(0)
    }

    /// Keep slots for disabled relaxation, non-PIC absolute symbols, or far targets.
    #[cold]
    #[inline(never)]
    fn keeps_slot(&self, s: Full<'_>) -> bool {
        let pic = self.options.pie || s.shared();
        !self.options.relax
            || (!pic
                && match s.gidx {
                    Some(_) => absolute_global(s.flags),
                    None => s.cx.obj.symbols[s.si].is_abs(),
                })
            || (self.options.far_got).is_some_and(|far| far.contains(&s.got_target()))
    }

    /// Whether a PIE's PC-relative reference names a fixed number.
    #[inline(always)]
    fn leaves_image(&self, s: Full<'_>) -> bool {
        self.options.pie
            && matches!(
                s.rtype,
                R_X86_64_PC32
                    | R_X86_64_PLT32
                    | R_X86_64_PC64
                    | R_X86_64_PC16
                    | R_X86_64_PC8
                    | R_X86_64_GOTOFF64
                    | R_X86_64_PLTOFF64
            )
            && match s.gidx {
                // Not calls: a guarded call takes the address some other way.
                Some(_) if local_zero_weak(s.flags) => {
                    !matches!(s.rtype, R_X86_64_PLT32 | R_X86_64_PLTOFF64) && !s.cx.ignored_undefined(s.gidx)
                }
                Some(_) => absolute_global(s.flags),
                None => s.cx.obj.symbols.get(s.si).is_some_and(|sym| sym.is_abs()),
            }
    }

    /// The classes that may need a GOT slot, a TLS rewrite or a PIE check.
    #[inline(always)]
    fn full(
        &self,
        s: Full<'_>,
        section: &X86Section<'_>,
        out: &mut Demands,
        site: SectionRelocationId,
    ) -> Result<usize> {
        if s.shared() && matches!(s.rtype, R_X86_64_TPOFF32 | R_X86_64_TPOFF64) {
            shared_local_exec(s.cx.obj, s.rela, s.cx.common.report_errors, s.cx.common.lld)?;
            return Ok(0);
        }
        if self.reject_pie_absolute(s)? {
            if let Some(global) = s.gidx {
                out.import(global, ImportKind::AbsRef);
            }
            return Ok(0);
        }
        if s.settled_weak(section.executable)
            && let Some(global) = s.gidx
        {
            out.import(global, ImportKind::WeakCodeZero);
            return Ok(0);
        }
        if self.leaves_image(s) {
            fixed_target(s)?;
        }
        if s.rtype == R_X86_64_PC64
            && let Some(global) = s.gidx
            && s.cx.x86_pc64_uses_plt(&self.options, global)
        {
            out.import(global, ImportKind::PltCall);
            return Ok(0);
        }
        if let Some(global) = s.interposable() {
            record_interposable_import(s, section, global, out, site)?;
        }
        self.record_got_need(s, section, out)
    }

    #[inline(always)]
    fn reject_pie_absolute(&self, s: Full<'_>) -> Result<bool> {
        if !self.options.pie || !matches!(s.rtype, R_X86_64_32 | R_X86_64_32S | R_X86_64_16 | R_X86_64_8) {
            return Ok(false);
        }
        let obj = s.cx.obj;
        // Copies/PLTs, preemptible exports and loader-bound weak values move;
        // narrow PIC fields cannot represent these addresses.
        let base_relative = match s.gidx {
            Some(_) => {
                s.flags & (GF_BASE_REL | GF_DYNAMIC) != 0
                    || s.shared() && s.flags & GF_INTERPOSABLE != 0
                    || s.flags & GF_UNDEFINED_WEAK != 0 && (!s.cx.common.lld || s.flags & GF_INTERPOSABLE != 0)
            }
            None => {
                s.si < obj.first_global && s.si < obj.symbols.len() && {
                    let symbol = &obj.symbols[s.si];
                    !symbol.is_undef() && !symbol.is_abs()
                }
            }
        };
        // GNU ld refuses even absolute constants in these narrow PIC fields.
        if base_relative || !s.cx.common.lld && matches!(s.rtype, R_X86_64_16 | R_X86_64_8) {
            bald_elf_error_policy::report(
                s.cx.common.report_errors.filter(|_| s.cx.common.lld),
                s.cx.common.lld,
                anyhow::anyhow!(
                    "{}: absolute relocation {} against `{}` cannot be used in a \
                 position-independent output (recompile with -fPIC or -fPIE)",
                    obj.name,
                    rtype_name(s.rtype),
                    symbol_name(obj, s.rela)
                ),
            )?;
            return Ok(true);
        }
        Ok(false)
    }

    #[inline(always)]
    fn scan_tls_need(&self, s: Full<'_>, section: &X86Section<'_>, out: &mut Demands) -> Result<Option<usize>> {
        let relocation = s.rela;
        let obj = s.cx.obj;
        let shared = s.shared();
        let interposable = s.interposable().is_some();
        let initial_exec = self.options.initial_exec.is_some_and(|targets| targets.contains(&s.got_target()));
        require_tls_symbol(s)?;
        match s.rtype {
            // An executable's load of a local thread-local's TP offset needs
            // no slot: the apply pass writes the constant into the rewritten
            // instruction (the same predicate decides both).
            R_X86_64_GOTTPOFF | R_X86_64_CODE_4_GOTTPOFF
                if !shared
                    && !interposable
                    && gottpoff_relaxable(s.rtype, section.bytes, relocation.r_offset).is_some() => {}
            R_X86_64_CODE_6_GOTTPOFF
                if !shared
                    && !interposable
                    && evex_gottpoff_add(section.bytes, relocation.r_offset, relocation.r_addend).is_some() => {}
            R_X86_64_GOTTPOFF | R_X86_64_CODE_4_GOTTPOFF | R_X86_64_CODE_5_GOTTPOFF | R_X86_64_CODE_6_GOTTPOFF => {
                out.got.push(GotEntry::TpOff(s.got_target()))
            }
            // Executable GD/LD uses scan_tls_call before the full path.
            R_X86_64_TLSGD => {
                debug_assert!(shared);
                out.got.push(GotEntry::TlsIndex(s.got_target()));
            }
            R_X86_64_TLSLD => {
                debug_assert!(shared);
                out.got.push(GotEntry::TlsLdIndex);
            }
            R_X86_64_GOTPC32_TLSDESC
            | R_X86_64_CODE_4_GOTPC32_TLSDESC
            | R_X86_64_CODE_5_GOTPC32_TLSDESC
            | R_X86_64_CODE_6_GOTPC32_TLSDESC
                if shared && !initial_exec =>
            {
                out.got.push(GotEntry::TlsDesc(s.got_target()));
            }
            // EVEX-encoded descriptors have no executable rewrite, in mold
            // or here: the instruction cannot become a plain `mov`.
            R_X86_64_CODE_5_GOTPC32_TLSDESC | R_X86_64_CODE_6_GOTPC32_TLSDESC => {
                bail!("{}: {} cannot be relaxed in an executable", obj.name, rtype_name(s.rtype))
            }
            R_X86_64_GOTPC32_TLSDESC | R_X86_64_CODE_4_GOTPC32_TLSDESC => {
                let apx = s.rtype == R_X86_64_CODE_4_GOTPC32_TLSDESC;
                if !tlsdesc_relaxable(section.bytes, relocation.r_offset, apx, obj.elf32) {
                    bail!(
                        "{}: unrecognized TLSDESC code sequence for {} (cannot relax)",
                        obj.name,
                        symbol_name(obj, relocation)
                    );
                }
                if interposable || initial_exec {
                    out.got.push(GotEntry::TpOff(s.got_target()));
                }
            }
            // The descriptor's function takes its argument in %rax and
            // returns there: a call through another register reads a
            // stale %rax, relaxed or not. An x32 call may carry `addr32`.
            R_X86_64_TLSDESC_CALL => {
                let offset = relocation.r_offset as usize;
                let call = section.bytes.get(offset..).unwrap_or_default();
                let kept = shared && !initial_exec;
                if !call.starts_with(&[0xff, 0x10]) && !((obj.elf32 || kept) && call.starts_with(&[0x67, 0xff, 0x10])) {
                    bail!("{}: unrecognized TLSDESC call (expected `call *(%rax)`)", obj.name);
                }
            }
            _ => return Ok(None),
        }
        Ok(Some(0))
    }

    #[inline(always)]
    fn record_got_need(&self, s: Full<'_>, section: &X86Section<'_>, out: &mut Demands) -> Result<usize> {
        let relocation = s.rela;
        let obj = s.cx.obj;
        // An own IFUNC's demand is recorded too: only the merge knows whether
        // another file made its stub canonical, or its `.igot` slot serves.
        match s.rtype {
            R_X86_64_TPOFF32 | R_X86_64_TPOFF64 if s.shared() => bail!(
                "{}: local-exec TLS access against `{}` cannot be used in a shared \
                 library (code built without -fPIC, or an explicit local-exec TLS model such as \
                 -ftls-model=local-exec)",
                obj.name,
                symbol_name(obj, relocation)
            ),
            R_X86_64_NONE | R_X86_64_64 | R_X86_64_PC32 | R_X86_64_PLT32 | R_X86_64_32 | R_X86_64_32S | R_X86_64_16
            | R_X86_64_PC16 | R_X86_64_8 | R_X86_64_PC8 | R_X86_64_PC64 | R_X86_64_GOTPC32 | R_X86_64_GOTPC64
            | R_X86_64_GOTOFF64 | R_X86_64_PLTOFF64 | R_X86_64_TPOFF32 | R_X86_64_TPOFF64 | R_X86_64_DTPOFF32
            | R_X86_64_DTPOFF64 => Ok(0),
            R_X86_64_GOT32 | R_X86_64_GOT64 | R_X86_64_GOTPCREL64 | R_X86_64_GOTPLT64 => {
                out.got.push(GotEntry::Addr(s.got_target()));
                Ok(0)
            }
            relocation_type @ (R_X86_64_GOTPCREL
            | R_X86_64_GOTPCRELX
            | R_X86_64_REX_GOTPCRELX
            | R_X86_64_CODE_4_GOTPCRELX
            | R_X86_64_CODE_5_GOTPCRELX
            | R_X86_64_CODE_6_GOTPCRELX) => {
                out.relaxable_got = true;
                // Legacy GOTPCREL relaxes in both drivers (compatibility.md).
                let relaxable = (s.gidx.is_some() || s.si < obj.first_global)
                    && gotpcrel_relaxable(
                        s.gidx.map(|_| s.flags),
                        &obj.symbols[s.si],
                        self.options.pie || s.shared(),
                        s.cx.common.has_ifuncs,
                    );
                let form = if relaxable {
                    classify_gotpcrel_for(
                        relocation_type,
                        section.bytes,
                        relocation.r_offset,
                        relocation.r_addend,
                        section.executable,
                        s.cx.common.lld,
                    )
                } else {
                    GotUse::Slot
                };
                if form == GotUse::Slot
                    || matches!(form, GotUse::RelaxAluToImmediate | GotUse::RelaxAlu32ToImmediate)
                        && (self.options.pie || s.shared())
                    || (self.options.keep_slots && self.keeps_slot(s))
                {
                    out.got.push(GotEntry::Addr(s.got_target()));
                }
                Ok(0)
            }
            _ => match self.scan_tls_need(s, section, out)? {
                Some(consumed) => Ok(consumed),
                None => Err(unsupported_relocation(s.cx.obj, relocation)),
            },
        }
    }
}

pub fn scan_file_x86_64(
    par: &bald_par::Par,
    inputs: &ScanCommonInputs<'_>,
    options: X86ScanOptions<'_>,
    file: FileId,
    object: &ObjectFile,
    placements: ScanTargets<'_>,
) -> Result<ScanResult> {
    scan_file_in(par, inputs, options, file, object, placements)
}

/// [`scan_file_x86_64`], with the caller's `par` when it has one; without,
/// a large object's parallel section scan takes a temporary root.
pub(crate) fn scan_file_in(
    par: &bald_par::Par,
    inputs: &ScanCommonInputs<'_>,
    options: X86ScanOptions<'_>,
    file: FileId,
    object: &ObjectFile,
    placements: ScanTargets<'_>,
) -> Result<ScanResult> {
    let cx = FileCx::new(inputs, file, object);
    // A local absolute symbol (`.set`) is checked in this file's PIC scan
    // too. Every object has an absolute STT_FILE, which nothing relocates
    // against: a nonzero one, which no assembler writes, is a symbol too.
    let has_absolute = options.has_absolute
        || options.pie
            && object.symbols[..object.first_global.min(object.symbols.len())]
                .iter()
                .any(|sym| sym.is_abs() && (sym.sym_type() != STT_FILE || sym.st_value != 0));
    let classes = if object.elf32 { &bald_reloc_scan_x86_64_classes::X32_RCLASS } else { &RCLASS };
    let scan = X86 {
        placements,
        options,
        classes: &classes[options.pie as usize][inputs.shared as usize]
            [(options.has_interposable || inputs.has_ifuncs || has_absolute && options.pie) as usize]
            [options.no_reloc_overflow as usize][has_absolute as usize],
    };
    // A fully static link has no interposable symbol, so no scan can record
    // an import: only then is the repeat filter worth its table.
    let new_demands = || {
        let mut demands = Demands::new();
        if options.has_interposable {
            demands.filter_imports();
        }
        demands
    };
    let ranges = split_sections(object, placements);
    if ranges.len() <= 1 {
        let mut demands = new_demands();
        scan_sections(&mut { scan }, &cx, placements, placements.indices(), &mut demands)?;
        return Ok(demands.finish());
    }
    // A single large object's section ranges scan in parallel; their demands
    // concatenate in section order, so `finish`'s first-occurrence dedup gives
    // the serial result, and so do their errors.
    let parallel = |par: &bald_par::Par| {
        par.into_iter(ranges)
            .map(|sections| {
                let mut demands = new_demands();
                scan_sections(&mut { scan }, &cx, placements, sections, &mut demands)?;
                Ok(demands)
            })
            .collect::<Vec<Result<_>>>()
    };
    let parts = parallel(par);
    let (mut demands, mut refused) = (new_demands(), Collector::default());
    for part in parts {
        match part {
            Ok(part) => demands.extend(part),
            Err(error) => refused.push(error),
        }
    }
    refused.finish()?;
    Ok(demands.finish())
}

/// Refuse a TLS access to a symbol that this file defines as ordinary data.
#[inline(always)]
fn require_tls_symbol(s: Full<'_>) -> Result<()> {
    if s.rtype != R_X86_64_TLSLD
        && s.rtype != R_X86_64_TLSDESC_CALL
        && let Some(symbol) = s.cx.obj.symbols.get(s.si)
        && symbol.sym_type() != bald_elf_types::STT_TLS
        && !symbol.is_undef()
    {
        return non_tls_target(s.cx.obj, s.si, s.rela);
    }
    Ok(())
}

/// A PIE's PC-relative reference to a fixed number, which moves away from it.
#[cold]
fn fixed_target(s: Full<'_>) -> Result<()> {
    let error = if local_zero_weak(s.flags) {
        pic_error(rtype_name, s.cx.obj, s.rtype, s.si, "(undefined weak, so 0) in PIC output")
    } else {
        absolute_pc_error(rtype_name, s.cx.obj, s.rtype, s.si)
    };
    bald_elf_error_policy::report(s.cx.common.report_errors.filter(|_| s.cx.common.lld), s.cx.common.lld, error)
}

/// A TLS access names a symbol this file defines as ordinary data: its
/// "TP offset" would be meaningless (GNU ld PR 34444). An untyped label or
/// section symbol in a TLS section is thread-local all the same.
#[cold]
fn non_tls_target(obj: &ObjectFile, si: usize, relocation: &Rela) -> Result<()> {
    if obj.sym_real_section(si).is_some_and(|section| {
        obj.sections.get(section.index()).is_some_and(|header| header.sh_flags & bald_elf_types::SHF_TLS != 0)
    }) {
        return Ok(());
    }
    bail!("{}: {} against non-TLS symbol `{}`", obj.name, rtype_name(relocation.rtype()), symbol_name(obj, relocation))
}

#[cold]
fn unsupported_imported_tls(obj: &ObjectFile<'_>, relocation: &Rela) -> anyhow::Error {
    // Only an explicit -ftls-model yields these forms for an import; -fPIC does not override it.
    let model =
        if matches!(relocation.rtype(), R_X86_64_TPOFF32 | R_X86_64_TPOFF64) { "local-exec" } else { "local-dynamic" };
    bald_error::unsupported(format!(
        "{}: TLS access form {} against imported `{}` is not supported: the {model} model needs the variable \
         defined in this module (only GD/IE reach imported thread-locals); recompile without -ftls-model={model}",
        obj.name,
        rtype_name(relocation.rtype()),
        symbol_name(obj, relocation)
    ))
}
