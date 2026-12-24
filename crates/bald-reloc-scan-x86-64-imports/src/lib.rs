//! What an x86-64 relocation needs from the loader if another module can define its symbol.
use anyhow::Result;
use bald_elf_abi::Rela;
use bald_elf_types::{
    R_X86_64_32, R_X86_64_32S, R_X86_64_64, R_X86_64_CODE_4_GOTPC32_TLSDESC, R_X86_64_CODE_4_GOTPCRELX,
    R_X86_64_CODE_4_GOTTPOFF, R_X86_64_CODE_5_GOTPC32_TLSDESC, R_X86_64_CODE_5_GOTPCRELX, R_X86_64_CODE_5_GOTTPOFF,
    R_X86_64_CODE_6_GOTPC32_TLSDESC, R_X86_64_CODE_6_GOTPCRELX, R_X86_64_CODE_6_GOTTPOFF, R_X86_64_DTPOFF32,
    R_X86_64_DTPOFF64, R_X86_64_GOT32, R_X86_64_GOT64, R_X86_64_GOTOFF64, R_X86_64_GOTPC32_TLSDESC, R_X86_64_GOTPCREL,
    R_X86_64_GOTPCREL64, R_X86_64_GOTPCRELX, R_X86_64_GOTPLT64, R_X86_64_GOTTPOFF, R_X86_64_NONE, R_X86_64_PC8,
    R_X86_64_PC16, R_X86_64_PC32, R_X86_64_PC64, R_X86_64_PLT32, R_X86_64_PLTOFF64, R_X86_64_REX_GOTPCRELX,
    R_X86_64_TLSDESC_CALL, R_X86_64_TLSGD, R_X86_64_TLSLD, R_X86_64_TPOFF32, R_X86_64_TPOFF64,
};
use bald_elf_x86_64::rtype_name;
use bald_got_key::GotTarget;
use bald_input_types::{GlobalId, InputSymbolId, ObjectFile, SectionRelocationId, SymbolId};
use bald_layout_types::ImportKind;
use bald_reloc_scan::x86_errors::{local_relative, symbol_name};
use bald_reloc_scan::{
    GF_DYNAMIC, GF_IFUNC, GF_INTERPOSABLE, GF_RELAXABLE, GF_UNDEFINED_WEAK, X86ScanOptions, dynamic_pc32,
    nocopy_object_word, pic_error, target_of,
};
use bald_reloc_scan_loop::FileCx;
use bald_reloc_scan_loop::demands::Demands;
use bald_reloc_scan_x86_64_classes::{
    RK_ABSDIRECT, RK_ABSREF, RK_DIRECT, RK_DTPOFF_SH, RK_MASK, RK_PLTCALL, RK_SHIFT, RK_SIZE, RK_TLSERR,
};

/// The section being scanned: relaxation reads its instructions.
pub struct X86Section<'a> {
    pub bytes: &'a [u8],
    pub executable: bool,
    /// A writable section's absolute pointers to an import stay dynamic
    /// relocations: GNU ld makes no canonical PLT entry or copy for them.
    /// So does lld's in any section under `-z notext`.
    pub writable: bool,
}
/// A relocation and what the scan has read about its symbol. The loop's `Site` itself would
/// be spilled to the stack for every relocation if a helper that is not inlined took it.
#[derive(Clone, Copy)]
pub struct Full<'a> {
    pub cx: &'a FileCx<'a>,
    pub rela: &'a Rela,
    pub rtype: u32,
    pub si: usize,
    pub gidx: Option<GlobalId>,
    pub flags: u8,
}

impl Full<'_> {
    #[inline(always)]
    pub fn shared(&self) -> bool {
        self.cx.shared
    }

    #[inline(always)]
    pub fn interposable(&self) -> Option<GlobalId> {
        self.gidx
            .filter(|_| self.flags & GF_INTERPOSABLE != 0 && (self.flags & GF_IFUNC == 0 || self.rtype == R_X86_64_64))
    }

    /// Whether GNU ld gives this field zero for an undefined weak symbol in code.
    #[inline(always)]
    pub fn settled_weak(&self, executable: bool) -> bool {
        !self.shared()
            && !self.cx.common.lld
            && executable
            && self.flags & GF_UNDEFINED_WEAK != 0
            && matches!(self.rtype, R_X86_64_64 | R_X86_64_32 | R_X86_64_32S | R_X86_64_PC64)
    }

    #[inline(always)]
    pub fn got_target(&self) -> GotTarget {
        target_of(self.gidx, InputSymbolId::new(self.cx.file, SymbolId::from_u32(self.rela.sym())))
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
fn loader_site(out: &mut Demands, site: SectionRelocationId, global: GlobalId, kind: ImportKind) {
    out.absolute.push(site);
    out.import(global, kind);
}
/// A PIE's unresolved weak reference may need loader lookup.
#[inline(always)]
fn loader_weak(cx: &FileCx<'_>, flags: u8) -> bool {
    cx.common.pic && flags & GF_UNDEFINED_WEAK != 0
}
/// The error for a direct reference to a symbol that the loader may bind.
#[cold]
pub fn direct_binding_error(cx: &FileCx<'_>, relocation: &Rela) -> anyhow::Error {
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
/// Refuse a direct reference to a symbol that the loader may bind. LLD can only warn.
#[cold]
fn refuse_direct(cx: &FileCx<'_>, relocation: &Rela) -> Result<()> {
    let lld = cx.common.lld;
    bald_elf_error_policy::report(cx.common.report_errors.filter(|_| lld), lld, direct_binding_error(cx, relocation))
}
/// Provider-free weak imports retain link-time zero DTPOFF fields.
#[inline]
fn unresolved_weak(cx: &FileCx<'_>, global: GlobalId) -> bool {
    matches!(cx.common.resolution.globals[global.index()].def,
        bald_resolve_types::Definition::Dynamic { source, weak: true, .. } if source.dso().is_none())
}
/// Whether a weak symbol settles here: non-PIC code and GNU PIE code bind it locally.
#[inline(always)]
fn settles_weak(kind: u8, s: &Full<'_>, section: &X86Section<'_>) -> bool {
    (!s.cx.common.pic
        || (!s.shared()
            && !s.cx.common.lld
            && section.executable
            && (matches!(kind, RK_ABSREF | RK_ABSDIRECT) || s.rtype == R_X86_64_PC64)))
        && s.flags & GF_UNDEFINED_WEAK != 0
        && matches!(kind, RK_DIRECT | RK_ABSREF | RK_ABSDIRECT)
}
/// Whether GNU ld leaves a PC-relative field in PIE code to the loader under `-z nocopyreloc`. In a
/// shared library it refuses the field.
#[inline(always)]
fn stays_text_word(s: &Full<'_>, global: GlobalId) -> bool {
    s.cx.common.pic
        && !s.shared()
        && s.rtype == R_X86_64_PC32
        && s.flags & GF_DYNAMIC != 0
        && nocopy_object_word(s.cx.common, global)
}
/// Whether GNU ld leaves a PC-relative field to the loader.
#[inline(always)]
fn stays_pc_word(s: &Full<'_>, global: GlobalId, section: &X86Section<'_>) -> bool {
    !s.cx.common.lld
        && (s.shared()
            || loader_weak(s.cx, s.flags)
            || section.writable && s.flags & GF_DYNAMIC != 0 && !dynamic_pc32(s.cx.common.resolution, global))
        && (s.rtype == R_X86_64_PC64 || section.writable && s.rtype == R_X86_64_PC32)
}
/// Whether a direct reference needs an address that only the loader knows.
#[inline(always)]
fn moves_at_load(s: &Full<'_>) -> bool {
    (s.shared() || loader_weak(s.cx, s.flags))
        && matches!(s.rtype, R_X86_64_PC32 | R_X86_64_PC64 | R_X86_64_PC16 | R_X86_64_PC8 | R_X86_64_GOTOFF64)
}
/// Whether a PC-relative reference to this image's own IFUNC reaches it through a PLT entry.
#[inline(always)]
fn ifunc_through_plt(options: &X86ScanOptions<'_>, s: &Full<'_>, global: GlobalId) -> bool {
    match s.rtype {
        R_X86_64_PC32 => options.symbolic_ifuncs.is_some_and(|ids| ids.contains(&global)),
        R_X86_64_PC64 => s.cx.x86_pc64_uses_plt(options, global),
        _ => false,
    }
}
/// Whether an access to a thread-local block needs no help of the loader.
#[inline(always)]
fn binds_tls_here(s: &Full<'_>, global: GlobalId) -> bool {
    let to_thread = matches!(s.rtype, R_X86_64_TPOFF32 | R_X86_64_TPOFF64);
    if s.shared() {
        !to_thread && (s.flags & GF_DYNAMIC == 0 || unresolved_weak(s.cx, global))
    } else {
        s.flags & GF_DYNAMIC == 0
            || to_thread && (!s.cx.common.lld || !s.cx.common.pic) && s.flags & GF_UNDEFINED_WEAK != 0
    }
}
/// A PC-relative field that GNU ld leaves to the loader. Returns false for others.
#[inline(always)]
fn kept_pc_word(
    s: &Full<'_>,
    global: GlobalId,
    section: &X86Section<'_>,
    out: &mut Demands,
    site: SectionRelocationId,
) -> bool {
    let text = stays_text_word(s, global);
    if !text && !stays_pc_word(s, global, section) {
        return false;
    }
    out.has_pc_relative_imports = true;
    loader_site(out, site, global, ImportKind::AbsRef);
    if text {
        out.import(global, ImportKind::TextWord);
    }
    true
}
/// A field with a whole address.
#[inline(always)]
fn word_need(stays: bool, s: &Full<'_>, global: GlobalId, out: &mut Demands) {
    if stays {
        out.import(global, ImportKind::AbsRef);
    } else if s.flags & GF_DYNAMIC != 0 && nocopy_object_word(s.cx.common, global) {
        nocopy_word(out, global);
    } else {
        fixed_need(global, out);
    }
}
/// A field with an address that has to be fixed in this image.
#[inline(always)]
fn fixed_need(global: GlobalId, out: &mut Demands) {
    out.import(global, ImportKind::AbsRef);
    out.import(global, ImportKind::Direct);
}
/// A field with a symbol's size.
#[inline(always)]
fn size_need(s: &Full<'_>, global: GlobalId, section: &X86Section<'_>, out: &mut Demands, site: SectionRelocationId) {
    let lld = s.cx.common.lld;
    if !lld && s.flags & GF_DYNAMIC == 0 && s.cx.common.resolution.globals[global.index()].visibility() == 3 {
        // In GNU mode a protected definition's size binds within its own DSO.
    } else if s.flags & GF_UNDEFINED_WEAK != 0 && (!s.cx.common.pic || !lld && !s.shared()) {
        // Undefined weak SIZE fields are link-time zero, including GNU PIE.
        if lld {
            out.relaxed_imports.push(global);
        }
    } else if lld && !s.shared() && !section.writable && s.flags & GF_DYNAMIC != 0 {
        // LLD read-only SIZE fields require a copy or canonical PLT.
        out.import(global, ImportKind::Size);
        out.import(global, ImportKind::Direct);
    } else {
        loader_site(out, site, global, ImportKind::Size);
    }
}
/// What a PC-relative field, a narrow one or one relative to the GOT needs.
#[inline(always)]
fn direct_need(
    options: &X86ScanOptions<'_>,
    s: &Full<'_>,
    global: GlobalId,
    section: &X86Section<'_>,
    out: &mut Demands,
    site: SectionRelocationId,
) -> Result<()> {
    if ifunc_through_plt(options, s, global) {
        out.import(global, ImportKind::PltCall);
    } else if local_relative(s.flags, s.rtype) || kept_pc_word(s, global, section, out, site) {
    } else if moves_at_load(s)
        // ld.lld refuses these even when undefined symbols are ignored.
        && (s.shared() || s.cx.common.lld || !s.cx.ignored_undefined(s.gidx))
    {
        refuse_direct(s.cx, s.rela)?;
        out.import(global, ImportKind::AbsRef);
    } else {
        out.import(global, ImportKind::Direct);
    }
    Ok(())
}

/// What a relocation without a GOT slot needs, given the class of its type. Like the scan, it
/// returns how many of the relocations behind this one are done: none.
#[inline(always)]
pub fn import_need(
    options: &X86ScanOptions<'_>,
    class: u8,
    s: &Full<'_>,
    global: GlobalId,
    section: &X86Section<'_>,
    out: &mut Demands,
    site: SectionRelocationId,
) -> Result<usize> {
    let kind = (class >> RK_SHIFT) & RK_MASK;
    if settles_weak(kind, s, section) {
        if s.cx.common.lld || options.publish_weak {
            out.relaxed_imports.push(global);
        }
        if !s.cx.common.lld && section.executable {
            out.import(global, ImportKind::WeakCodeZero);
        }
        return Ok(0);
    }
    match kind {
        RK_DIRECT => direct_need(options, s, global, section, out, site)?,
        RK_ABSREF => out.import(global, ImportKind::AbsRef),
        RK_ABSDIRECT => {
            if s.rtype == R_X86_64_64 || s.cx.obj.elf32 && s.rtype == R_X86_64_32 {
                let stays = section.writable || !s.cx.common.lld && loader_weak(s.cx, s.flags);
                word_need(stays, s, global, out);
            } else {
                fixed_need(global, out);
            }
        }
        RK_PLTCALL => {
            if s.flags & GF_RELAXABLE == 0 {
                out.import(global, ImportKind::PltCall);
            }
        }
        RK_SIZE => size_need(s, global, section, out, site),
        RK_DTPOFF_SH | RK_TLSERR if !binds_tls_here(s, global) => {
            return Err(unsupported_imported_tls(s.cx.obj, s.rela));
        }
        _ => {}
    }
    Ok(0)
}

/// The same for a type on the full path, apart from its GOT slot.
#[inline(always)]
pub fn full_need(
    s: &Full<'_>,
    global: GlobalId,
    section: &X86Section<'_>,
    out: &mut Demands,
    site: SectionRelocationId,
) -> Result<usize> {
    match s.rtype {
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
        R_X86_64_GOTTPOFF
        | R_X86_64_CODE_4_GOTTPOFF
        | R_X86_64_CODE_5_GOTTPOFF
        | R_X86_64_CODE_6_GOTTPOFF
        | R_X86_64_TLSGD
        | R_X86_64_GOTPC32_TLSDESC
        | R_X86_64_CODE_4_GOTPC32_TLSDESC
        | R_X86_64_CODE_5_GOTPC32_TLSDESC
        | R_X86_64_CODE_6_GOTPC32_TLSDESC => out.import(global, ImportKind::Tls),
        R_X86_64_TLSLD | R_X86_64_TPOFF32 | R_X86_64_TPOFF64 | R_X86_64_DTPOFF32 | R_X86_64_DTPOFF64 => {
            if !binds_tls_here(s, global) {
                return Err(unsupported_imported_tls(s.cx.obj, s.rela));
            }
        }
        R_X86_64_PC32 | R_X86_64_PC64 | R_X86_64_PC16 | R_X86_64_PC8 | R_X86_64_GOTOFF64 => {
            if local_relative(s.flags, s.rtype) || kept_pc_word(s, global, section, out, site) {
                return Ok(0);
            }
            if moves_at_load(s) {
                // Absolute symbols select this full path; keep the preemption check.
                refuse_direct(s.cx, s.rela)?;
                out.import(global, ImportKind::AbsRef);
            } else {
                out.import(global, ImportKind::Direct);
            }
        }
        R_X86_64_NONE | R_X86_64_TLSDESC_CALL => {}
        R_X86_64_PLT32 | R_X86_64_PLTOFF64 => {
            if s.flags & GF_RELAXABLE == 0 {
                out.import(global, ImportKind::PltCall);
            }
        }
        R_X86_64_64 => word_need(s.shared() || section.writable, s, global, out),
        R_X86_64_32 | R_X86_64_32S => fixed_need(global, out),
        _ => out.import(global, ImportKind::Direct),
    }
    Ok(0)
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
