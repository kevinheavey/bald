use anyhow::Result;
use bald_elf_abi::Rela;
use bald_elf_types::{
    R_386_8, R_386_16, R_386_32, R_386_32PLT, R_386_GOT32, R_386_GOT32X, R_386_GOTOFF, R_386_GOTPC, R_386_NONE,
    R_386_PC8, R_386_PC16, R_386_PC32, R_386_PLT32, R_386_SIZE32, R_386_TLS_DESC_CALL, R_386_TLS_GD, R_386_TLS_GD_32,
    R_386_TLS_GD_CALL, R_386_TLS_GD_POP, R_386_TLS_GD_PUSH, R_386_TLS_GOTDESC, R_386_TLS_GOTIE, R_386_TLS_IE,
    R_386_TLS_IE_32, R_386_TLS_LDM, R_386_TLS_LDM_32, R_386_TLS_LDM_CALL, R_386_TLS_LDM_POP, R_386_TLS_LDM_PUSH,
    R_386_TLS_LDO_32, R_386_TLS_LE, R_386_TLS_LE_32, SHF_EXECINSTR, SHF_WRITE,
};
use bald_got_key::{GotEntry, GotTarget};
use rustc_hash::FxHashSet;
pub mod tls_models;
use bald_input_types::{FileId, FileRef, GlobalId, ObjectFile, SymbolId};
use bald_layout_placement::ScanTargets;
use bald_layout_types::ImportKind;
use bald_reloc_records::Relocations;
use bald_reloc_scan::{GF_UNDEFINED_WEAK, ScanInputs, ScanResult, dynamic_pc32, ifunc_target, scan_eh_frame_absolute};
use bald_reloc_scan_loop::demands::Demands;
use bald_reloc_scan_loop::{FileCx, Ifunc, RelocScan, Site, scan_file};

/// i386 relocation scan: what each relocation needs from the link (a GOT
/// slot, a PLT entry, a dynamic relocation), refusing by name every type
/// the writer does not carry out.
pub fn scan_file_i386(
    context: &ScanInputs<'_>,
    options: (bool, Option<&bald_args_diagnostics::Diagnostics>),
    file_idx: FileId,
    obj: &ObjectFile,
    placements: ScanTargets<'_>,
) -> Result<ScanResult> {
    scan_with_models(context, options, None, file_idx, obj, placements)
}

/// `diagnostics` is given on the first scan only, so a TLS-model rescan
/// does not repeat its warnings.
fn scan_with_models(
    context: &ScanInputs<'_>,
    (publish_weak, diagnostics): (bool, Option<&bald_args_diagnostics::Diagnostics>),
    initial_exec: Option<&FxHashSet<GotTarget>>,
    file_idx: FileId,
    obj: &ObjectFile,
    placements: ScanTargets<'_>,
) -> Result<ScanResult> {
    let mut arch = I386(context.files, publish_weak, initial_exec, 0, diagnostics);
    let mut result = scan_file(&mut arch, &context.common, file_idx, obj, placements)?;
    result.i386_tls_models = arch.3;
    Ok(result)
}
/// Input files, publish weak, initial-exec targets, TLS models seen, and
/// where to warn (taken after the first warning, which is once per input).
struct I386<'a, 'models>(
    &'a [FileRef<'a>],
    bool,
    Option<&'models FxHashSet<GotTarget>>,
    u8,
    Option<&'models bald_args_diagnostics::Diagnostics>,
);
impl I386<'_, '_> {
    fn initial_exec(&self, site: &Site<'_>) -> bool {
        self.2.is_some_and(|targets| targets.contains(&site.got_target()))
    }
}

/// `foo@GOT` with no base register (`lea foo@GOT, %ecx`, `movl foo@GOT,
/// %eax`) asks for the GOT slot's absolute address, which PIC output cannot
/// provide; -fPIC would not help, the operand has to name a GOT base register.
#[cold]
#[inline(never)]
fn got32_without_base_error(obj: &ObjectFile, rtype: u32, symbol: SymbolId) -> anyhow::Error {
    let name = bald_reloc_scan::symbol_name(obj, symbol.index());
    bald_error::unsupported(format!(
        "{}: {} against `{name}` without a base register needs the GOT's absolute address, \
         which position-independent output cannot provide; address the slot through the GOT \
         base register instead (`{name}@GOT(%reg)`)",
        obj.name,
        bald_elf_i386::rtype_name(rtype),
    ))
}

/// The refusal for an `R_386_16`/`R_386_8` in PIC output, out of line so
/// the scan loop keeps its `Site` in registers.
#[cold]
#[inline(never)]
fn narrow_pic_error(obj: &ObjectFile, rtype: u32, symbol: SymbolId) -> anyhow::Error {
    bald_reloc_scan::pic_error(
        bald_elf_i386::rtype_name,
        obj,
        rtype,
        symbol.index(),
        "cannot be used in a position-independent output",
    )
}

#[cold]
#[inline(never)]
fn narrow_pic_warning(
    diagnostics: &bald_args_diagnostics::Diagnostics,
    obj: &ObjectFile,
    rtype: u32,
    symbol: SymbolId,
) {
    diagnostics.warn(format_args!(
        "{}: {} against `{}` in a position-independent output holds its link-time address; \
         the output is wrong if it is loaded at another address",
        obj.name,
        bald_elf_i386::rtype_name(rtype),
        bald_reloc_scan::symbol_name(obj, symbol.index()),
    ));
}

#[cold]
#[inline(never)]
fn relative_ifunc_error(s: Site<'_>, rtype: u32) -> anyhow::Error {
    bald_error::unsupported(format!(
        "{}: relocation {} against STT_GNU_IFUNC symbol `{}` isn't supported in a \
         position-independent output",
        s.cx.obj.name,
        bald_elf_i386::rtype_name(rtype),
        s.symbol_name()
    ))
}

/// What an executable's R_386_PC32 naming `global`, which a shared library
/// defines, binds to.
enum Pc32 {
    /// A dynamic R_386_PC32 the loader fills: lld's choice wherever a record
    /// may write (writable data, or any section under `-z notext`), GNU
    /// ld's for a variable in writable data or under `-z nocopyreloc`.
    /// Neither needs a copy, so a protected variable works too.
    Loader,
    /// The function's PLT entry, not made canonical: GNU ld's choice for
    /// position-dependent code, so a protected function works too. Data
    /// words name the same entry if the code takes its address.
    Plt,
    /// The import's process-wide address: a copy or a canonical PLT entry.
    Address,
}

/// Whether the PC-relative field at `offset` is the target of a `call`, `jmp`
/// or `jcc`: its opcode precedes it and it counts from the next instruction.
fn is_branch(section: &[u8], offset: u64) -> bool {
    let Ok(offset) = usize::try_from(offset) else { return false };
    let Some((before, field)) = section.split_at_checked(offset) else { return false };
    field.starts_with(&(-4_i32).to_le_bytes()) && matches!(before, [.., 0xe8 | 0xe9] | [.., 0x0f, 0x80..=0x8f])
}

#[inline(never)]
fn pc32_import(s: Site<'_>, global: GlobalId, writable: bool) -> Pc32 {
    let flags = s.cx.obj.sections[s.shndx].sh_flags;
    let function = dynamic_pc32(s.cx.common.resolution, global);
    if s.shared() {
        Pc32::Address
    } else if s.cx.common.lld {
        if writable { Pc32::Loader } else { Pc32::Address }
    } else if !function && (s.cx.common.no_copy_reloc || flags & SHF_WRITE != 0) {
        Pc32::Loader
    } else if function && !s.cx.common.pic && flags & SHF_EXECINSTR != 0 {
        Pc32::Plt
    } else {
        Pc32::Address
    }
}

impl RelocScan for I386<'_, '_> {
    type Class = u32;
    /// Whether the section is writable: an absolute word there to an
    /// import stays a symbolic dynamic relocation (and in any section under
    /// `-z notext`, `bald_reloc_scan::notext_words`).
    type Section<'a> = bool;

    // Debug sections are not scanned: a reference from one needs nothing
    // from the link, and a PC-relative one there is no PIC hazard.
    const DEBUG: bool = false;
    // A reference to an STT_GNU_IFUNC symbol resolves to a canonical .iplt
    // stub whose .igot slot the resolver fills.
    const IFUNC: Ifunc = Ifunc::CollectAllocated;

    #[inline(always)]
    fn section(&self, cx: &FileCx<'_>, shndx: usize, _: &Relocations<'_>) -> Result<bool> {
        Ok(cx.obj.sections[shndx].sh_flags & SHF_WRITE != 0 || cx.common.notext_words)
    }

    #[inline(always)]
    fn classify<const IFUNCS: bool>(&self, _: &FileCx<'_>, rela: &Rela, _: bool) -> Result<Option<u32>> {
        let rtype = rela.rtype();
        Ok(Some(rtype))
    }

    /// An absolute address baked into allocated data: base-relative in a
    /// PIC image (R_386_RELATIVE), symbolic when it names an import.
    #[inline(always)]
    fn absolute(&self, rtype: u32) -> bool {
        rtype == R_386_32
    }

    #[inline(always)]
    fn scan(&mut self, rtype: u32, s: &Site<'_>, writable: &mut bool, out: &mut Demands) -> Result<usize> {
        let shared = s.shared();
        if rtype == R_386_PC32
            && !s.cx.common.pic
            && !s.cx.common.lld
            && s.flags() & GF_UNDEFINED_WEAK != 0
            && s.cx.obj.sections[s.shndx].sh_flags & SHF_EXECINSTR != 0
        {
            if let Some(global) = s.gidx() {
                out.import(global, ImportKind::WeakCodeZero);
            }
            return Ok(0);
        }
        match rtype {
            R_386_NONE | R_386_GOTPC => {}
            // An offset in this module's TLS block: none for another
            // module's thread-local (GNU ld: "unresolvable").
            R_386_TLS_LDO_32 => {
                let unresolved_weak = s.gidx().is_some_and(|g| {
                    matches!(s.cx.common.resolution.globals[g.index()].def,
                        bald_resolve_types::Definition::Dynamic { source, weak: true, .. }
                            if source.dso().is_none())
                });
                if !unresolved_weak {
                    s.module_tls_offset(|| bald_elf_i386::rtype_name(rtype))?;
                }
            }
            // A thread-local's offset from the thread pointer is known only
            // in an executable: a library's TLS block goes wherever the
            // loader puts it. lld refuses these; GNU ld would emit a
            // dynamic R_386_TLS_TPOFF for the code to read.
            R_386_TLS_LE | R_386_TLS_LE_32 if shared => {
                return Err(bald_reloc_scan::pic_error(
                    bald_elf_i386::rtype_name,
                    s.cx.obj,
                    rtype,
                    s.si(),
                    "cannot be used with -shared",
                ));
            }
            R_386_TLS_LE | R_386_TLS_LE_32 => s.local_exec(bald_elf_i386::rtype_name)?,
            // A PC- or GOT-relative address of this image's own IFUNC can
            // only be its `.iplt` stub, which in a PIC image jumps through
            // %ebx, so its words take the resolver's answer instead and the
            // two would differ: refused, as by GNU ld.
            R_386_GOTOFF | R_386_PC32 | R_386_PC16 | R_386_PC8
                if s.cx.common.pic
                    && !s.cx.common.lld
                    && (ifunc_target(s.cx.obj, s.cx.global_flags, s.gidx(), s.target()).is_some()
                        || rtype == R_386_GOTOFF
                            && s.gidx().is_some_and(|global| s.cx.common.resolution.defined_ifunc(self.0, global))) =>
            {
                return Err(relative_ifunc_error(*s, rtype));
            }
            // An executable's weak reference nothing defines has size 0, as
            // GNU ld writes it (lld has no i386 SIZE32): a dynamic record
            // naming it would have glibc read a null symbol.
            R_386_SIZE32 if !shared && s.flags() & GF_UNDEFINED_WEAK != 0 => {}
            R_386_SIZE32 => {
                if !s.cx.common.lld {
                    s.not_absolute(bald_elf_i386::rtype_name)?;
                }
                out.size_word(s);
            }
            // Non-PIC code's call to, or address of, a library's function in
            // a PIE: the PLT entry jumps through %ebx, which such code does
            // not set up, so the loader fills the word (a dynamic
            // R_386_PC32, a text relocation in code), as GNU ld and lld do.
            // So does it a weak reference the loader may bind, where a
            // record may write.
            R_386_PC32
                if s.cx.common.pic
                    && !shared
                    && let Some(g) = s.interposable()
                    && (dynamic_pc32(s.cx.common.resolution, g)
                        || (!s.cx.common.lld || *writable)
                            && s.cx.global_flags[g.index()] & GF_UNDEFINED_WEAK != 0) =>
            {
                out.loader_word(s, g);
                // Only unresolved weak words need the direct-zero settlement
                // policy. A DSO function stays symbolic: asking for its
                // canonical address would select an unusable EBX-based PLT.
                if s.cx.global_flags[g.index()] & GF_UNDEFINED_WEAK != 0 {
                    out.import(g, ImportKind::Direct);
                }
            }
            // A shared library's R_386_PC32 to a symbol the loader may bind
            // elsewhere: the loader fills it (a dynamic R_386_PC32), as GNU
            // ld and lld do. In read-only bytes that is a text relocation,
            // refused under -z text (lld's default).
            R_386_PC32
                if shared
                    && s.alloc
                    && let Some(g) = s.interposable()
                    && s.cx.global_flags[g.index()] & (GF_UNDEFINED_WEAK | bald_reloc_scan::GF_RELAXABLE) == 0 =>
            {
                out.loader_word(s, g);
            }
            // Relative to the PC, or to the GOT, which moves with the image
            // the same way. A PIC image cannot reach an absolute symbol
            // like this, nor a shared library a preemptible one through a
            // field no dynamic relocation fills (lld refuses both); an
            // executable gets a canonical PLT or a copy for an import,
            // unless the loader fills the word (`pc32_loader_word`).
            R_386_PC32 => {
                if let Some(g) = s.pc_relative_dso(bald_elf_i386::rtype_name)? {
                    match pc32_import(*s, g, *writable) {
                        Pc32::Loader => {
                            out.has_pc_relative_imports = true;
                            out.loader_word(s, g);
                        }
                        Pc32::Plt => {
                            out.call(s);
                            // A branch asks for no address: pointers in
                            // data then keep the library's own.
                            if !is_branch(s.section_bytes()?, s.rela.r_offset) {
                                out.import(g, ImportKind::PltAddress);
                            }
                        }
                        Pc32::Address => out.address_import(g),
                    }
                } else if s.cx.common.lld
                    && s.flags() & GF_UNDEFINED_WEAK != 0
                    && let Some(global) = s.interposable()
                {
                    out.relaxed_imports.push(global);
                }
            }
            R_386_GOTOFF if shared && !s.cx.common.lld && s.flags() & GF_UNDEFINED_WEAK != 0 => {
                return Err(narrow_pic_error(s.cx.obj, rtype, s.target().sym));
            }
            R_386_GOTOFF
                if !s.cx.common.lld
                    && s.gidx().is_some_and(|g| {
                        let global = &s.cx.common.resolution.globals[g.index()];
                        match global.def {
                            bald_resolve_types::Definition::Section(origin) => {
                                // The scan flags already distinguish SHN_ABS from
                                // section-relative definitions without reading the file.
                                s.cx.global_flags[g.index()]
                                    & (bald_reloc_scan::GF_BASE_REL | bald_reloc_scan::GF_DYNAMIC)
                                    != 0
                                    && (!shared
                                        || global.visibility() != 3
                                        || self.0[origin.file.index()].symbols[origin.sym.index()].sym_type()
                                            != bald_elf_types::STT_FUNC)
                            }
                            bald_resolve_types::Definition::Common { .. } => true,
                            bald_resolve_types::Definition::WeakUndef => !shared,
                            bald_resolve_types::Definition::Absolute { .. }
                            | bald_resolve_types::Definition::LinkerDefined
                            | bald_resolve_types::Definition::DeferredUndef
                            | bald_resolve_types::Definition::Dynamic { .. }
                            | bald_resolve_types::Definition::DiscardedCommon { .. } => false,
                        }
                    }) => {}
            R_386_PC16 | R_386_PC8 | R_386_GOTOFF => {
                out.pc_relative(s, bald_elf_i386::rtype_name)?;
            }
            // An absolute word naming an import or a preemptible export.
            // The loader binds it by name (a symbolic R_386_32) in a PIC
            // image, whose PLT entries are %ebx-relative and so no address
            // another module can call, and in writable data, as GNU ld
            // does. Only an executable's read-only reference takes the
            // linker's own address for an import: a canonical PLT entry
            // for a function, a copy for data.
            R_386_32 => {
                let Some(global) = s.interposable() else {
                    return Ok(0);
                };
                if (!s.cx.common.pic
                    || (!s.shared()
                        && !s.cx.common.lld
                        && s.cx.obj.sections[s.shndx].sh_flags & bald_elf_types::SHF_EXECINSTR != 0))
                    && s.flags() & GF_UNDEFINED_WEAK != 0
                {
                    // Match x86-64: data-only words need no loader name;
                    // a direct word also settles any GOT view to zero.
                    if s.cx.common.lld || self.1 {
                        out.relaxed_imports.push(global);
                    }
                    if !s.cx.common.lld && s.cx.obj.sections[s.shndx].sh_flags & bald_elf_types::SHF_EXECINSTR != 0 {
                        out.import(global, ImportKind::WeakCodeZero);
                    }
                } else if s.cx.common.pic
                    || *writable
                    || (!s.cx.common.lld
                        && s.cx.common.no_copy_reloc
                        && s.dso().is_some_and(|g| !bald_reloc_scan::dynamic_pc32(s.cx.common.resolution, g)))
                {
                    out.import(global, ImportKind::AbsRef);
                } else if let Some(g) = s.dso() {
                    out.import(g, ImportKind::Direct);
                    out.import(g, ImportKind::AbsRef);
                }
            }
            // No dynamic relocation fills a narrow absolute field, so a PIC
            // image cannot point one at anything that moves (lld: "cannot be
            // used against local symbol").
            R_386_16 | R_386_8 => {
                if s.cx.common.pic
                    && (s.moves() || s.cx.common.lld && s.interposable().is_some())
                    && !(!s.cx.common.lld
                        && s.gidx().is_some_and(|g| {
                            matches!(
                                s.cx.common.resolution.globals[g.index()].def,
                                bald_resolve_types::Definition::LinkerDefined
                                    | bald_resolve_types::Definition::Absolute { .. }
                            )
                        }))
                {
                    // GNU ld writes the link-time address of a symbol this
                    // output defines and binds locally, with no dynamic
                    // relocation: right only for an image run at its link
                    // address, such as boot code (syslinux). Follow it, but
                    // say so; lld refuses.
                    if s.cx.common.lld || s.interposable().is_some() || s.dso().is_some() {
                        return Err(narrow_pic_error(s.cx.obj, rtype, s.target().sym));
                    }
                    if let Some(diagnostics) = self.4.take() {
                        narrow_pic_warning(diagnostics, s.cx.obj, rtype, s.target().sym);
                    }
                }
                if let Some(g) = s.dso() {
                    if s.cx.common.lld {
                        out.address_import(g);
                    } else {
                        out.import(g, ImportKind::Direct);
                    }
                }
            }
            // A call through the PLT: an import, or an export of this
            // library that the loader may interpose.
            R_386_PLT32 => {
                s.not_absolute(bald_elf_i386::rtype_name)?;
                out.call(s);
            }
            R_386_32PLT => out.call(s),
            // Without a base register (`movl foo@GOT, %eax`) the field is
            // the slot's absolute address, which a PIC image does not have.
            R_386_GOT32 | R_386_GOT32X => {
                if s.cx.common.pic && !bald_elf_i386::got32_has_base(s.section_bytes()?, s.rela.r_offset) {
                    return Err(got32_without_base_error(s.cx.obj, rtype, s.target().sym));
                }
                // This image's GNU PIC IFUNC uses its existing resolver slot,
                // even when its data-word binding remains interposable.
                if !s.cx.common.lld
                    && s.alloc
                    && s.flags() & (bald_reloc_scan::GF_INTERPOSABLE | bald_reloc_scan::GF_RELAXABLE)
                        != bald_reloc_scan::GF_INTERPOSABLE
                    && ifunc_target(s.cx.obj, s.cx.global_flags, s.gidx(), s.target()).is_none()
                    && bald_elf_i386::got32_use(
                        s.section_bytes()?,
                        s.rela.r_offset,
                        (
                            s.cx.common.pic,
                            bald_reloc_scan::target_moves(s.cx.obj, s.cx.global_flags, s.gidx(), s.target().sym),
                        ),
                        rtype,
                        s.rela.r_addend,
                    ) != bald_elf_i386::Got32Use::Slot
                {
                    return Ok(0);
                }
                if s.cx.common.lld
                    || !s.cx.common.pic
                    || !s.alloc
                    || ifunc_target(s.cx.obj, s.cx.global_flags, s.gidx(), s.target()).is_none()
                {
                    out.got_address(s);
                }
            }
            // Initial-exec: a GOT slot holding the TP-relative offset,
            // filled by the loader for an imported thread-local. `@indntpoff`
            // names the slot by its absolute address, which a PIC image has
            // not got: an executable's own thread-local relaxes to
            // local-exec instead (GNU ld and lld). Other forms retain a slot;
            // its absolute address in PIC output needs a text relocation.
            R_386_TLS_IE | R_386_TLS_GOTIE
                if !shared
                    && s.interposable().is_none()
                    && bald_elf_i386::ie_relaxable(s.section_bytes()?, s.rela.r_offset, rtype) => {}
            R_386_TLS_IE if s.cx.common.pic && s.cx.common.lld && !*writable => {
                return Err(bald_reloc_scan::pic_error(
                    bald_elf_i386::rtype_name,
                    s.cx.obj,
                    rtype,
                    s.si(),
                    "cannot be used in a position-independent output",
                ));
            }
            R_386_TLS_IE | R_386_TLS_GOTIE => {
                self.3 |= 1;
                out.tp_offset(s);
                if rtype == R_386_TLS_IE && s.cx.common.pic && s.alloc {
                    out.absolute.push(bald_input_types::SectionRelocationId::from_usize_unchecked(s.shndx, s.index));
                }
            }
            // `@gottpoff`: code subtracts the slot from the thread pointer,
            // so it holds the offset negated.
            R_386_TLS_IE_32
                if !shared
                    && !s.cx.common.lld
                    && s.interposable().is_none()
                    && bald_elf_i386::ie_relaxable(s.section_bytes()?, s.rela.r_offset, rtype) => {}
            R_386_TLS_IE_32 => out.slot(GotEntry::NegTpOff(s.got_target()), s.interposable()),
            // General dynamic: a two-word tls_index the loader fills,
            // read by __tls_get_addr.
            // An executable relaxes a local thread-local's sequence (and
            // any LD sequence) to local-exec: no slot, no call — and the
            // `___tls_get_addr` call that follows is gone. An imported
            // thread-local's GD sequence relaxes to initial-exec instead
            // (GNU ld and lld): GNU ld uses a slot of the negated TP offset,
            // lld the plain one, as Android's loader does not know
            // R_386_TLS_TPOFF32.
            R_386_TLS_GD | R_386_TLS_LDM
                if (!shared || rtype == R_386_TLS_GD && self.initial_exec(s))
                    && bald_i386_tls::relaxable(s.section_bytes()?, s.relas, s.index, |symbol| {
                        s.cx.obj.symbols.get(symbol as usize).is_some_and(|symbol| {
                            let name = s.cx.obj.sym_name_tail(symbol);
                            name.starts_with(b"___tls_get_addr\0") || name.starts_with(b"___tls_get_addr@")
                        })
                    })
                    .is_some() =>
            {
                if rtype == R_386_TLS_GD && (shared || s.interposable().is_some()) {
                    if s.cx.common.lld || self.initial_exec(s) {
                        out.tp_offset(s);
                    } else {
                        self.3 |= 2;
                        out.slot(GotEntry::NegTpOff(s.got_target()), s.interposable());
                    }
                }
                return Ok(1);
            }
            // `@tlsgd` names the tls_index for `leal` to pass by address.
            // Any other instruction (`movl x@tlsgd(,%ebx,1), %eax`) passes
            // its contents: neither relaxable nor correct as it stands.
            R_386_TLS_GD if !tlsgd_lea(s.section_bytes()?, s.rela.r_offset) => {
                anyhow::bail!(
                    "{}: R_386_TLS_GD against `{}` at offset {:#x} is not in a `leal` instruction, \
                     which the general-dynamic sequence needs",
                    s.cx.obj.name,
                    String::from_utf8_lossy(s.cx.obj.sym_name(&s.cx.obj.symbols[s.si()])),
                    { s.rela.r_offset }
                );
            }
            R_386_TLS_GD | R_386_TLS_GD_32 => {
                self.3 |= 2;
                out.tls_index(s);
            }
            // Local dynamic: one tls_index for the module.
            R_386_TLS_LDM | R_386_TLS_LDM_32 => out.got.push(GotEntry::TlsLdIndex),
            // TLS descriptors (`-mtls-dialect=gnu2`): a two-word descriptor
            // the loader fills (R_386_TLS_DESC). An executable relaxes the
            // sequence, as GNU ld and lld do: to initial-exec, a slot of the
            // TP offset, for an import; to local-exec, no slot, for its own.
            R_386_TLS_GOTDESC if shared && self.initial_exec(s) => out.tp_offset(s),
            R_386_TLS_GOTDESC if shared => {
                self.3 |= 2;
                out.slot(GotEntry::TlsDesc(s.got_target()), s.interposable())
            }
            R_386_TLS_GOTDESC if s.interposable().is_some() => out.tp_offset(s),
            R_386_TLS_GOTDESC => {}
            // The pieces of the GD/LD/TLSDESC call sequences that carry no
            // value of their own.
            R_386_TLS_GD_PUSH | R_386_TLS_GD_CALL | R_386_TLS_GD_POP | R_386_TLS_LDM_PUSH | R_386_TLS_LDM_CALL
            | R_386_TLS_LDM_POP | R_386_TLS_DESC_CALL => {}
            other => {
                return Err(bald_error::unsupported(format!(
                    "{}: {} is not implemented for i386",
                    s.cx.obj.name,
                    bald_elf_i386::rtype_name(other)
                )));
            }
        }
        Ok(0)
    }

    /// A non-PIC object's frames name their personality routine with an
    /// absolute word: an executable gives an imported one its own address.
    #[inline]
    fn eh_frame(&mut self, cx: &FileCx<'_>, shndx: usize, out: &mut Demands) -> Result<()> {
        if cx.common.pic && !cx.common.lld {
            return bald_reloc_scan_eh::scan_eh_frame(cx, shndx, out, bald_elf_i386::rtype_name, |rtype| match rtype {
                R_386_32 => bald_eh_field::EhField::Absolute,
                R_386_PC32 => bald_eh_field::EhField::PcRelative,
                _ => bald_eh_field::EhField::Other,
            });
        }
        scan_eh_frame_absolute(
            cx.common,
            cx.common.pic,
            cx.obj,
            cx.file,
            shndx,
            (R_386_32, R_386_PC32),
            &mut out.imports,
        )
    }
}

/// Whether the field at `offset` is the displacement of a `leal`: after
/// its ModRM byte, or after a SIB byte (`x@tlsgd(,%ebx,1)`).
#[cold]
fn tlsgd_lea(section: &[u8], offset: u64) -> bool {
    let Ok(offset) = usize::try_from(offset) else { return false };
    let byte = |back: usize| offset.checked_sub(back).and_then(|at| section.get(at).copied());
    byte(2) == Some(0x8d) && byte(1).is_some_and(|modrm| modrm & 7 != 4)
        || byte(3) == Some(0x8d) && byte(2).is_some_and(|modrm| modrm & 0xc7 != 0xc4 && modrm & 7 == 4)
}
