#![forbid(unsafe_code)]

use anyhow::Result;
use bald_elf_types::{Arch, R_X86_64_NONE};
use bald_input_types::ObjectFile;
use bald_output_apply_aarch64 as aarch64;
use bald_output_apply_errors::located_reloc_err;
use bald_output_apply_merge::{self as merge, MergeSlot};
use bald_output_apply_riscv64 as riscv64;
use bald_output_apply_routing::{discarded, tls};
use bald_output_apply_types::{Job, RelocationLayout};
use bald_output_apply_x86_64_section as x86_64;
use bald_resolve_types::Resolution;
use bald_veneer_routes::calls::{Backend, Visitor};
/// Resolution state for fresh allocated sections with eager relocations and no edits.
/// The common x86-64 case can start directly in the scalar loop.
pub struct FreshFile<'a, 'link> {
    obj: &'a ObjectFile<'link>,
    resolution: &'a Resolution<'link>,
    layout: &'a RelocationLayout<'a, 'link>,
    x86: Option<x86_64::FileRelocations<'a>>,
}

impl<'a, 'link> FreshFile<'a, 'link> {
    #[inline]
    pub fn new(
        obj: &'a ObjectFile<'link>,
        resolution: &'a Resolution<'link>,
        layout: &'a RelocationLayout<'a, 'link>,
        file: usize,
    ) -> Option<Self> {
        if !layout.lld
            || !layout.deletions.is_empty()
            || !obj.lazy_relas.is_empty()
            || layout.report_errors.is_some()
            || layout.dynamic.as_ref().and_then(|d| d.recovered_direct).is_some()
        {
            return None;
        }
        // Only the ordinary executable route can bypass the post-pass that clears
        // dynamic places. Shared links and jump rewrites also need section-specific checks.
        let x86 = (layout.arch == Arch::X86_64
            && layout.x86_jump_flips.is_empty()
            && !layout.dynamic.as_ref().is_some_and(|dynamic| dynamic.shared)
            && layout.unapplied.is_none_or(|places| places.apply_relative))
        .then(|| x86_64::FileRelocations::new(layout, file));
        Some(Self { obj, resolution, layout, x86 })
    }

    /// Relocate a small allocated input that has just been copied into its final range.
    #[inline(always)]
    pub fn apply(&self, par: &bald_par::Par, job: &Job, dst: &mut [u8], src: &'link [u8]) -> Result<()> {
        let index = job.section.section().index();
        debug_assert_ne!(self.obj.sections[index].sh_flags & bald_elf_types::SHF_ALLOC, 0);
        if self.obj.relas.get(index).is_empty() {
            return Ok(());
        }
        if let Some(x86) = &self.x86 {
            x86.apply(job, dst, self.obj, self.resolution, self.layout, src)
        } else {
            apply_relocations(par, job, dst, self.obj, self.resolution, self.layout, src)
        }
    }
}

pub fn apply_relocations<'link>(
    par: &bald_par::Par,
    job: &Job,
    dst: &mut [u8],
    obj: &ObjectFile<'link>,
    resolution: &Resolution<'link>,
    layout: &RelocationLayout<'_, 'link>,
    src: &'link [u8],
) -> Result<()> {
    if layout.report_errors.is_some() {
        return refused::apply_reporting(par, job, dst, obj, resolution, layout, src);
    }
    apply::<false>(par, job, dst, obj, resolution, layout, src)
}

/// `PROBE`: only find out whether it fails, with some of the relocations. The
/// places to clear are known by their index among all of them.
#[inline(always)]
fn apply<'link, const PROBE: bool>(
    par: &bald_par::Par,
    job: &Job,
    dst: &mut [u8],
    obj: &ObjectFile<'link>,
    resolution: &Resolution<'link>,
    layout: &RelocationLayout<'_, 'link>,
    src: &'link [u8],
) -> Result<()> {
    let filtered = match layout.dynamic.as_ref().and_then(|dynamic| dynamic.recovered_direct) {
        Some(sites) => bald_reloc_recovery::filter::object(obj, job.section, sites)?,
        None => None,
    };
    let obj = filtered.as_ref().unwrap_or(obj);
    let shndx = job.section.section().index();
    let unwrapped = match layout.debug_view() {
        Some(view)
            if obj.sections[shndx].sh_flags & bald_elf_types::SHF_ALLOC == 0
                && bald_layout_types::DebugTables::read_by(obj.section_name(&obj.sections[shndx])) =>
        {
            Some(view)
        }
        _ => None,
    };
    let layout = unwrapped.as_ref().unwrap_or(layout);
    apply_section(par, job, dst, obj, resolution, layout, src)?;
    match layout.unapplied {
        Some(unapplied) if !PROBE && (!unapplied.apply_relative || !layout.arch.is_x86_64()) => {
            bald_output_apply_routing::unapplied::clear_dynamic_places(job, dst, obj, resolution, layout, unapplied)
        }
        Some(_) | None => Ok(()),
    }
}

// One marker per instruction set handled by the shared loop. Byte order
// stays separate because the site writers take it as a const generic.
trait Target {
    const FAMILY: Arch;
}
macro_rules! targets {
    ($($name:ident),+) => {$(
        struct $name;
        impl Target for $name {
            const FAMILY: Arch = Arch::$name;
        }
    )+};
}
targets!(X86, Arm, Sh4, S390x, M68k, Aarch64, Amdgpu);

mod amdgpu;
pub mod refused;

fn apply_section<'link>(
    par: &bald_par::Par,
    job: &Job,
    dst: &mut [u8],
    obj: &ObjectFile<'link>,
    resolution: &Resolution<'link>,
    layout: &RelocationLayout<'_, 'link>,
    src: &'link [u8],
) -> Result<()> {
    if obj.lazy_relas.is_empty() && obj.relas.get(job.section.section().index()).is_empty() {
        return Ok(());
    }
    let merge_first = || {
        layout.many_merge_frags && obj.sections[job.section.section().index()].sh_flags & bald_elf_types::SHF_ALLOC == 0
    };
    match layout.arch {
        Arch::Riscv64 | Arch::Riscv32 | Arch::Riscv64Be | Arch::Riscv32Be => {
            let merge_layout = merge::MergeLayout::new(layout, job, obj, resolution);
            let state = merge::LazyMerge::new(job, obj, &merge_layout);
            let merged = |sym, addend| state.resolve(sym, addend);
            if layout.arch.big_endian() {
                return riscv64::apply_section::<true>(job, dst, obj, resolution, layout, src, merged);
            }
            riscv64::apply_section::<false>(job, dst, obj, resolution, layout, src, merged)
        }
        Arch::Ppc64 | Arch::Ppc64Be | Arch::Ppc64V1 => {
            bald_output_apply_ppc64::apply_section(job, dst, obj, resolution, layout, src)
        }
        Arch::Ppc32 | Arch::Sparc64 | Arch::LoongArch32 | Arch::LoongArch64 => {
            let merge_layout = merge::MergeLayout::new(layout, job, obj, resolution);
            let mut slot = MergeSlot::<false>::empty();
            let mut state = slot.bind(job, obj, &merge_layout);
            let merged = |sym, addend| state.resolve(sym, addend);
            if layout.arch == Arch::Ppc32 {
                bald_output_apply_ppc32::apply_section(job, dst, obj, resolution, layout, merged)
            } else if layout.arch == Arch::Sparc64 {
                bald_output_apply_sparc64::apply_section(job, dst, obj, resolution, layout, merged)
            } else {
                bald_output_apply_loongarch64::apply_section(job, dst, obj, resolution, layout, src, merged)
            }
        }
        Arch::Aarch64 => layout.veneer_route.visit(Aarch64Section::<false> { job, dst, obj, resolution, layout, src }),
        Arch::Aarch64Be => layout.veneer_route.visit(Aarch64Section::<true> { job, dst, obj, resolution, layout, src }),
        Arch::Sh4 => apply_relocations_arch::<Sh4, false, false>(job, dst, obj, resolution, layout, src, ()),
        Arch::Sh4Be => apply_relocations_arch::<Sh4, false, true>(job, dst, obj, resolution, layout, src, ()),
        Arch::S390x => apply_relocations_arch::<S390x, false, false>(job, dst, obj, resolution, layout, src, ()),
        Arch::Amdgpu => apply_relocations_arch::<Amdgpu, false, false>(job, dst, obj, resolution, layout, src, ()),
        Arch::M68k => apply_relocations_arch::<M68k, false, false>(job, dst, obj, resolution, layout, src, ()),
        Arch::Arm => apply_relocations_arch::<Arm, false, false>(job, dst, obj, resolution, layout, src, ()),
        Arch::ArmBe => apply_relocations_arch::<Arm, false, true>(job, dst, obj, resolution, layout, src, ()),
        Arch::X86 if merge_first() => {
            apply_relocations_arch::<X86, true, false>(job, dst, obj, resolution, layout, src, ())
        }
        Arch::X86 => apply_relocations_arch::<X86, false, false>(job, dst, obj, resolution, layout, src, ()),
        Arch::X86_64 | Arch::X32 => x86_64::apply(par, job, dst, obj, resolution, layout, src),
    }
}
struct Aarch64Section<'a, 'data, 'link, const BE: bool> {
    job: &'a Job,
    dst: &'a mut [u8],
    obj: &'a ObjectFile<'link>,
    resolution: &'a Resolution<'link>,
    layout: &'a RelocationLayout<'data, 'link>,
    src: &'link [u8],
}
impl<const BE: bool> Visitor for Aarch64Section<'_, '_, '_, BE> {
    type Output = Result<()>;
    fn apply(self, backend: impl Backend) -> Self::Output {
        // Unallocated (debug) sections hold no calls: take the data-only loop.
        if self.obj.sections[self.job.section.section().index()].sh_flags & bald_elf_types::SHF_ALLOC == 0 {
            self.run(bald_veneer_routes::calls::Absolute(backend))
        } else {
            self.run(backend)
        }
    }
}
impl<const BE: bool> Aarch64Section<'_, '_, '_, BE> {
    fn run(self, backend: impl Backend) -> Result<()> {
        apply_relocations_arch::<Aarch64, false, BE>(
            self.job,
            self.dst,
            self.obj,
            self.resolution,
            self.layout,
            self.src,
            backend,
        )
    }
}
fn apply_relocations_arch<'link, T: Target, const MERGE_FIRST: bool, const BE: bool>(
    job: &Job,
    dst: &mut [u8],
    obj: &ObjectFile<'link>,
    resolution: &Resolution<'link>,
    layout: &RelocationLayout<'_, 'link>,
    src: &'link [u8],
    backend: impl Backend,
) -> Result<()> {
    let discarded_location =
        apply_relocations_loop::<T, MERGE_FIRST, BE>(job, dst, obj, resolution, layout, src, backend)?;
    if discarded_location {
        bald_output_debug_relocs::preserve_section(job, dst, obj, layout, src)?;
    }
    Ok(())
}
fn apply_relocations_loop<'link, T: Target, const MERGE_FIRST: bool, const BE: bool>(
    job: &Job,
    dst: &mut [u8],
    obj: &ObjectFile<'link>,
    resolution: &Resolution<'link>,
    layout: &RelocationLayout<'_, 'link>,
    src: &'link [u8],
    backend: impl Backend,
) -> Result<bool> {
    let routes = backend
        .prepare(layout.veneer_route)
        .ok_or_else(|| anyhow::anyhow!("internal error: call-route backend changed during writing"))?;
    let shndx = job.section.section().index();
    let relas = obj.relas_scratch(shndx)?;
    let relas = &relas.view();
    if relas.is_empty() {
        return Ok(false);
    }
    // Keep the common length in the loop, including across calls to the
    // debug relocation handler. Both tables use the same symbol guard.
    let values = layout.values[job.section.file().index()];
    let symbol_flags = &layout.symbol_flags[job.section.file().index()][..values.len()];
    let tp = layout.tp_addr as i64;
    let shared_dyn = layout.dynamic.as_ref().filter(|dynamic| dynamic.shared);
    let weak_calls = layout.dynamic.is_some()
        && obj.sections[shndx].sh_flags
            & if matches!(T::FAMILY, Arch::Arm | Arch::Aarch64) {
                bald_elf_types::SHF_ALLOC
            } else {
                bald_elf_types::SHF_EXECINSTR
            }
            != 0;
    let merge_layout = merge::MergeLayout::new(layout, job, obj, resolution);
    let mut slot = MergeSlot::<MERGE_FIRST>::empty();
    let mut merge_state = slot.bind(job, obj, &merge_layout);
    let section_deletions = layout.deletions.section(job.section);
    let unallocated = obj.sections[shndx].sh_flags & bald_elf_types::SHF_ALLOC == 0;
    let arm_debug = matches!(T::FAMILY, Arch::Arm) && unallocated;
    let tombstone = if unallocated {
        bald_output_apply_routing::discarded::tombstone(obj, job.section.section(), layout.dead_reloc, layout.lld)
            .map(|value| value as i64)
    } else {
        None
    };
    let tls_offsets = layout.lld && layout.tls_vaddr != 0;
    let debug_tombstones = bald_output_debug_relocs::Tombstones::new(obj, layout, job);
    let dtp_relocs = tls::DtpRelocations::new(layout.arch);
    let mut twins = bald_output_apply_routing::KeptTwinCache::new(obj, layout, job);
    let mut discarded_location = false;
    let (mut i, end) = (0, relas.len());
    let mut aarch64_plt = None;
    let mut decoded = std::mem::MaybeUninit::uninit();
    // Nonzero B and BL targets in an allocated section
    // are settled here. Zero targets, shared-library calls and rewritten
    // branch chains still need the ordinary symbol and routing decisions.
    let direct_branches = matches!(T::FAMILY, Arch::Aarch64)
        && !MERGE_FIRST
        && !unallocated
        && section_deletions.is_none()
        && layout.branch_routes.is_none()
        && shared_dyn.is_none()
        && debug_tombstones.is_none();
    while i < end {
        let rela = relas.at_with_scratch(i, &mut decoded);
        i += 1;
        if direct_branches
            && matches!(rela.rtype(), bald_elf_types::R_AARCH64_CALL26 | bald_elf_types::R_AARCH64_JUMP26)
            && rela.r_offset as usize <= dst.len()
            && let sym = rela.sym() as usize
            && let Some(&value) = values.get(sym)
            && value.resolved_value() != 0
            && symbol_flags[sym] & (bald_input_types::symbol_flags::DEFERRED | bald_input_types::symbol_flags::MERGE)
                == 0
        {
            let target = (value.resolved_value(), rela.r_addend);
            bald_output_apply_aarch64_site::branch_at(dst, job, rela.r_offset, target, routes, &|what| {
                located_reloc_err(obj, (shndx, rela.r_offset), rela.rtype(), sym, what)
            })?;
            continue;
        }
        if section_deletions.is_some_and(|d| d.erased(rela.r_offset)) {
            continue;
        }
        let off = match section_deletions {
            // An unwind table keeps entries after deleted ones.
            Some(deleted) if matches!(T::FAMILY, Arch::Arm) => deleted.remap(rela.r_offset.into()).get(),
            _ => rela.r_offset,
        } as usize;
        let rtype = rela.rtype();
        if off > dst.len() {
            return Err(bald_output_apply_errors::outside_section(obj, rela.r_offset, dst.len()));
        }
        if rtype == R_X86_64_NONE {
            if !layout.lld {
                bald_reloc_recovery::preflight::none(obj, job, layout, (rela.sym() as usize, rela.r_offset))?;
            }
            continue;
        }
        if matches!(T::FAMILY, Arch::S390x) && !layout.shared && bald_output_apply_s390x::relaxed_call(relas, i - 1) {
            continue;
        }
        let symbol_id = bald_input_types::SymbolId::from_u32(rela.sym());
        let sym_idx = symbol_id.index();
        if sym_idx >= values.len() {
            return Err(bald_output_apply_errors::bad_symbol(obj, sym_idx));
        }
        if let Some(debug) = &debug_tombstones
            && let Some(value) = debug.value(obj, layout, resolution, job, sym_idx)
            && debug.write(rtype, dst, off, value)?
        {
            continue;
        }
        let (mut value, is_merge) = if merge_state.cached_symbol(sym_idx) {
            (0, true)
        } else {
            merge::symbol_value::<MERGE_FIRST>(obj, values, symbol_flags, symbol_id)?
        };
        let mut a = rela.r_addend;
        let mut s;
        let err = |what: &str| located_reloc_err(obj, (shndx, rela.r_offset), rtype, sym_idx, what);
        // A section symbol's merge fragment depends on S+A, not S alone.
        if is_merge {
            let merged = merge_state.resolve(sym_idx, a)?;
            s = merged as i64;
            a = 0;
        } else {
            if value == 0 {
                if symbol_flags[sym_idx] & bald_input_types::symbol_flags::DISCARDED != 0 {
                    discarded_location = true;
                    if unallocated {
                        if let Some(tombstone) = tombstone {
                            match twins.find(symbol_id, rela.r_offset)? {
                                Some(twin) => value = twin,
                                None if dtp_relocs.write_tombstone(rtype, dst, off, tombstone) => {
                                    continue;
                                }
                                None if bald_output_apply_util::discarded_field(
                                    layout.arch,
                                    layout.lld,
                                    rtype,
                                    dst,
                                    off,
                                    tombstone,
                                )? =>
                                {
                                    continue;
                                }
                                None if layout.lld && !tls::absolute(layout.arch, rtype) => {}
                                None => a = narrow_tombstone(layout.arch, rtype, tombstone),
                            }
                        }
                    } else {
                        match discarded::check(obj, job, layout, sym_idx, rela.r_offset)? {
                            discarded::DiscardedRelocationAction::ZeroAddend => a = 0,
                            discarded::DiscardedRelocationAction::KeepAddend => {}
                        }
                    }
                } else if bald_output_apply_routing::forced_import_field(obj, resolution, layout, job, symbol_id, rtype)
                {
                    continue;
                }
            }
            if tls_offsets
                && symbol_flags[sym_idx] & bald_input_types::symbol_flags::TLS != 0
                && tls::absolute(layout.arch, rtype)
            {
                value = value.wrapping_sub(tls::tls_base(layout, true, symbol_flags[sym_idx]));
            }
            s = value as i64;
            // Zero-valued weak/imported calls (globals only) use the PLT; address references retain zero.
            if weak_calls
                && s == 0
                && sym_idx >= obj.first_global
                && let Some(address) =
                    bald_output_apply_routing::weak_call_plt(obj, resolution, layout, job, symbol_id, rtype)
            {
                s = address;
            }
        }
        if matches!(T::FAMILY, Arch::Aarch64)
            && backend.absolute_fields()
            && matches!(rtype, bald_elf_types::R_AARCH64_ABS32 | bald_elf_types::R_AARCH64_ABS64)
        {
            // LLD accepts a signed ABS32/ABS16 value that GNU rejects.
            bald_output_apply_aarch64::apply_with_mode::<BE>(
                dst,
                bald_output_apply_aarch64::ApplyInput {
                    offset: off,
                    rtype,
                    symbol: s,
                    addend: a,
                    place: 0,
                    thread_pointer: 0,
                    shared: false,
                    got_slot: None,
                    got_addr: 0,
                },
                layout.lld,
                &err,
            )?;
            continue;
        }
        let p = (job.addr + off as u64) as i64;
        if matches!(T::FAMILY, Arch::Aarch64)
            && let Some(dynamic) = shared_dyn
            && sym_idx >= obj.first_global
            && matches!(
                rtype,
                bald_elf_types::R_AARCH64_CALL26
                    | bald_elf_types::R_AARCH64_PLT32
                    | bald_elf_types::R_AARCH64_JUMP26
                    | bald_elf_types::R_AARCH64_CONDBR19
                    | bald_elf_types::R_AARCH64_TSTBR14
            )
            && let Some(address) = bald_output_apply_routing::aarch64_call_plt(symbol_id, &mut aarch64_plt, |symbol| {
                let global = resolution.file_globals[job.section.file().index()][symbol.index() - obj.first_global];
                dynamic.plt_addr(layout.outsecs, global)
            })
        {
            s = address;
        }
        // Short branches need neither GOT/TLS selection nor veneer routing.
        if matches!(T::FAMILY, Arch::Aarch64)
            && matches!(rtype, bald_elf_types::R_AARCH64_CONDBR19 | bald_elf_types::R_AARCH64_TSTBR14)
        {
            // Like B/BL, an unresolved weak branch falls through when no
            // PLT entry can bind it. This matches lld's P+4 treatment.
            let unresolved = (s == 0 && sym_idx >= obj.first_global)
                .then(|| {
                    let g = resolution.file_globals[job.section.file().index()][sym_idx - obj.first_global];
                    (&resolution.globals[g.index()], resolution.values.get(g))
                })
                .filter(|(g, value)| g.is_undefined_weak(*value));
            if !layout.lld && unresolved.is_some_and(|(g, value)| !g.is_unbound_weak(value)) {
                return Err(err("conditional branch to undefined symbol not allowed"));
            }
            let displacement =
                if unresolved.is_some() { if layout.lld { 4 } else { 0 } } else { s.wrapping_add(a).wrapping_sub(p) };
            aarch64::short_branch(
                dst,
                off,
                displacement,
                rtype == bald_elf_types::R_AARCH64_CONDBR19,
                layout.lld,
                &err,
            )?;
            continue;
        }
        // GOTOFF already has its settled S and A; it needs no GOT slot,
        // TLS model or dynamic-word selection. i386 arithmetic wraps at 32 bits.
        if matches!(T::FAMILY, Arch::X86) && rtype == bald_elf_types::R_386_GOTOFF {
            let end =
                off.checked_add(4).filter(|&end| end <= dst.len()).ok_or_else(|| err("has out-of-bounds offset"))?;
            let value = s.wrapping_add(a).wrapping_sub(layout.got_base as i64) as u32;
            dst[off..end].copy_from_slice(&value.to_le_bytes());
            continue;
        }
        let site = bald_output_apply_types::site::Site {
            job,
            obj,
            resolution,
            layout,
            rela,
            shared_dyn,
            symbol: s,
            addend: a,
        };
        if matches!(T::FAMILY, Arch::Aarch64) {
            // A proven TLS pair or rewritten general-dynamic call consumes the next relocation.
            i += usize::from(bald_output_apply_aarch64_site::apply_site::<BE>(
                dst,
                site,
                &err,
                routes,
                (relas, i - 1, src),
            )?);
            continue;
        }
        if matches!(T::FAMILY, Arch::S390x) {
            bald_output_apply_s390x::site::apply_site(
                dst,
                bald_output_apply_s390x::site::Site {
                    job,
                    obj,
                    resolution,
                    layout,
                    rela,
                    shared_dyn,
                    offset: off,
                    sym_idx,
                    symbol: s,
                    addend: a,
                    place: p,
                },
                &err,
            )?;
            continue;
        }
        if matches!(T::FAMILY, Arch::Amdgpu) {
            amdgpu::apply(&mut dst[off..], site, p, &err)?;
            continue;
        }
        if matches!(T::FAMILY, Arch::M68k) {
            bald_output_apply_m68k::site::apply_site(dst, site, &err)?;
            continue;
        }
        if matches!(T::FAMILY, Arch::Sh4) {
            bald_output_apply_sh4::site::apply_site::<BE>(dst, site, &err)?;
            continue;
        }
        if matches!(T::FAMILY, Arch::Arm) {
            // A debug section's words are link-time values nothing loads or
            // relocates again: S + A, with none of the branch, GOT and
            // dynamic analysis an allocated word needs.
            if arm_debug && rtype == bald_elf_types::R_ARM_ABS32 {
                let word = dst.get_mut(off..off + 4).ok_or_else(|| err("has out-of-bounds offset"))?;
                bald_elf_arm::store::<BE>(word, bald_elf_arm::Field::Word, (s + a) as u32);
                continue;
            }
            let input = bald_output_apply_arm_site::ApplyInput {
                job,
                obj,
                resolution,
                layout,
                rela,
                shared_dyn,
                off,
                rtype,
                sym_idx,
                symbol: s,
                addend: a,
                place: p,
                thread_pointer: tp,
            };
            if bald_elf_arm::static_base_relative(rtype) {
                bald_output_apply_arm_site::apply_arm_static_base::<BE>(dst, input)?;
            } else {
                bald_output_apply_arm_site::apply_arm::<BE>(dst, input)?;
            }
            continue;
        }
        if matches!(T::FAMILY, Arch::X86)
            && (rtype == bald_elf_types::R_386_TLS_GD || rtype == bald_elf_types::R_386_TLS_LDM)
            && let Some(tls) =
                bald_output_apply_routing::i386_relaxed_tls(obj, resolution, layout, job, relas, i - 1, src)?
        {
            // As the scan decided; the call's relocation is consumed here.
            if let Some(slot) = tls.initial_exec {
                bald_i386_tls::gd_to_ie(dst, off, tls.call, slot, tls.positive);
            } else if rtype == bald_elf_types::R_386_TLS_GD {
                bald_i386_tls::gd_to_le(dst, off, tls.call, if tls.weak { 0 } else { (s - tp) as i32 });
            } else {
                bald_i386_tls::ld_to_le(dst, off, tls.call, (tp - layout.tls_vaddr as i64) as u32);
            }
            i += 1;
            continue;
        }
        // Every other target continued above.
        bald_output_apply_i386::site::apply_site(dst, site, &err)?;
    }
    Ok(discarded_location)
}
/// A discarded field whose tombstone goes through the ordinary path, which
/// writes the value truncated to the field, which a range check would
/// otherwise refuse.
#[cold]
fn narrow_tombstone(arch: Arch, rtype: u32, tombstone: i64) -> i64 {
    let word = arch.is_32bit()
        || arch.is_aarch64() && rtype == bald_elf_types::R_AARCH64_ABS32
        || arch.is_riscv() && rtype == bald_elf_types::R_RISCV_32;
    if word { i64::from(tombstone as u32) } else { tombstone }
}
