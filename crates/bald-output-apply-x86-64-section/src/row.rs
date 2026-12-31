//! One relocation of the section.
use anyhow::{Result, anyhow};
use bald_elf_abi::Rela;
use bald_elf_types::{
    Arch, R_X86_64_32, R_X86_64_64, R_X86_64_NONE, R_X86_64_PC8, R_X86_64_PC16, R_X86_64_PC32, R_X86_64_PC64,
    R_X86_64_PLT32, STT_SECTION,
};
use bald_input_types::{InputSectionId, SymbolId, symbol_flags};
use bald_output_apply_merge::symbol_value;
use bald_output_apply_routing::{discarded, tls};
use bald_output_apply_util::{write32_at_off, write64_at_off};
use bald_output_apply_x86_64::ApplyInput;

use crate::{Lookups, SPECIAL, Section, scalar};

/// The symbol's value and the addend that a field combines.
#[derive(Clone, Copy)]
struct Operands {
    symbol: i64,
    addend: i64,
}

/// How relaxation changed the bytes of a relocation.
enum Edit {
    Kept,
    /// The field left the section.
    Erased,
    /// The branch before it now goes to the other target of its block.
    Flipped {
        info: u64,
        addend: i64,
    },
}

impl<'link> Section<'_, 'link> {
    /// Consume a prefix of ordinary debug addresses and runs of
    /// offsets into merged strings. Leave diagnostics to the usual path.
    #[inline(never)]
    pub(super) fn words<const PREPARED: bool>(
        &self,
        dst: &mut [u8],
        merge: &mut crate::MergeState<'_, '_, '_, PREPARED>,
        rows: &[Rela],
    ) -> usize {
        let mut i = 0;
        'rows: while let Some(&row) = rows.get(i) {
            if self.direct(dst, row) {
                i += 1;
                continue;
            }
            let sym = SymbolId::from_u32(row.sym());
            let index = sym.index();
            if row.rtype() != R_X86_64_32
                || (row.r_offset as usize).wrapping_sub(self.base) > dst.len()
                || index >= self.values.len()
                || self.dead(sym).is_some()
                || !matches!(symbol_value::<true>(self.obj, self.values, self.symbol_flags, sym), Ok((_, true)))
            {
                break;
            }
            // DWARF 5 .debug_str_offsets often names every string once
            // in input order. Match each row before writing it. A gap,
            // interior reference or repeated string resumes at that row.
            if i == 0
                && row.r_addend == 0
                && rows.len() >= 2
                && rows[1].r_info == row.r_info
                && row.r_offset.checked_add(4) == Some(rows[1].r_offset)
            {
                merge.visit_local_strings(index, |addend, value| {
                    let Some(rel) = rows.get(i) else {
                        return false;
                    };
                    if rel.r_info != row.r_info || rel.r_addend != addend {
                        return false;
                    }
                    let off = (rel.r_offset as usize).wrapping_sub(self.base);
                    let Some(word) = dst.get_mut(off..).and_then(|b| b.first_chunk_mut::<4>()) else {
                        return false;
                    };
                    let Ok(value) = u32::try_from(value) else {
                        return false;
                    };
                    *word = value.to_le_bytes();
                    i += 1;
                    true
                });
                if i != 0 {
                    continue;
                }
            }
            let Some(mut resolve) = merge.local_offsets(index, row.r_addend) else { break };
            for rel in &rows[i..] {
                if rel.r_info != row.r_info {
                    // In .debug_info an ordinary address often separates
                    // two references to the same string table. It leaves
                    // the bound symbol and its lookup unchanged.
                    if self.direct(dst, *rel) {
                        i += 1;
                        continue;
                    }
                    break;
                }
                let off = (rel.r_offset as usize).wrapping_sub(self.base);
                let Some(word) = dst.get_mut(off..).and_then(|b| b.first_chunk_mut::<4>()) else { break 'rows };
                let Some(value) = resolve(rel.r_addend).and_then(|v| u32::try_from(v).ok()) else { break 'rows };
                *word = value.to_le_bytes();
                i += 1;
            }
        }
        i
    }

    /// Apply one relocation. True when the next one belongs to it.
    #[cfg_attr(not(debug_assertions), inline(always))]
    pub(crate) fn row<L: Lookups, const MERGE_FIRST: bool, const LLD: bool, const INSPECT: bool>(
        &self,
        lookups: &mut L,
        discarded: &mut bool,
        dst: &mut [u8],
        rela: Rela,
    ) -> Result<bool> {
        if rela.r_offset < self.first_edit {
            return self.general::<L, MERGE_FIRST, LLD, INSPECT>(lookups, discarded, dst, rela);
        }
        match self.edit(dst, rela.r_offset)? {
            Edit::Erased => Ok(false),
            Edit::Kept => self.general::<L, MERGE_FIRST, LLD, INSPECT>(lookups, discarded, dst, rela),
            Edit::Flipped { info, addend } => {
                let target = Rela { r_offset: rela.r_offset, r_info: info, r_addend: addend };
                self.general::<L, MERGE_FIRST, LLD, INSPECT>(lookups, discarded, dst, target)
            }
        }
    }

    /// Apply an absolute debug field directly or leave it to the general
    /// path, including any diagnostics for a missing symbol or overflow.
    #[cfg_attr(not(debug_assertions), inline(always))]
    pub(crate) fn direct(&self, dst: &mut [u8], rela: Rela) -> bool {
        if !self.direct_words {
            return false;
        }
        let rtype = rela.rtype();
        if rtype != R_X86_64_64 && rtype != R_X86_64_32 {
            return false;
        }
        let off = (rela.r_offset as usize).wrapping_sub(self.base);
        // One bounds check covers both widths. A narrow field at the end
        // of a share can still be written by the general path.
        if !fits(dst, off, 8) {
            return false;
        }
        let symbol = rela.sym() as usize;
        let Some(&flags) = self.symbol_flags.get(symbol) else {
            return false;
        };
        // SPECIAL includes merged, discarded, TLS and deferred symbols.
        if flags & SPECIAL != 0 {
            return false;
        }
        let value = self.values[symbol].resolved_value();
        if value == 0 && !self.local_definition(symbol) {
            return false;
        }
        let word = (value as i64).wrapping_add(rela.r_addend);
        if rtype == R_X86_64_32 {
            if word as u64 > u32::MAX as u64 {
                return false;
            }
            write32_at_off(dst, off, word as u32);
        } else {
            write64_at_off(dst, off, word as u64);
        }
        true
    }

    /// The start of a debug section often has address zero. An undefined
    /// local can also have value zero, but LLD can give it a tombstone.
    #[inline(always)]
    fn local_definition(&self, symbol: usize) -> bool {
        if symbol >= self.obj.first_global {
            return false;
        }
        match self.obj.symbols.get(symbol) {
            Some(sym) => !sym.is_undef(),
            None => false,
        }
    }

    /// What became of a relocation at or after the section's first edit.
    #[inline(never)]
    fn edit(&self, dst: &mut [u8], offset: u64) -> Result<Edit> {
        if let Some(deletions) = self.deletions
            && deletions.erased(offset)
        {
            return Ok(Edit::Erased);
        }
        if let Some(flip) = self.jump_flip
            && flip.offset == offset
        {
            invert(dst, offset)?;
            return Ok(Edit::Flipped { info: flip.target_info, addend: flip.target_addend });
        }
        Ok(Edit::Kept)
    }

    #[cfg_attr(not(debug_assertions), inline(always))]
    fn general<L: Lookups, const MERGE_FIRST: bool, const LLD: bool, const INSPECT: bool>(
        &self,
        lookups: &mut L,
        discarded: &mut bool,
        dst: &mut [u8],
        rela: Rela,
    ) -> Result<bool> {
        // A share indexes its own bytes; places and lookups stay section offsets.
        let off = (rela.r_offset as usize).wrapping_sub(self.base);
        if off > dst.len() {
            return Err(bald_output_apply_errors::outside_section(self.obj, rela.r_offset, dst.len()));
        }
        let rtype = rela.rtype();
        if rtype == R_X86_64_NONE {
            return self.symbol_only(rela.sym(), rela.r_offset);
        }
        let symbol = SymbolId::from_u32(rela.sym());
        if symbol.index() >= self.values.len() {
            return Err(bald_output_apply_errors::bad_symbol(self.obj, symbol.index()));
        }
        if let Some(value) = self.dead(symbol)
            && self.write_dead(dst, rtype, off, value)?
        {
            return Ok(false);
        }
        let (value, is_merge) = if lookups.merges(symbol.index()) {
            (0, true)
        } else {
            symbol_value::<MERGE_FIRST>(self.obj, self.values, self.symbol_flags, symbol)?
        };
        if is_merge {
            // A section symbol's merge fragment depends on S+A, not S alone.
            let merged = lookups.merged(symbol.index(), rela.r_addend)?;
            return self.merged::<MERGE_FIRST, INSPECT>(dst, rela, off, symbol, merged);
        }
        let addend = self.moved_addend(rela, off, symbol);
        if value != 0 {
            let operands = self.operands(rtype, symbol, value, addend);
            return self.store::<MERGE_FIRST, INSPECT>(dst, rela, off, symbol, operands);
        }
        match self.absent(lookups, discarded, dst, rtype, rela.r_offset, off, symbol, addend)? {
            Some(operands) => self.store::<MERGE_FIRST, INSPECT>(dst, rela, off, symbol, operands),
            None => Ok(false),
        }
    }

    /// GNU ld resolves the symbol of a relocation that writes nothing.
    #[cold]
    fn symbol_only(&self, symbol: u32, offset: u64) -> Result<bool> {
        if !self.layout.lld {
            let site = (symbol as usize, offset);
            bald_reloc_recovery::preflight::none(self.obj, self.job, self.layout, site)?;
        }
        Ok(false)
    }

    /// LLD's marker for a debug field whose symbol left the link.
    #[inline(always)]
    fn dead(&self, symbol: SymbolId) -> Option<u64> {
        let Some(debug) = &self.debug else {
            return None;
        };
        debug.value(self.obj, self.layout, self.resolution, self.job, symbol.index())
    }

    #[inline(always)]
    fn write_dead(&self, dst: &mut [u8], rtype: u32, off: usize, value: u64) -> Result<bool> {
        match &self.debug {
            Some(debug) => debug.write(rtype, dst, off, value),
            None => Ok(false),
        }
    }

    /// The field takes the address of a merged string or constant.
    #[cfg_attr(not(debug_assertions), inline(always))]
    fn merged<const MERGE_FIRST: bool, const INSPECT: bool>(
        &self,
        dst: &mut [u8],
        rela: Rela,
        off: usize,
        symbol: SymbolId,
        merged: u64,
    ) -> Result<bool> {
        if !MERGE_FIRST || rela.rtype() != R_X86_64_32 {
            let operands = Operands { symbol: merged as i64, addend: 0 };
            return self.store::<MERGE_FIRST, INSPECT>(dst, rela, off, symbol, operands);
        }
        if !fits(dst, off, 4) {
            return Err(self.error(rela.rtype(), symbol, "has out-of-bounds offset"));
        }
        if merged > u32::MAX as u64 {
            bald_output_apply_x86_64_errors::range_error::<INSPECT>(
                self.layout,
                self.obj,
                (rela.rtype(), symbol.index(), self.job.section.section().index(), rela.r_offset),
                "out of range for R_X86_64_32",
            )?;
        }
        write32_at_off(dst, off, merged as u32);
        Ok(false)
    }

    /// The addend, which follows the bytes that a section symbol's target lost.
    #[cfg_attr(not(debug_assertions), inline(always))]
    fn moved_addend(&self, rela: Rela, off: usize, symbol: SymbolId) -> i64 {
        if self.direct_words
            || self.layout.deletions.is_empty()
            || self.obj.symbols[symbol.index()].sym_type() != STT_SECTION
        {
            return rela.r_addend;
        }
        let Some(section) = self.obj.sym_real_section(symbol.index()) else {
            return rela.r_addend;
        };
        let rtype = rela.rtype();
        let flags = self.obj.sections[self.job.section.section().index()].sh_flags;
        let branch = bald_output_apply_util::x86_branch_for_deletions(rtype, flags, self.src, off);
        // A non-branch PC-relative addend (a jump table's `.LBB - .LJTI`)
        // is no offset into the target: trailing-jump deletion moves no
        // byte inside a kept section, so it stays.
        if !branch && (rtype == R_X86_64_PC32 || rtype == R_X86_64_PC64) {
            return rela.r_addend;
        }
        self.layout.deletions.remap_addend(
            InputSectionId::new(self.job.section.file(), section),
            self.obj.symbols[symbol.index()].st_value,
            rela.r_addend,
            if branch { 4 } else { 0 },
        )
    }

    /// LLD's fields take a TLS symbol's offset in the TLS segment.
    #[inline(always)]
    fn tls_offset(&self, rtype: u32, symbol: SymbolId, value: u64) -> u64 {
        if !self.tls_offsets || self.symbol_flags[symbol.index()] & symbol_flags::TLS == 0 {
            return value;
        }
        if !tls::absolute(self.layout.arch, rtype) && !pc_relative(rtype) {
            return value;
        }
        value.wrapping_sub(tls::tls_base(self.layout, true, self.symbol_flags[symbol.index()]))
    }

    /// The operands of a field whose symbol has no address, or none when that
    /// field is finished.
    #[expect(clippy::too_many_arguments, reason = "one relocation's fields")]
    fn absent<L: Lookups>(
        &self,
        lookups: &mut L,
        discarded: &mut bool,
        dst: &mut [u8],
        rtype: u32,
        offset: u64,
        off: usize,
        symbol: SymbolId,
        addend: i64,
    ) -> Result<Option<Operands>> {
        if self.symbol_flags[symbol.index()] & symbol_flags::DISCARDED == 0 {
            if bald_output_apply_routing::forced_import_field(
                self.obj,
                self.resolution,
                self.layout,
                self.job,
                symbol,
                rtype,
            ) {
                return Ok(None);
            }
            return Ok(Some(self.operands(rtype, symbol, 0, addend)));
        }
        *discarded = true;
        if !self.unallocated {
            let addend = match discarded::check(self.obj, self.job, self.layout, symbol.index(), offset)? {
                discarded::DiscardedRelocationAction::ZeroAddend => 0,
                discarded::DiscardedRelocationAction::KeepAddend => addend,
            };
            return Ok(Some(self.operands(rtype, symbol, 0, addend)));
        }
        let Some(tombstone) = self.tombstone else {
            return Ok(Some(self.operands(rtype, symbol, 0, addend)));
        };
        if let Some(twin) = lookups.twin(symbol, offset)? {
            return Ok(Some(self.operands(rtype, symbol, twin, addend)));
        }
        if self.dtp.write_tombstone(rtype, dst, off, tombstone) {
            return Ok(None);
        }
        let (arch, lld) = (self.layout.arch, self.layout.lld);
        if bald_output_apply_util::discarded_field(arch, lld, rtype, dst, off, tombstone)? {
            return Ok(None);
        }
        let addend = if lld && !tls::absolute(arch, rtype) { addend } else { narrow(arch, rtype, tombstone) };
        Ok(Some(self.operands(rtype, symbol, 0, addend)))
    }

    /// The operands of a symbol that was found to have the address `value`.
    #[cfg_attr(not(debug_assertions), inline(always))]
    fn operands(&self, rtype: u32, symbol: SymbolId, value: u64, addend: i64) -> Operands {
        let address = self.tls_offset(rtype, symbol, value) as i64;
        if address != 0 || !self.weak_calls {
            return Operands { symbol: address, addend };
        }
        Operands { symbol: self.weak_call(rtype, symbol), addend }
    }

    /// Zero-valued weak/imported calls (globals only) use the PLT; address
    /// references retain zero.
    fn weak_call(&self, rtype: u32, symbol: SymbolId) -> i64 {
        if symbol.index() < self.obj.first_global {
            return 0;
        }
        let (obj, resolution, layout, job) = (self.obj, self.resolution, self.layout, self.job);
        bald_output_apply_routing::weak_call_plt(obj, resolution, layout, job, symbol, rtype).unwrap_or(0)
    }

    /// Write the field. True when the next relocation belongs to it.
    #[cfg_attr(not(debug_assertions), inline(always))]
    fn store<const MERGE_FIRST: bool, const INSPECT: bool>(
        &self,
        dst: &mut [u8],
        rela: Rela,
        off: usize,
        symbol: SymbolId,
        operands: Operands,
    ) -> Result<bool> {
        let rtype = rela.rtype();
        let Operands { symbol: s, addend: a } = operands;
        // Finish absolute debug words before computing an unused place address.
        if MERGE_FIRST && rtype == R_X86_64_64 {
            if !fits(dst, off, 8) {
                return Err(self.error(rtype, symbol, "has out-of-bounds offset"));
            }
            write64_at_off(dst, off, s.wrapping_add(a) as u64);
            return Ok(false);
        }
        let p = self.job.addr.wrapping_add(off.wrapping_add(self.base) as u64) as i64;
        if self.shared_dyn.is_none() && scalar::handles(rtype, s, self.branch_routes.is_some()) {
            return match scalar::write(dst, off, s, a, p) {
                Ok(()) => Ok(false),
                Err(scalar::Error::Bounds) => Err(self.error(rtype, symbol, "has out-of-bounds offset")),
                Err(scalar::Error::Range) => {
                    self.too_far::<INSPECT>(rtype, symbol)?;
                    write32_at_off(dst, off, s.wrapping_add(a).wrapping_sub(p) as u32);
                    Ok(false)
                }
            };
        }
        bald_output_apply_x86_64::apply::<INSPECT>(
            dst,
            ApplyInput {
                job: self.job,
                obj: self.obj,
                resolution: self.resolution,
                layout: self.layout,
                src: self.src,
                rela,
                shared_dyn: self.shared_dyn,
                branch_routes: self.branch_routes,
                off,
                rtype,
                sym_idx: symbol.index(),
                symbol: s,
                addend: a,
                place: p,
                thread_pointer: self.layout.tp_addr as i64,
                dynamic_thread_pointer: self.layout.tls_vaddr as i64,
            },
        )
    }

    /// Refuse a target out of reach, or only report it.
    #[cold]
    fn too_far<const INSPECT: bool>(&self, rtype: u32, symbol: SymbolId) -> Result<()> {
        let error = self.error(rtype, symbol, "out of range (target too far)");
        if !INSPECT {
            return Err(error);
        }
        bald_elf_error_policy::report(self.layout.report_errors, self.layout.lld, error)
    }

    #[cold]
    fn error(&self, rtype: u32, symbol: SymbolId, what: &str) -> anyhow::Error {
        bald_output_apply_errors::reloc_err(self.obj, rtype, symbol.index(), what)
    }
}

/// Whether `width` bytes at `off` are in the section.
#[inline(always)]
fn fits(dst: &[u8], off: usize, width: usize) -> bool {
    let Some(end) = off.checked_add(width) else {
        return false;
    };
    end <= dst.len()
}

/// Invert the condition of the branch before the field at `offset`.
#[cold]
fn invert(dst: &mut [u8], offset: u64) -> Result<()> {
    let Some(opcode) = (offset as usize).checked_sub(1) else {
        return Err(anyhow!("invalid branch flip offset"));
    };
    let Some(byte) = dst.get_mut(opcode) else {
        return Err(anyhow!("branch flip outside section"));
    };
    *byte ^= 1;
    Ok(())
}

/// LLD's PC-relative fields (`R_PC`, and `R_PLT_PC` to a symbol with no PLT
/// entry) also take a TLS symbol's S as its offset in the TLS segment:
/// `movl $2, errno(%rip)` against a TLS `errno` addresses that small offset,
/// which faults, where the template address would alias the data after `.tbss`.
#[inline(always)]
fn pc_relative(rtype: u32) -> bool {
    matches!(rtype, R_X86_64_PC8 | R_X86_64_PC16 | R_X86_64_PC32 | R_X86_64_PC64 | R_X86_64_PLT32)
}

/// A 32-bit field takes the low half of a tombstone, which a range check
/// would otherwise refuse.
#[cold]
fn narrow(arch: Arch, rtype: u32, tombstone: i64) -> i64 {
    if arch.is_32bit() || rtype == R_X86_64_32 { i64::from(tombstone as u32) } else { tombstone }
}
