use anyhow::{Context as _, Result};
use bald_elf_types::{Arch, SHF_ALLOC};
use bald_input_types::ObjectFile;
use bald_output_apply_types::{Job, RelocationLayout};
use bald_resolve_types::Resolution;

pub struct Tombstones {
    value: u64,
    folded: bool,
    arch: Arch,
    dtp: bald_output_apply_routing::tls::DtpRelocations,
}
impl Tombstones {
    #[inline(always)]
    pub fn new(obj: &ObjectFile<'_>, layout: &RelocationLayout<'_, '_>, job: &Job) -> Option<Self> {
        let section = job.section.section();
        if !layout.lld || obj.sections[section.index()].sh_flags & SHF_ALLOC != 0 {
            return None;
        }
        let name = obj.section_name(&obj.sections[section.index()]);
        Some(Self {
            value: bald_output_apply_routing::discarded::tombstone(obj, section, layout.dead_reloc, true)?,
            folded: !layout.icf_folded.is_empty() && !matches!(name, b".debug_line" | b".zdebug_line"),
            arch: layout.arch,
            dtp: bald_output_apply_routing::tls::DtpRelocations::new(layout.arch),
        })
    }

    /// Absolute symbols retain their value and addend. Imports have no output
    /// section; folded code loses its debug ownership except in line tables.
    ///
    /// Asked of almost every relocation of a debug section, it is almost
    /// always none: decide that from the symbol's flags here, without a
    /// call (ruff: ~1M relocations, 13 ms of CPU as a call each).
    #[inline(always)]
    pub fn value(
        &self,
        obj: &ObjectFile<'_>,
        layout: &RelocationLayout<'_, '_>,
        resolution: &Resolution<'_>,
        job: &Job,
        symbol: usize,
    ) -> Option<u64> {
        let flags = *layout.symbol_flags[job.section.file().index()].get(symbol)?;
        if !self.folded
            && flags & (bald_input_types::symbol_flags::DISCARDED | bald_input_types::symbol_flags::UNBOUND_IMPORT) == 0
            && (symbol >= obj.first_global || !obj.symbols.get(symbol)?.is_undef())
        {
            return None;
        }
        self.value_slow(obj, layout, resolution, job, symbol)
    }

    #[cold]
    fn value_slow(
        &self,
        obj: &ObjectFile<'_>,
        layout: &RelocationLayout<'_, '_>,
        resolution: &Resolution<'_>,
        job: &Job,
        symbol: usize,
    ) -> Option<u64> {
        obj.symbols.get(symbol)?;
        let unbound = if symbol < obj.first_global {
            obj.symbols[symbol].is_undef()
        } else {
            layout.symbol_flags[job.section.file().index()][symbol] & bald_input_types::symbol_flags::UNBOUND_IMPORT
                != 0
        };
        ((layout.symbol_flags[job.section.file().index()][symbol] & bald_input_types::symbol_flags::DISCARDED != 0
            && bald_output_apply_routing::kept_twin(obj, layout, job, symbol).is_none())
            || unbound
            || (self.folded
                && bald_output_apply_routing::discarded::folded_target(obj, layout, resolution, job, symbol)))
        .then_some(self.value)
    }

    #[cold]
    pub fn write(&self, rtype: u32, dst: &mut [u8], offset: usize, value: u64) -> Result<bool> {
        if self.arch.is_riscv() && rtype == bald_elf_types::R_RISCV_SET_ULEB128 {
            let (_, len) = bald_output_apply_util::riscv::read_uleb128(dst, offset)?;
            anyhow::ensure!(
                bald_binary_write::write_uleb128_fixed(&mut dst[offset..offset + len], value),
                "debug ULEB128 tombstone exceeds field width"
            );
            return Ok(true);
        }
        if self.dtp.write_tombstone(rtype, dst, offset, value as i64) {
            return Ok(true);
        }
        let Some(width) = bald_undefined_references::lines::absolute_width(self.arch, rtype) else {
            return Ok(false);
        };
        let end = offset.checked_add(width).context("debug relocation offset overflow")?;
        let output = dst.get_mut(offset..end).context("debug relocation outside section")?;
        let big = self.arch.big_endian();
        if width == 4 {
            output.copy_from_slice(&if big { (value as u32).to_be_bytes() } else { (value as u32).to_le_bytes() });
        } else {
            output.copy_from_slice(&if big { value.to_be_bytes() } else { value.to_le_bytes() });
        }
        Ok(true)
    }
}

/// The discarded `.debug_loc` entries GNU ld keeps need the whole section.
pub fn preserve_section(
    job: &Job,
    dst: &mut [u8],
    obj: &ObjectFile<'_>,
    layout: &RelocationLayout<'_, '_>,
    src: &[u8],
) -> Result<()> {
    let shndx = job.section.section().index();
    if obj.sections[shndx].sh_flags & bald_elf_types::SHF_ALLOC == 0
        && !layout.lld
        && matches!(obj.section_name(&obj.sections[shndx]), b".debug_loc" | b".zdebug_loc")
    {
        let relas = obj.relas_scratch(shndx)?;
        let relas = &relas.view();
        preserve_locations(
            layout,
            src,
            dst,
            relas.iter().filter(|r| r.rtype() != bald_elf_types::R_X86_64_NONE).map(|r| r.r_offset),
        );
    }
    Ok(())
}

/// GNU clears entirely dead location lists. A dead row preceding a surviving
/// row must instead be empty and nonterminating, or that live row is hidden.
#[cold]
pub fn preserve_locations(
    layout: &RelocationLayout<'_, '_>,
    source: &[u8],
    output: &mut [u8],
    relocations: impl Clone + Iterator<Item = u64>,
) {
    if layout.dead_reloc.iter().any(|(pattern, _)| bald_symbol_pattern::matches_glob(pattern, b".debug_loc")) {
        return;
    }
    use bald_dwarf_read::locations::{AddressWidth, preserve_live_rows};
    let width = if layout.arch.is_32bit() { AddressWidth::Bits32 } else { AddressWidth::Bits64 };
    let _ = preserve_live_rows(source, output, width, layout.arch.big_endian(), relocations);
}
