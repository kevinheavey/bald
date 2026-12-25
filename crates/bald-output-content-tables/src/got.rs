use anyhow::{Context, Result, bail};
use bald_elf_arch_dynamic::dtv_bias;
use bald_elf_types::Arch;
use bald_error::implementation::integer_context as int_context;
use bald_got_key::{GotEntry, GotTarget};
use bald_got_types::words::{Module, Variable, Word};
use bald_input_types::{FileId, InputSymbolId};
use bald_layout_merge_types::OutputSectionId;
use bald_layout_types::GlobalSet;
use bald_output_apply_types::RelocationLayout;
use bald_parallel_write::image::ImageMut;
use bald_resolve_types::{Definition, Resolution};
use std::ops::Range;

/// True for GLOB_DAT, or an unapplied base-relative slot not packed in RELR.
/// The loader supplies the slot without reading its current contents.
fn loader_fills(layout: &RelocationLayout<'_, '_>, imports: &GlobalSet, target: GotTarget) -> bool {
    let Some(unapplied) = layout.unapplied else {
        return false;
    };
    let relative = layout.pie && !unapplied.relr && !unapplied.apply_relative;
    match target {
        GotTarget::Global(global) => {
            imports.contains(&global)
                || (relative && layout.global_flags[global.index()] & bald_reloc_scan::GF_BASE_REL != 0)
        }
        GotTarget::Local(file, symbol) => {
            let symbol = &layout.files[file.index()].symbols[symbol.index()];
            relative && !symbol.is_abs() && !symbol.is_undef()
        }
    }
}

pub fn write(
    output: &mut ImageMut<'_>,
    resolution: &Resolution,
    layout: &RelocationLayout<'_, '_>,
    got_sec: Option<OutputSectionId>,
) -> Result<()> {
    let Some(got_section) = got_sec else {
        return Ok(());
    };
    let output_section = layout.outsecs.get(got_section.index()).context("GOT output-section index is out of range")?;
    if output_section.is_nobits() {
        return Ok(());
    }
    let tls_base = layout.tls_vaddr;
    let dynamic = layout.dynamic.as_ref();
    let module = Module {
        shared: layout.shared,
        numbered: dynamic.is_some_and(|dynamic| dynamic.loader)
            && bald_got_types::tls::own_module_dynamic(layout.arch, layout.lld, layout.shared, layout.pie),
        start: tls_base,
        thread: layout.tp_addr,
        bias: dtv_bias(layout.arch),
    };
    let arm_plt = layout.arch.is_arm() && dynamic.is_some_and(|dynamic| dynamic.plt_sec.is_some());
    // Only PIC outputs emit base-relative GOT records. Fixed images
    // retain their absolute addresses when no loader record fills them.
    let memtag = dynamic.filter(|_| layout.pie).and_then(|dynamic| dynamic.memtag);
    let tagged_size = |target| {
        memtag.and_then(|tags| match target {
            GotTarget::Global(global) => tags.global_size(layout.files, resolution, global),
            GotTarget::Local(file, symbol) => tags.size(layout.files, resolution, InputSymbolId::new(file, symbol)),
        })
    };
    let target_value = |target: GotTarget| -> Result<u64> {
        Ok(match target {
            GotTarget::Global(index) => {
                let global = &resolution.globals[index.index()];
                // A deferred-undefined slot target (`call *___tls_get_addr@GOT`
                // kept with no definition) has no address to store.
                let Some(value) = global.value(resolution.values.get(index)) else {
                    return Err(bald_error::resolution(format!(
                        "undefined symbol {} (reference survived TLS relaxation)",
                        String::from_utf8_lossy(global.name())
                    )));
                };
                value
            }
            GotTarget::Local(file, section) => layout.values[file.index()][section.index()].resolved_value(),
        })
    };
    let loader_bound = |target: GotTarget| -> bool {
        matches!(target, GotTarget::Global(index)
            if layout.global_flags[index.index()] & bald_reloc_scan::GF_INTERPOSABLE != 0)
    };
    let weak_undefined = |target: GotTarget| -> bool {
        matches!(target, GotTarget::Global(index)
            if matches!(resolution.globals[index.index()].def, Definition::WeakUndef))
    };
    let dtp_value = |target| -> Result<u64> {
        Ok(if weak_undefined(target) { 0 } else { target_value(target)?.wrapping_sub(tls_base) }
            .wrapping_sub(dtv_bias(layout.arch)))
    };
    let variable = |target| -> Result<Variable> {
        Ok(match target {
            _ if loader_bound(target) => Variable::Bound,
            _ if weak_undefined(target) => Variable::Missing,
            GotTarget::Global(_) | GotTarget::Local(..) => Variable::Own(target_value(target)?),
        })
    };
    let word =
        usize::try_from(layout.arch.got_entry_size()).map_err(|e| int_context(e, "ELF word size exceeds usize"))?;
    let prefix = layout.got_addr.checked_sub(output_section.addr).context("GOT begins before its output section")?;
    let section_start =
        usize::try_from(output_section.offset.checked_add(prefix).context("GOT file offset overflows")?)
            .map_err(|e| int_context(e, "GOT output offset exceeds usize"))?;
    let section_size =
        usize::try_from(output_section.size.checked_sub(prefix).context("GOT begins past its output section")?)
            .map_err(|e| int_context(e, "GOT output size exceeds usize"))?;
    // The slots of ppc64's later TOCs are in the sections that follow.
    let section_size = match layout.got.entries.last().filter(|_| layout.ppc64_tocs.is_some()) {
        Some(&(entry, offset)) => section_size.max((offset + entry.size(word as u64)) as usize),
        None => section_size,
    };
    let section_end = section_start.checked_add(section_size).context("GOT output range overflows usize")?;
    if section_end > output.len() {
        bail!("GOT output range exceeds the image");
    }
    let section = || section_start..section_end;
    // Shared all-import GOTs use GLOB_DAT and avoid per-slot membership lookups.
    if layout.arch == Arch::X86_64
        && layout.shared
        && layout.got.entries.len() >= 64
        && layout.unapplied.is_some_and(|places| places.apply_relative && places.glob_dat.len() == layout.got.entries.len())
        && layout.got.entries.iter().all(|(entry, _)| matches!(entry,
            GotEntry::Addr(GotTarget::Global(global)) if layout.global_flags[global.index()] & bald_reloc_scan::GF_INTERPOSABLE != 0))
        && write_addresses(output, section(), &layout.got.entries, |_| Ok(0))?
    {
        return Ok(());
    }
    // Straight in the target's order. A REL target's addends are stored here
    // after this writer finishes (`bald_output_plt::RelAddends`).
    let big = layout.arch.big_endian();
    let put = |output: &mut ImageMut<'_>, offset: usize, value: u64| {
        bald_elf_byteorder::write(output, offset, word, big, value);
    };
    // The s390x psABI reserves GOT[0..3] and has GOT[0] hold the link-time
    // address of `_DYNAMIC` (see `GotTable::new`). GNU ld does the same on
    // SPARC, where glibc's static PIE start-up reads it, and ppc32 reserves
    // GOT[0] for it for the same reason, as m68k does for uClibc-ng's loader.
    if (matches!(layout.arch, Arch::Aarch64 | Arch::Aarch64Be) && !layout.lld
        || matches!(
            layout.arch,
            Arch::S390x
                | Arch::Sparc64
                | Arch::Ppc32
                | Arch::M68k
                | Arch::Riscv64
                | Arch::Riscv64Be
                | Arch::Riscv32
                | Arch::Riscv32Be
        ))
        && section_size >= word
        || (layout.arch.is_arm() || layout.arch.is_loongarch())
            && !arm_plt
            && layout.got.entries.first().map_or(layout.got.size, |entry| entry.1) >= layout.got.word
            && section_size >= word
    {
        let base = section_start + layout.got.ppc32_base as usize;
        // Secure PLT has a data-only GOT; the BSS-PLT blrl header is unused.
        put(output, base, layout.dynamic_addr);
    }
    // The psABI's reserved `.got[0]`: the TOC pointer, a link-time value.
    if layout.arch.is_ppc64() && section_size >= word {
        put(output, section_start, layout.ppc64_toc);
    }
    if word == 8
        && !big
        && layout.got.entries.len() >= 64
        && let Some(tags) = memtag
    {
        let entries = &layout.got.entries;
        let zeroed = if let Some((GotEntry::Addr(GotTarget::Local(file, _)), _)) = entries.first() {
            let first_global = layout.files[file.index()].first_global;
            zero_tagged_addresses(output, section(), entries, tags.symbols(), |target, origin| {
                local_origin_matches(target, origin, *file, first_global)
            })?
        } else {
            zero_tagged_addresses(output, section(), entries, tags.symbols(), |target, origin| {
                let GotTarget::Global(global) = target else { return false };
                selected_origin_matches(resolution.globals[global.index()].def, origin)
            })?
        };
        if zeroed {
            return Ok(());
        }
    }
    if word == 8
        && layout.got.entries.len() >= 64
        && let Some((first, count)) = layout.got.thread_offset_span(|target| layout.shared || loader_bound(target))
    {
        // Preserve the generic writer's no-write behavior, including reused bytes.
        address_slots(output, section(), first, count)?;
        return Ok(());
    }
    let imports = layout.unapplied.map(|unapplied| GlobalSet::from_slice(unapplied.glob_dat, resolution.globals.len()));
    // Fixed-width ordinary slots need one range check, including local targets.
    // Reserved ABI words above remain outside the entries' contiguous span.
    if word == 8 && !big && layout.got.entries.len() >= 64 {
        let written = if memtag.is_none() && layout.unapplied.is_none() {
            write_addresses(output, section(), &layout.got.entries, target_value)?
        } else {
            write_addresses(output, section(), &layout.got.entries, |target| {
                if tagged_size(target).is_some()
                    || imports.as_ref().is_some_and(|imports| loader_fills(layout, imports, target))
                {
                    Ok(0)
                } else {
                    target_value(target)
                }
            })?
        };
        if written {
            return Ok(());
        }
    }
    for &(entry, got_offset) in &layout.got.entries {
        let write_size = match entry {
            GotEntry::TlsDesc(_) => continue,
            GotEntry::AuthTlsDesc(_) => word * 2,
            GotEntry::TlsIndex(_) | GotEntry::TlsLdIndex => {
                word.checked_mul(2).context("GOT TLS-index width overflows usize")?
            }
            GotEntry::Addr(_)
            | GotEntry::AddrAt(..)
            | GotEntry::TpOff(_)
            | GotEntry::TpOffAt(..)
            | GotEntry::NegTpOff(_)
            | GotEntry::DtpOff(_)
            | GotEntry::DtpOffAt(..)
            | GotEntry::AuthAddr(_) => word,
        };
        let offset = usize::try_from(got_offset).map_err(|e| int_context(e, "GOT entry offset exceeds usize"))?;
        let end = offset.checked_add(write_size).context("GOT entry range overflows usize")?;
        if end > section_size {
            bail!("GOT entry range exceeds its output section");
        }
    }
    for &(entry, got_offset) in &layout.got.entries {
        // The preflight above proved every write fits the section.
        let output_offset = || section_start + got_offset as usize;
        match entry {
            GotEntry::Addr(_) | GotEntry::AddrAt(..) => {
                let (target, addend) = layout.got.address_entry(entry).context("missing addended GOT target")?;
                if let Some(size) = tagged_size(target) {
                    // An out-of-object addend is undone in the place; the
                    // loader supplies the tagged base and its RELA addend.
                    let value = if addend < 0 || addend as u64 >= size { addend.wrapping_neg() as u64 } else { 0 };
                    put(output, output_offset(), value);
                } else if !imports.as_ref().is_some_and(|imports| loader_fills(layout, imports, target)) {
                    let merged = bald_reloc::merged_got_value(
                        layout.files,
                        layout.placements,
                        (layout.merge, layout.outsecs),
                        (target, addend),
                    )?;
                    let value = match merged {
                        Some(value) => value,
                        None => target_value(target)?.wrapping_add(addend as u64),
                    };
                    put(output, output_offset(), value);
                }
            }
            GotEntry::DtpOff(_) | GotEntry::DtpOffAt(..) => {
                let (target, addend) = layout.got.dtpoff_entry(entry).context("missing GOT DTP-relative target")?;
                if !loader_bound(target) {
                    let value = dtp_value(target)?.wrapping_add_signed(addend);
                    put(output, output_offset(), value);
                }
            }
            GotEntry::TpOff(_) | GotEntry::TpOffAt(..) => {
                let (target, addend) = layout.got.tpoff_entry(entry).context("missing GOT TP-relative target")?;
                // A shared library has records for all of these words.
                if !layout.shared
                    && let Word::Stored(value) = module.thread_offset(variable(target)?)
                {
                    put(output, output_offset(), value.wrapping_add_signed(addend));
                }
            }
            GotEntry::NegTpOff(target) => {
                if !layout.shared
                    && let Word::Stored(value) = module.thread_offset(variable(target)?)
                {
                    put(output, output_offset(), value.wrapping_neg());
                }
            }
            GotEntry::TlsIndex(target) => {
                let [number, place] = module.index(variable(target)?);
                if let Word::Stored(value) = number {
                    put(output, output_offset(), value);
                }
                if let Word::Stored(value) = place {
                    put(output, output_offset() + word, value);
                }
            }
            GotEntry::TlsLdIndex => {
                if let Word::Stored(value) = module.number() {
                    put(output, output_offset(), value);
                }
            }
            GotEntry::TlsDesc(_) | GotEntry::AuthAddr(_) | GotEntry::AuthTlsDesc(_) => {}
        }
    }
    bald_aarch64_pauth_got::write_schemas(
        output,
        layout.got,
        section_start,
        big,
        resolution,
        layout.files,
        layout.global_flags,
    )?;
    Ok(())
}
/// Ordinary contiguous address slots need one range check and fixed LE words.
#[inline]
fn write_addresses(
    output: &mut ImageMut<'_>,
    section: Range<usize>,
    entries: &[(GotEntry, u64)],
    value: impl Fn(GotTarget) -> Result<u64>,
) -> Result<bool> {
    let Some(&(_, first)) = entries.first() else {
        return Ok(true);
    };
    if !entries.iter().enumerate().all(|(index, &(entry, offset))| {
        matches!(entry, GotEntry::Addr(_)) && offset == first.wrapping_add(index as u64 * 8)
    }) {
        return Ok(false);
    }
    let slots = address_slots(output, section, first, entries.len())?;
    for (&(entry, _), slot) in entries.iter().zip(slots.as_chunks_mut::<8>().0) {
        let GotEntry::Addr(target) = entry else { unreachable!() };
        slot.copy_from_slice(&value(target)?.to_le_bytes());
    }
    Ok(true)
}

#[cfg(test)]
mod tests;
/// The entries' bytes alone: the dynamic writer clears the lazy TLSDESC
/// resolver's slot in the same section while this one runs.
fn address_slots<'a>(
    output: &'a mut ImageMut<'_>,
    section: Range<usize>,
    first: u64,
    count: usize,
) -> Result<&'a mut [u8]> {
    let first = usize::try_from(first).map_err(|e| int_context(e, "GOT entry offset exceeds usize"))?;
    let start = section.start.checked_add(first).context("GOT entry range overflows usize")?;
    let end =
        count.checked_mul(8).and_then(|bytes| start.checked_add(bytes)).context("GOT entry range overflows usize")?;
    if end > section.end {
        bail!("GOT entry range exceeds its output section");
    }
    output.get_mut(start..end).context("GOT entry range exceeds the image")
}
/// All identities and offsets must match before the output is changed.
#[inline]
fn zero_tagged_addresses(
    output: &mut ImageMut<'_>,
    section: Range<usize>,
    entries: &[(GotEntry, u64)],
    origins: &[InputSymbolId],
    matches_origin: impl Fn(GotTarget, InputSymbolId) -> bool,
) -> Result<bool> {
    if entries.len() != origins.len() {
        return Ok(false);
    }
    let Some(&(_, first)) = entries.first() else {
        return Ok(true);
    };
    if !entries.iter().zip(origins).enumerate().all(|(index, (&(entry, offset), &origin))| {
        let GotEntry::Addr(target) = entry else { return false };
        offset == first.wrapping_add(index as u64 * 8) && matches_origin(target, origin)
    }) {
        return Ok(false);
    }
    address_slots(output, section, first, entries.len())?.fill(0);
    Ok(true)
}

#[inline(always)]
fn local_origin_matches(target: GotTarget, origin: InputSymbolId, file: FileId, first_global: usize) -> bool {
    matches!(target, GotTarget::Local(owner, symbol) if owner == file && origin.file == file
        && symbol == origin.sym && symbol.index() < first_global)
}
#[inline(always)]
fn selected_origin_matches(definition: Definition, origin: InputSymbolId) -> bool {
    matches!(definition, Definition::Section(winner) if winner == origin)
}
