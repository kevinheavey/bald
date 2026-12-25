//! Loader TLS records use the same context as the ordinary dynamic writer.
use crate::context::{RelocationInfo, RelocationLayout};
use anyhow::{Context, Result};
use bald_elf_abi::Rela;
use bald_elf_arch_dynamic::{dtv_bias, r_dtpmod, r_dtpoff, r_tlsdesc, r_tpoff64};
use bald_error::InternalErrorExt as _;
use bald_got_key::{GotEntry, GotTarget};
use bald_got_types::GotTable;
use bald_got_types::words::{Base, Module, Variable, Word};
use bald_input_types::{GlobalId, SymbolValue};
use bald_layout_types::DynsymMap;
use bald_parallel_write::image::ImageMut;
use bald_resolve_types::Resolution;
pub fn write(
    out: &mut ImageMut<'_>,
    resolution: &Resolution,
    layout: RelocationLayout<'_, '_>,
    dynamic: RelocationInfo<'_>,
    offset: &mut usize,
) -> Result<()> {
    write_impl::<false>(out, resolution, layout, dynamic, offset)
}
pub fn write_plt(
    out: &mut ImageMut<'_>,
    resolution: &Resolution,
    layout: RelocationLayout<'_, '_>,
    dynamic: RelocationInfo<'_>,
) -> Result<()> {
    let Some(section) = dynamic.rela_plt_sec.filter(|&id| !layout.outsecs[id].is_nobits()) else { return Ok(()) };
    let mut offset = (layout.outsecs[section].offset + dynamic.plt_symbol_count as u64 * layout.arch.reloc_entry_size())
        .get() as usize;
    write_impl::<true>(out, resolution, layout, dynamic, &mut offset)
}
fn write_impl<const PLT: bool>(
    out: &mut ImageMut<'_>,
    resolution: &Resolution,
    layout: RelocationLayout<'_, '_>,
    dynamic: RelocationInfo<'_>,
    offset: &mut usize,
) -> Result<()> {
    if layout.got.only_indexed_addresses() {
        return Ok(());
    }
    if !PLT
        && !layout.arch.is_32bit()
        && layout.got.entries.len() >= 64
        && symbolic_tpoff(
            out,
            layout.got,
            layout.global_flags,
            dynamic.dynsym_map,
            (layout.got_addr, r_tpoff64(layout.arch)),
            offset,
        )?
    {
        return Ok(());
    }
    let slots = Slots {
        got: layout.got,
        flags: layout.global_flags,
        dynsyms: dynamic.dynsym_map,
        resolution,
        symbols: layout.values,
        module: Module {
            shared: layout.shared,
            numbered: dynamic.loader
                && bald_got_types::tls::own_module_dynamic(layout.arch, layout.lld, layout.shared, layout.pie),
            start: layout.tls_base,
            // Only stored words count from here.
            thread: 0,
            bias: dtv_bias(layout.arch),
        },
        kinds: Kinds {
            thread: r_tpoff64(layout.arch),
            module: r_dtpmod(layout.arch),
            block: r_dtpoff(layout.arch),
            descriptor: r_tlsdesc(layout.arch),
        },
        plt: PLT,
        apart: dynamic.tlsdesc.is_some(),
    };
    let word = layout.arch.got_entry_size();
    for &(entry, got_offset) in &layout.got.entries {
        let r_offset = layout.got_addr.wrapping_add(got_offset);
        let [first, second] = slots.records(entry)?;
        if let Some(Record { info, addend }) = first {
            layout.put(out, offset, Rela { r_offset, r_info: info, r_addend: addend })?;
        }
        if let Some(Record { info, addend }) = second {
            layout.put(out, offset, Rela { r_offset: r_offset + word, r_info: info, r_addend: addend })?;
        }
    }
    Ok(())
}

/// The target's relocation types for the words of [`Base`], and for descriptors.
struct Kinds {
    thread: u32,
    module: u32,
    block: u32,
    descriptor: u32,
}

/// What decides about the records of thread-local entries.
struct Slots<'a, 'file, 'link> {
    got: &'a GotTable,
    flags: &'a [u8],
    dynsyms: &'a DynsymMap,
    resolution: &'a Resolution<'file>,
    symbols: &'a [&'link [SymbolValue]],
    module: Module,
    kinds: Kinds,
    /// Only the descriptors that the loader fills at their first use.
    plt: bool,
    /// Those have a table of their own.
    apart: bool,
}

/// The symbol and type of a record, and its addend.
struct Record {
    info: u64,
    addend: i64,
}

impl Slots<'_, '_, '_> {
    /// The records for the two words of an entry, of which most have only one.
    #[inline(always)]
    fn records(&self, entry: GotEntry) -> Result<[Option<Record>; 2]> {
        if self.plt && !matches!(entry, GotEntry::TlsDesc(_)) {
            return Ok([None, None]);
        }
        Ok(match entry {
            GotEntry::TpOff(_) | GotEntry::TpOffAt(..) => {
                let (target, addend) =
                    self.got.tpoff_entry(entry).internal_context("internal error: missing GOT TP-relative target")?;
                let (symbol, variable) = self.variable(target);
                [self.record(symbol, self.module.thread_offset(variable), addend), None]
            }
            GotEntry::NegTpOff(target) => {
                let (symbol, variable) = self.variable(target);
                // i386's negated slot adds this offset; other types subtract it.
                let info = symbol | u64::from(bald_elf_types::R_386_TLS_TPOFF32);
                match self.module.thread_offset(variable) {
                    Word::Loaded(_, place) => [Some(Record { info, addend: place.wrapping_neg() as i64 }), None],
                    Word::Stored(_) => [None, None],
                }
            }
            GotEntry::DtpOff(_) | GotEntry::DtpOffAt(..) => {
                let (target, addend) =
                    self.got.dtpoff_entry(entry).internal_context("internal error: missing GOT DTP-relative target")?;
                let (symbol, variable) = self.variable(target);
                let [_, place] = self.module.index(variable);
                [self.record(symbol, place, addend), None]
            }
            GotEntry::TlsIndex(target) => {
                let (symbol, variable) = self.variable(target);
                let [number, place] = self.module.index(variable);
                [self.record(symbol, number, 0), self.record(symbol, place, 0)]
            }
            GotEntry::TlsLdIndex => [self.record(0, self.module.number(), 0), None],
            GotEntry::TlsDesc(target) => {
                if !self.plt && self.apart {
                    return Ok([None, None]);
                }
                [Some(self.descriptor(target, self.kinds.descriptor)), None]
            }
            GotEntry::AuthTlsDesc(target) => {
                [Some(self.descriptor(target, bald_aarch64_pauth::R_AARCH64_AUTH_TLSDESC)), None]
            }
            GotEntry::Addr(_) | GotEntry::AddrAt(..) | GotEntry::AuthAddr(_) => [None, None],
        })
    }

    /// The symbol of a record for a variable, which is zero if the variable is in this file.
    #[inline(always)]
    fn variable(&self, target: GotTarget) -> (u64, Variable) {
        match bald_reloc::got_target_dynsym(target, self.flags, self.dynsyms) {
            Some(symbol) => (u64::from(symbol.get()) << 32, Variable::Bound),
            None => (0, Variable::Own(bald_reloc::got_target_value(target, self.resolution, self.symbols))),
        }
    }

    #[inline(always)]
    fn record(&self, symbol: u64, word: Word, addend: i64) -> Option<Record> {
        let Word::Loaded(base, place) = word else { return None };
        let kind = match base {
            Base::Thread => self.kinds.thread,
            Base::Module => self.kinds.module,
            Base::Block => self.kinds.block,
        };
        Some(Record { info: symbol | u64::from(kind), addend: (place as i64).wrapping_add(addend) })
    }

    #[inline(always)]
    fn descriptor(&self, target: GotTarget, kind: u32) -> Record {
        let (symbol, variable) = self.variable(target);
        Record { info: symbol | u64::from(kind), addend: self.module.descriptor(variable) as i64 }
    }
}

// Borrow precisely the entries checked for symbolic, contiguous IE slots.
// No per-entry storage is needed between the validation and emission passes.
struct SymbolicOffsets<'a>(&'a [(GotEntry, u64)]);
impl<'a> SymbolicOffsets<'a> {
    #[inline]
    fn checked(got: &'a GotTable, flags: &[u8]) -> Option<Self> {
        if got.word != 8 {
            return None;
        }
        got.thread_offset_span(|target| {
            matches!(target, GotTarget::Global(global)
                if flags.get(global.index()).is_some_and(|flag| flag & bald_reloc_scan::GF_INTERPOSABLE != 0))
        })?;
        Some(Self(&got.entries))
    }
    #[inline]
    fn entries(self) -> impl ExactSizeIterator<Item = (GlobalId, u64)> + 'a {
        self.0.iter().map(|&(entry, offset)| {
            let GotEntry::TpOff(GotTarget::Global(global)) = entry else { unreachable!("checked symbolic span") };
            (global, offset)
        })
    }
}

/// A homogeneous symbolic IE table has one fixed-width record per slot.
/// Check its entire destination once before writing native records; the final
/// ELF byte-order pass treats these like the generic writer's records.
fn symbolic_tpoff(
    out: &mut ImageMut<'_>,
    got: &GotTable,
    flags: &[u8],
    dynsyms: &DynsymMap,
    (got_addr, relocation_type): (u64, u32),
    offset: &mut usize,
) -> Result<bool> {
    let Some(span) = SymbolicOffsets::checked(got, flags) else { return Ok(false) };
    let entries = span.entries();
    let bytes = entries.len().checked_mul(24).context("TLS relocation table size overflows usize")?;
    let end = offset.checked_add(bytes).context("TLS relocation table offset overflows usize")?;
    let records = out.get_mut(*offset..end).context("TLS relocation table exceeds output buffer")?;
    for ((global, got_offset), record) in entries.zip(records.as_chunks_mut::<24>().0) {
        record.copy_from_slice(bytemuck::bytes_of(&Rela {
            r_offset: got_addr + got_offset,
            r_info: (u64::from(dynsyms.index(global).get()) << 32) | u64::from(relocation_type),
            r_addend: 0,
        }));
    }
    *offset = end;
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::symbolic_tpoff;
    use bald_elf_abi::Rela;
    use bald_got_key::{GotEntry, GotTarget};
    use bald_got_types::GotTable;
    use bald_input_types::{DynamicSymbolId, FileId, GlobalId, SectionRelocationId, SymbolId};
    use bald_layout_types::DynsymMap;
    use bald_parallel_write::image::ImageMut;
    use bald_reloc_scan::GF_INTERPOSABLE;

    fn table() -> (GotTable, DynsymMap) {
        let mut got = GotTable::default();
        got.word = 8;
        let mut map = DynsymMap::default();
        map.make_dense(2);
        for index in 0..2 {
            let global = GlobalId::from_u32(index);
            got.entries.push((GotEntry::TpOff(GotTarget::Global(global)), 24 + u64::from(index) * 8));
            map.insert(global, DynamicSymbolId::from_u32(index + 3));
        }
        (got, map)
    }

    #[test]
    fn projection_requires_contiguous_eligible_slots() {
        let (mut got, _) = table();
        let flags = [GF_INTERPOSABLE; 2];
        assert!(super::SymbolicOffsets::checked(&got, &flags[..1]).is_none());
        let entries = super::SymbolicOffsets::checked(&got, &flags).unwrap().entries();
        assert!(entries.eq([(GlobalId::from_u32(0), 24), (GlobalId::from_u32(1), 32)]));
        got.entries[1].1 += 8;
        assert!(super::SymbolicOffsets::checked(&got, &flags).is_none());
    }

    #[test]
    fn symbolic_records_preserve_offsets_ids_addends_and_surrounding_bytes() {
        let (got, map) = table();
        let mut output = [0xa5; 64];
        let mut offset = 8;
        assert!(
            symbolic_tpoff(
                &mut ImageMut::new(&mut output),
                &got,
                &[GF_INTERPOSABLE; 2],
                &map,
                (0x4000, 0x38),
                &mut offset
            )
            .unwrap()
        );
        assert_eq!(offset, 56);
        assert_eq!(&output[..8], &[0xa5; 8]);
        assert_eq!(&output[56..], &[0xa5; 8]);
        for index in 0..2 {
            let record: Rela = bytemuck::pod_read_unaligned(&output[8 + index * 24..32 + index * 24]);
            assert_eq!(
                (record.r_offset, record.r_info, record.r_addend),
                (0x4018 + index as u64 * 8, ((index as u64 + 3) << 32) | 0x38, 0)
            );
        }
    }

    #[test]
    fn mixed_local_unbound_and_addended_slots_keep_the_generic_writer() {
        let (got, map) = table();
        for second in [
            GotEntry::Addr(GotTarget::Global(GlobalId::from_u32(1))),
            GotEntry::TpOff(GotTarget::Local(FileId::from_u32(0), SymbolId::from_u32(1))),
            GotEntry::NegTpOff(GotTarget::Global(GlobalId::from_u32(1))),
            GotEntry::TpOffAt(FileId::from_u32(0), SectionRelocationId::from_usize_unchecked(1, 2)),
        ] {
            let mut mixed = got.clone();
            mixed.entries[1].0 = second;
            let mut output = [0xa5; 64];
            let mut offset = 8;
            assert!(
                !symbolic_tpoff(
                    &mut ImageMut::new(&mut output),
                    &mixed,
                    &[GF_INTERPOSABLE; 2],
                    &map,
                    (0, 0x38),
                    &mut offset
                )
                .unwrap()
            );
            assert_eq!(output, [0xa5; 64]);
            assert_eq!(offset, 8);
        }
        let mut output = [0xa5; 64];
        assert!(!symbolic_tpoff(&mut ImageMut::new(&mut output), &got, &[0; 2], &map, (0, 0x38), &mut 8).unwrap());
        assert_eq!(output, [0xa5; 64]);
        let mut narrow = got.clone();
        narrow.word = 4;
        assert!(
            !symbolic_tpoff(&mut ImageMut::new(&mut output), &narrow, &[GF_INTERPOSABLE; 2], &map, (0, 0x38), &mut 8)
                .unwrap()
        );
        assert_eq!(output, [0xa5; 64]);
    }

    #[test]
    fn malformed_record_ranges_fail_before_writing() {
        let (got, map) = table();
        for start in [0, 8, usize::MAX] {
            let mut output = [0xa5; 47];
            let mut offset = start;
            assert!(
                symbolic_tpoff(
                    &mut ImageMut::new(&mut output),
                    &got,
                    &[GF_INTERPOSABLE; 2],
                    &map,
                    (0, 0x38),
                    &mut offset
                )
                .is_err()
            );
            assert_eq!(output, [0xa5; 47]);
            assert_eq!(offset, start);
        }
    }
}
