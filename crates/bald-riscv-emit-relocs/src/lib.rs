//! GNU's RV64 position-dependent rewrite of an `auipc` that cannot reach
//! its target to `lui` (see bald-output-apply-riscv64): the records name
//! the absolute pair that rewrite left (GNU ld PR 27180).
use bald_elf_abi::Rela;
use bald_elf_types::{
    R_RISCV_HI20, R_RISCV_LO12_I, R_RISCV_LO12_S, R_RISCV_PCREL_HI20, R_RISCV_PCREL_LO12_I, R_RISCV_PCREL_LO12_S,
};
use bald_input_types::{ObjectFile, SymbolValue};
use bald_layout_placement::SectionDels;
use bald_reloc_records::Relocations;
use rustc_hash::FxHashMap;

/// Each rewritten high part's input offset, with its symbol and addend.
pub type LuiPairs = FxHashMap<u64, (u32, i64)>;

/// The section's rewritten high parts: `value` gives a symbol's address,
/// `place` an input offset's output address.
pub fn lui_pairs(
    relas: impl Iterator<Item = Rela>,
    value: impl Fn(usize) -> Option<u64>,
    place: impl Fn(u64) -> Option<u64>,
) -> LuiPairs {
    let mut pairs = LuiPairs::default();
    for rela in relas.filter(|rela| rela.rtype() == R_RISCV_PCREL_HI20) {
        let (Some(symbol), Some(p)) = (value(rela.sym() as usize), place(rela.r_offset)) else { continue };
        let t = (symbol as i64).wrapping_add(rela.r_addend);
        if i32::try_from(t.wrapping_sub(p as i64).wrapping_add(0x800)).is_err()
            && i32::try_from(t.wrapping_add(0x800)).is_ok()
        {
            pairs.insert(rela.r_offset, (rela.sym(), rela.r_addend));
        }
    }
    pairs
}

/// The record for `rela` once its pair became `lui`/`%lo`, if it did.
pub fn rewritten(obj: &ObjectFile<'_>, shndx: usize, rela: &Rela, pairs: &LuiPairs) -> Option<Rela> {
    let rtype = rela.rtype();
    if rtype == R_RISCV_PCREL_HI20 {
        return pairs
            .contains_key(&{ rela.r_offset })
            .then(|| Rela { r_info: (rela.r_info & !0xffff_ffff) | u64::from(R_RISCV_HI20), ..*rela });
    }
    let label = obj.symbols.get(rela.sym() as usize)?;
    obj.sym_real_section(rela.sym() as usize).filter(|section| section.index() == shndx)?;
    let &(sym, addend) = pairs.get(&{ label.st_value })?;
    let low = if rtype == R_RISCV_PCREL_LO12_I { R_RISCV_LO12_I } else { R_RISCV_LO12_S };
    Some(Rela {
        r_offset: rela.r_offset,
        r_info: (u64::from(sym) << 32) | u64::from(low),
        r_addend: addend.wrapping_add(rela.r_addend),
    })
}

/// The record to emit for `rela` in a GNU RV64 position-dependent link,
/// with `rtype` updated; `pairs` is the section's, built on first use.
pub fn record(
    obj: &ObjectFile<'_>,
    (shndx, relas): (usize, &Relocations<'_>),
    rela: Rela,
    (values, flags, deletions, base): (&[SymbolValue], &[u8], Option<&SectionDels>, u64),
    pairs: &mut Option<LuiPairs>,
    rtype: &mut u32,
) -> Rela {
    if !matches!(*rtype, R_RISCV_PCREL_HI20 | R_RISCV_PCREL_LO12_I | R_RISCV_PCREL_LO12_S) {
        return rela;
    }
    let pairs = pairs.get_or_insert_with(|| {
        let value = |si: usize| values.get(si).and_then(|value| value.get(flags[si]));
        let place = |offset| {
            let deleted = deletions.is_some_and(|sd| sd.deleted_at(offset));
            (!deleted).then(|| base + deletions.map_or(offset, |sd| sd.remap(offset.into()).get()))
        };
        lui_pairs(relas.iter(), value, place)
    });
    let rewritten = rewritten(obj, shndx, &rela, pairs);
    *rtype = rewritten.map_or(*rtype, |rela| rela.rtype());
    rewritten.unwrap_or(rela)
}
