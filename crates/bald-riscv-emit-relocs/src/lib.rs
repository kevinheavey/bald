//! The rewrite of an `auipc` to the `lui` of its target
//! (`bald_riscv_encoding::AbsolutePairs`): the records name the absolute
//! pair that rewrite left (GNU ld PR 27180).
use bald_elf_abi::Rela;
use bald_elf_types::{
    R_RISCV_HI20, R_RISCV_LO12_I, R_RISCV_LO12_S, R_RISCV_PCREL_HI20, R_RISCV_PCREL_LO12_I, R_RISCV_PCREL_LO12_S,
};
use bald_input_types::{ObjectFile, SymbolValue};
use bald_layout_placement::SectionDels;
use bald_reloc_records::Relocations;
use bald_riscv_encoding::AbsolutePairs;
use rustc_hash::FxHashMap;

/// Each rewritten high part's input offset, with its symbol and addend.
pub type LuiPairs = FxHashMap<u64, (u32, i64)>;

/// The section's rewritten high parts: `value` gives a symbol's address,
/// `place` an input offset's output address, `undefined_weak` whether
/// nothing defines a weak symbol.
pub fn lui_pairs(
    absolute: AbsolutePairs,
    relas: impl Iterator<Item = Rela>,
    value: impl Fn(usize) -> Option<u64>,
    undefined_weak: impl Fn(usize) -> bool,
    place: impl Fn(u64) -> Option<u64>,
) -> LuiPairs {
    let mut pairs = LuiPairs::default();
    for rela in relas.filter(|rela| rela.rtype() == R_RISCV_PCREL_HI20) {
        let (Some(symbol), Some(p)) = (value(rela.sym() as usize), place(rela.r_offset)) else { continue };
        let t = (symbol as i64).wrapping_add(rela.r_addend);
        if absolute.takes(t, rela.r_addend, p as i64, || undefined_weak(rela.sym() as usize)) {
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

/// The record to emit for `rela`, with `rtype` updated; `pairs` is the
/// section's, built on first use. Other machines' records stay as they are.
pub fn record(
    (absolute, undefined_weak): (AbsolutePairs, impl Fn(usize) -> bool),
    obj: &ObjectFile<'_>,
    (shndx, relas): (usize, &Relocations<'_>),
    rela: Rela,
    (values, flags, deletions, base): (&[SymbolValue], &[u8], Option<&SectionDels>, u64),
    pairs: &mut Option<LuiPairs>,
    rtype: &mut u32,
) -> Rela {
    if obj.e_machine != bald_elf_types::EM_RISCV
        || !matches!(*rtype, R_RISCV_PCREL_HI20 | R_RISCV_PCREL_LO12_I | R_RISCV_PCREL_LO12_S)
    {
        return rela;
    }
    let pairs = pairs.get_or_insert_with(|| {
        let value = |si: usize| values.get(si).and_then(|value| value.get(flags[si]));
        let place = |offset| {
            let deleted = deletions.is_some_and(|sd| sd.deleted_at(offset));
            (!deleted).then(|| base + deletions.map_or(offset, |sd| sd.remap(offset.into()).get()))
        };
        lui_pairs(absolute, relas.iter(), value, undefined_weak, place)
    });
    let rewritten = rewritten(obj, shndx, &rela, pairs);
    *rtype = rewritten.map_or(*rtype, |rela| rela.rtype());
    rewritten.unwrap_or(rela)
}
