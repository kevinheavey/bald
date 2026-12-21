import LinkGlobalAbsolute

/-! The general resolver uses the same section arithmetic for ordinary
definitions. Only the cardinalities of the deletion and tail tables
are read when all deletions leave symbols in place. -/
open Aeneas Aeneas.Std Result
open Locals Locals.bald_input_types Locals.bald_layout_placement
open Locals.bald_layout_merge_types Locals.bald_elf_abi
namespace LinkReference.GlobalValue
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

theorem unmoved {del : Deletions} (tails : del.map.size.val = del.tails.keys.length)
    (id : InputSectionId) (off : InputOffset) : Deletions.impl.remap_symbol del id off = ok off := by
  have le : del.tails.keys.length ≤ Std.Usize.max := by rw [← tails]; scalar_tac
  have cast : (⟨BitVec.ofNat _ del.tails.keys.length⟩ : Std.Usize) = del.map.size := by
    apply UScalar.eq_of_val_eq
    rw [← tails]
    exact (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by scalar_tac))
  have exactSize : Locals.std.collections.hash.set.HashSet.impl.len del.tails = ok del.map.size := by
    unfold Locals.std.collections.hash.set.HashSet.impl.len
    rw [ite_eq_left le,cast]
  simp [Deletions.impl.remap_symbol,Deletions.impl.moves_symbols,
    Locals.std.collections.hash.map.HashMap.impl.len,exactSize]

theorem general {obj : ObjectFile} {sym : Sym} {id : InputSymbolId} {del : Deletions}
    {p : Locals.bald_layout_placement.Placement} {out : OutputSection} {os : Slice OutputSection}
    (elf64 : obj.elf32 = false) (row : obj.symbols.val[id.sym.val]? = some sym)
    (ordinary : sym.st_shndx.val < 0xff00) (live : 2 < p.out_sec.val)
    (placed : os.val[(~~~ p.out_sec).val]? = some out) (tails : del.map.size.val = del.tails.keys.length)
    (sec : SectionId) (merge : Slice FragMap) :
    bald_layout_assign_symbols.section_sym_value obj id (some (sec,p)) os merge del =
      ok (.Ok (core.num.U64.wrapping_add (core.num.U64.wrapping_add out.addr p.offset) sym.st_value)) := by
  have abs : sym.st_shndx.val ≠ 65521 := by omega
  have drop : p.out_sec.val ≠ 0 := by omega
  have eh : p.out_sec.val ≠ 1 := by omega
  have merged : p.out_sec.val ≠ 2 := by omega
  have fits : sec.val ≤ Std.U32.rMax := Nat.le_of_lt_succ sec.hmax
  simp [bald_layout_assign_symbols.section_sym_value,SymbolId.impl.index,Slice.index_usize,row,
    Sym.impl.is_abs,SHN_ABS,abs,SectionId.impl.index,PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq,
    MERGE_SEC,PlacementTarget.impl.MERGE,merged,DROPPED,PlacementTarget.impl.DROPPED,drop,
    EH_FRAME_SEC,PlacementTarget.impl.EH_FRAME,eh,PlacementTarget.impl.output_index,
    PlacementTarget.impl.output_section,live,OutputSectionId.impl.from_u32,placed,
    SectionId.impl.from_usize_unchecked,fits,InputSectionId.impl.new,
    core.convert.IntoFrom.into,
    InputOffset.Insts.CoreConvertFromU64.from,unmoved tails,RelaxedOffset.impl.get,elf64,lift]

end LinkReference.GlobalValue
