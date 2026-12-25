import LinkGlobalAbsolute

/-! The general resolver uses the same section arithmetic for ordinary
definitions. If all deletions leave symbols in place, it reads nothing
else of them. -/
open Aeneas Aeneas.Std Result
open Locals Locals.bald_input_types Locals.bald_layout_placement
open Locals.bald_layout_merge_types Locals.bald_elf_abi
namespace LinkReference.GlobalValue
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

/-- No deletion moves a symbol, as the shipped `moves_symbols` answers. How it finds out is left to it. -/
def Stays (del : Deletions) : Prop := Deletions.impl.moves_symbols del = ok false

theorem unmoved {del : Deletions} (stays : Stays del)
    (id : InputSectionId) (off : InputOffset) : Deletions.impl.remap_symbol del id off = ok off := by
  unfold Stays at stays
  simp [Deletions.impl.remap_symbol,stays]

/-- A link that relaxes nothing starts with such a table. -/
theorem nothing : ∃ del : Deletions, Deletions.Insts.CoreDefaultDefault.default = ok del ∧ Stays del :=
  ⟨_,rfl,by simp [Stays,Deletions.impl.moves_symbols,std.collections.hash.map.HashMap.len,std.collections.hash.set.HashSet.len]⟩

theorem general {obj : ObjectFile} {sym : Sym} {id : InputSymbolId} {del : Deletions}
    {p : Locals.bald_layout_placement.Placement} {out : OutputSection} {os : Slice OutputSection}
    (elf64 : obj.elf32 = false) (row : obj.symbols.val[id.sym.val]? = some sym)
    (abs : sym.st_shndx.val ≠ 65521) (live : 2 < p.out_sec.val)
    (placed : os.val[(~~~ p.out_sec).val]? = some out) (stays : Stays del)
    (sec : SectionId) (merge : Slice FragMap) :
    bald_layout_assign_symbols.section_sym_value obj id (some (sec,p)) os merge del =
      ok (.Ok (core.num.U64.wrapping_add (core.num.U64.wrapping_add out.addr p.offset) sym.st_value)) := by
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
    InputOffset.Insts.CoreConvertFromU64.from,unmoved stays,RelaxedOffset.impl.get,elf64,lift]

end LinkReference.GlobalValue
