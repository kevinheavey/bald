import LinkGlobalGeneral

/-! The general resolver reads the defining symbol's real section
before indexing placements. A raw SHN_XINDEX never selects placement
65535 unless that is also the value in the linked index table. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open Locals Locals.bald_input_types Locals.bald_layout_placement
open LinkLayout LinkObjects LinkPlan
namespace LinkReference.GlobalValue
set_option maxRecDepth 16384
set_option maxHeartbeats 4400000

def placement (obj : ObjectFile) (id : InputSymbolId) (ctx : LocalLayout) :
    Result (Option (SectionId × Locals.bald_layout_placement.Placement)) := do
  let index ← SymbolId.impl.index id.sym
  let selected ← ObjectFile.impl.sym_real_section obj index
  match selected with
  | none => ok none
  | some sec =>
    let file := UScalar.cast .Usize id.file
    let ps ← Slice.index_usize ctx.placements file
    let pos ← SectionId.impl.index sec
    let cell ← core.slice.Slice.get
      (core.slice.index.SliceIndexUsizeSlice Locals.bald_layout_placement.Placement) ps pos
    ok (cell.map fun p => (sec,p))

variable {obj : ObjectFile} {id : InputSymbolId} {ctx : LocalLayout} {sec : Nat}
    {s : Binding.Sym} {ps : Slice Locals.bald_layout_placement.Placement}

theorem placement_ok (row : obj.symbols.val[id.sym.val]? = some (LocalValue.symbol s))
    (field : Binding.SectionField obj.shndx_ext id.sym.val s.shndx.val sec)
    (nz : 0 < sec) (fit : sec < 2^32)
    (table : ctx.placements.val[id.file.val]? = some ps) :
    placement obj id ctx = ok (ps.val[sec]?.map fun p => (scalar sec,p)) ∧
      (LocalValue.symbol s).st_shndx.val ≠ 0xfff1 := by
  have ix : (UScalar.cast .Usize id.sym).val = id.sym.val := by simp
  rw [← ix] at row field
  obtain ⟨read,_,normal⟩ := LocalValue.sectionAt row field nz fit
  have small : (scalar sec : Std.U32).val = sec :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt fit)
  exact ⟨by simp [placement,SymbolId.impl.index,read,Slice.index_usize,
    table,SectionId.impl.index,core.slice.Slice.get,small],normal⟩

end LinkReference.GlobalValue
