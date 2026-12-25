import WrittenSymbols

/-! The assumptions of `written` can hold together: an import, two exports and another name of a copied variable. -/
open Aeneas Aeneas.Std Result
open WrittenSymbols
open ExportTable (small Ordered)
open bald_layout_dyn_gnu_order.bald_input_types (GlobalId)
open bald_layout_dyn_gnu_order.bald_layout_types (DynStringOffset)
namespace WrittenWitness

/-- The table after `order`, which gives the other name row 4. -/
def moved : Tables := { small with aliases := .from [⟨30#u32,0#u32,4#u32,0#u8,false,false,0#u64⟩] (by simp; scalar_tac) }

theorem ordered : Ordered small moved false 1 id := by
  refine ExportTable.still ExportTable.given_small moved.aliases small.hashes ⟨rfl,fun j a at_ => ?_⟩ (fun q at_ h _ none_ => by simp [small] at none_)
  match j, at_ with
  | 0, at_ =>
    have : (⟨30#u32,0#u32,0#u32,0#u8,false,false,0#u64⟩ : Alias) = a := by simpa [small] using at_
    subst this
    exact ⟨4#u32,by simp [small,ExportRows.symbol],by simp [moved]⟩

/-- The same other name for the writer. -/
def copies : Slice Written := .from [⟨30#u32,0#u32,4#u32,0#u8,false,false,0#u64⟩] (by simp; scalar_tac)

theorem same : List.Forall₂ Same copies.val moved.aliases.val := by
  simp only [copies,moved,Slice.from_val]
  exact .cons ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ .nil

def row (place : Std.U32) : Sym := ⟨place,0#u8,0#u8,0#u16,0#u64,0#u64⟩

/-- A writer that puts only the name into a row. -/
def writes : bald_output_dyn_symbols.MakeRows Unit Unit where
  of_alias _ _ := fail .panic
  ordinary _ position _ slots := match small.name_offsets.val[position.val]? with
    | some place => ok (.Ok (row place),slots)
    | none => fail .panic

theorem reads : Reads writes moved () fun _ place s => s = row place := by
  intro position index o o' s called
  unfold writes at called
  dsimp only at called
  cases at_ : small.name_offsets.val[position.val]? with
  | none => rw [at_] at called; simp at called
  | some place =>
    rw [at_] at called
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    refine ⟨_,place,List.getElem?_eq_getElem (show position.val < moved.dynsyms.val.length from lt),at_,?_⟩
    simp only [ok.injEq,core.result.Result.Ok.injEq,Prod.mk.injEq] at called
    exact called.1.symm

/-- The numbers that `written` asks for. -/
theorem sizes : small.name_offsets.val.length = small.dynsyms.val.length ∧ SeatedSymbols.count moved = 4 ∧ 4 < Std.Usize.max ∧ (4+4095)/4096 = 1 := by
  refine ⟨rfl,?_,by scalar_tac,rfl⟩
  simp [SeatedSymbols.count,moved,small]

#print axioms ordered
#print axioms same
#print axioms reads
#print axioms sizes
end WrittenWitness
