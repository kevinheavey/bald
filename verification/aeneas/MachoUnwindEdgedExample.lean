import MachoUnwindEdgesExample
import MachoUnwindEdged

/-! The object of `MachoUnwindEdgeCases` as the Lean linker sees it, for which the assumptions of `edged` hold. -/
open Aeneas Aeneas.Std Result bald_macho_unwind_graph MachoUnwindEdges MachoUnwindEdged
open MachoLink.Bald (Parts Edged)
open MachoUnwindEdgeCases (object part vec)
open MachoUnwindEdgesExample (vec_is)
namespace MachoUnwindEdgedExample
attribute [local instance] MachoUnwindEdgeCases.types MachoUnwindEdgeCases.calls

def section_ (name_ : String) (size : Nat) : MachoLink.Section := { (default : MachoLink.Section) with «name» := name_, size := size }
def records : List MachoLink.Reloc.Record := MachoUnwindEdgeCases.records.val.map recordOf
def row (called : String) (type : Nat) : MachoLink.Read.Row := ⟨called, type, 1, 0, 0, none⟩

def parts : Parts where
  held := { arch := .arm64, atoms := true, records := [[], [], [], [], records, [], []], rows := [row "_g" 15, row "_person" 15, row "own" 14]
            sections := [section_ "__text" 4, section_ "__text" 4, section_ "__gcc_except_tab" 4, section_ "__text" 4, section_ "__compact_unwind" 96, section_ "__text" 4, section_ "__data" 32] }
  pieces := []
  home := [1, 3, 3]

theorem table {n s rs} (h : parts.Compact n s rs) : n = 4 ∧ s = section_ "__compact_unwind" 96 ∧ rs = records := by
  obtain ⟨h1, h2, h3, _⟩ := h
  match n with
  | 0 | 1 | 2 | 3 | 5 | 6 => cases h1; exact absurd h2 (by decide)
  | 4 => cases h1; cases h3; exact ⟨rfl, rfl, rfl⟩
  | n+7 => cases h1

theorem shows_ : Shows object parts where
  wide := by decide
  tables n s rs h := by
    obtain ⟨rfl, rfl, rfl⟩ := table h
    refine ⟨part 1#u32 96#u64 MachoUnwindEdgeCases.records, rfl, rfl, Nat.le_refl _, rfl, ?_⟩
    show ∀ r ∈ MachoUnwindEdgeCases.records.val, _
    rw [show MachoUnwindEdgeCases.records.val = _ from vec_is]
    simp
  rows r y h := by
    match r with
    | 0 | 1 | 2 => cases h; exact ⟨_, rfl, rfl⟩
    | r+3 => cases h
  home := by rw [show object.sym_sect.val = _ from vec_is]; rfl
  tests _ _ := ⟨_, rfl⟩

/-- **The records are Bald's edges**: that of the function at 0 leads to its personality function, and that of function 5 to its exception table. -/
theorem made : ∃ edge : Nat → Nat → Nat → Prop, Edged (fun o => if o = 0 then some parts else none) edge ∧ edge 0 0 3 ∧ edge 0 5 2 := by
  obtain ⟨row, run, -, -, own, -, last⟩ := MachoUnwindEdgesExample.kept
  refine ⟨fun o n m => o = 0 ∧ Edge row 0#u32 n m, edged MachoUnwindEdgesExample.orders fun o q h => ?_, ⟨rfl, own⟩, ⟨rfl, last⟩⟩
  split at h
  · next zero =>
    cases h
    exact ⟨0#u32, (), object, _, row, zero.symm, rfl, shows_, run, fun n m e => ⟨zero, e⟩⟩
  · cases h

/-- And there is a table to speak of. -/
theorem there : parts.Compact 4 (section_ "__compact_unwind" 96) records := ⟨rfl, rfl, rfl, by
  unfold records; rw [show MachoUnwindEdgeCases.records.val = _ from vec_is]; decide⟩

#print axioms made
end MachoUnwindEdgedExample
