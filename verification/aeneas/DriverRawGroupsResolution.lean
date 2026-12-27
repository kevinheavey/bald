import DriverRawGroupsProjection
import BindGroups
import ResolveWalk

/-! The parser and the two resolution crates translate ObjectFile separately.
Only the field transfers below are needed at this boundary. -/
open Aeneas Aeneas.Std
namespace bald_input_parse.DriverRawGroups
open bald_resolve_comdat (Tables bound grouped)
variable {τ σ ρ : Type} [bald_output_apply_types.Foreign τ]
  [bald_resolve_comdat.Foreign σ] [bald_resolve_walk.Foreign ρ]

/-- As in GroupFile, transfer the group records field by field. The
order and offset arrays have the same word types in both translations. -/
structure GroupCopy (u : BaldStage.Parsed τ)
    (v : bald_resolve_comdat.bald_input_types.ObjectFile (σ := σ)) : Prop where
  groups : u.file.comdat_groups.val = v.comdat_groups.val.map grouped
  order : u.file.comdat_order.val = v.comdat_order.val
  offsets : u.file.comdat_offsets.val = v.comdat_offsets.val

theorem tables {u : BaldStage.Parsed τ} {v : bald_resolve_comdat.bald_input_types.ObjectFile (σ := σ)}
    (h : Guards u) (copy : GroupCopy u v) :
    v.comdat_groups.val = [] ∧ ∀ sh < 16, Tables v sh := by
  have empty := List.map_eq_nil_iff.mp (copy.groups.symm.trans h.groups)
  have order := copy.order.symm.trans h.order
  have offsets := copy.offsets.symm.trans h.offsets
  refine ⟨empty,fun sh _ => ?_⟩
  have zero (i : Nat) : bound v i = 0 := by
    simp only [bound,offsets,List.getD_eq_getElem?_getD,List.getElem?_replicate]
    split <;> rfl
  exact ⟨by rw [zero,zero],by rw [zero]; exact Nat.zero_le _,by simp [order]⟩

/-- The three fields of DriverPassKeep.Ungrouped, in declaration order. -/
theorem ungrouped {us : List (BaldStage.Parsed τ)}
    {files : Slice (bald_resolve_comdat.bald_input_types.ObjectFile (σ := σ))}
    (h : Batch us) (copy : List.Forall₂ GroupCopy us files.val) :
    files.val.length ≤ Std.U32.max ∧ (∀ v ∈ files.val, v.comdat_groups.val = []) ∧
      ∀ v ∈ files.val, ∀ sh < 16, Tables v sh := by
  have each : ∀ v ∈ files.val, v.comdat_groups.val = [] ∧ ∀ sh < 16, Tables v sh := by
    intro v mem
    obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
    have left : i < us.length := by rwa [copy.length_eq]
    exact tables (h.each _ (List.getElem_mem left)) ((List.forall₂_iff_get.mp copy).2 i left lt)
  exact ⟨copy.length_eq ▸ h.few,fun v m => (each v m).1,fun v m => (each v m).2⟩

/-- The walk needs only the flags column, including the null header. -/
def FlagCopy (u : BaldStage.Parsed τ)
    (v : bald_resolve_walk.bald_input_types.ObjectFile (σ := ρ)) : Prop :=
  u.file.sections.val.map (·.sh_flags) = v.sections.val.map (·.sh_flags)

theorem clear {us : List (BaldStage.Parsed τ)} {inputs : bald_resolve_walk.Inputs (σ := ρ)}
    (h : Batch us) (copy : List.Forall₂ FlagCopy us inputs.files.val) :
    ∀ v ∈ inputs.files.val, ∀ x ∈ v.sections.val, x.sh_flags.val.testBit 31 = false := by
  intro v mem
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
  have left : i < us.length := by rwa [copy.length_eq]
  have flags := (List.forall₂_iff_get.mp copy).2 i left lt
  simp only [List.get_eq_getElem,FlagCopy] at flags
  intro x hx
  have in_ := List.mem_map_of_mem (f := fun y => y.sh_flags) hx
  rw [← flags] at in_
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp in_
  rw [← eq]
  exact ((h.each _ (List.getElem_mem left)).sections y hy).2

#print axioms tables
#print axioms ungrouped
#print axioms clear
end bald_input_parse.DriverRawGroups
