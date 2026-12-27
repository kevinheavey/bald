import DriverBindTablesBatch
import DriverPassKeep

/-! A single slice of stamped files supplies both walks. The fast guard
inspects every COMDAT slice. The general translated walk and file_mask
justify the masks of this branch before legacy linkonce processing. -/
open Aeneas Aeneas.Std Result bald_input_parse
namespace LinkReference.Equivalence.DriverBindTables
open DriverProductionCarry (Kept across)
open DriverPassKeep (Ungrouped Collected Clear initial fast)
open bald_resolve_walk (Inputs maskOf symbolsOf Visit)
variable {σ : Type} [Foreign σ]

abbrev Masks := Slice (Option (alloc.vec.Vec Bool))

def ungrouped (us : Slice (Object σ)) : Bool :=
  (across groupFile us).val.all fun v => v.comdat_groups.val.isEmpty

theorem guard_iff (us : Slice (Object σ)) :
    ungrouped us = true ↔ ∀ v ∈ (across groupFile us).val,
      core.slice.Slice.is_empty v.comdat_groups = ok true := by
  simp [ungrouped,List.all_eq_true,Slice.length]

def walk (us : Slice (Object σ)) : Inputs (σ := Kept σ) :=
  fast ⟨across walkFile us,Slice.from [] (by simp),⟨false,false⟩⟩

/-- Partial adapter for the group's fast branch only. A grouped input
must instead go through the slow path. -/
def masks (us : List (Object σ)) : Option Masks :=
  if fits : us.length ≤ Std.Usize.max then
    let files := Slice.from us fits
    if ungrouped files then some (walk files).discarded else none
  else none

structure Pass (us : Slice (Object σ)) : Prop where
  empty : Ungrouped (across groupFile us)
  collected : Collected (across groupFile us) initial
  published : DriverPassKeep.Published (across groupFile us) initial (walk us)
  clear : Clear (walk us)

variable {us : Slice (Object σ)}

theorem passOf (h : DriverRawGroups.Batch us.val) : Pass us := by
  have copy : List.Forall₂ DriverRawGroups.GroupCopy us.val (across groupFile us).val := by
    rw [across,Slice.from_val,List.forall₂_map_right_iff,List.forall₂_same]
    exact fun u _ => groups u
  have flags_ : List.Forall₂ DriverRawGroups.FlagCopy us.val (walk us).files.val := by
    change List.Forall₂ _ _ (across walkFile us).val
    rw [across,Slice.from_val,List.forall₂_map_right_iff,List.forall₂_same]
    exact fun u _ => flags u
  obtain ⟨few,empty,tables⟩ := DriverRawGroups.ungrouped h copy
  have hu : Ungrouped (across groupFile us) := ⟨few,empty,tables⟩
  refine ⟨hu,hu.collect,hu.fastPath (by simp [across]) ?_,DriverRawGroups.clear h flags_⟩
  intro n f v hf hv
  simp only [across,Slice.from_val,List.getElem?_map] at hf hv
  cases e : us.val[n]? with
  | none => simp [e] at hf
  | some u =>
    simp only [e,Option.map_some,Option.some.injEq] at hf hv
    subst f v
    simp [groupFile,walkFile,across]

theorem Pass.branch (p : Pass us) : ungrouped us = true := by
  apply List.all_eq_true.mpr
  intro f mem
  simp [p.empty.empty f mem]

theorem Pass.comdat (p : Pass us) : masks us.val = some (walk us).discarded := by
  have eq : Slice.from us.val us.property = us := Slice.ext _ _ (by simp)
  rw [masks,dite_eq_left us.property]
  dsimp only
  rw [eq,ite_eq_left p.branch]

theorem Pass.noLoss (p : Pass us) (n : Nat) : maskOf (walk us) n = none :=
  p.empty.noMask p.collected p.published n

theorem Pass.rows (p : Pass us) (on : bald_resolve_walk.Contents) (done : List bald_resolve_walk.Place)
    (nm : Nat) (o : Visit (Kept σ)) (mem : o ∈ symbolsOf (walk us) on done nm) :
    o.live = (o.sym.st_shndx.val != 0) :=
  p.empty.liveRows p.collected p.published p.clear on done nm o mem

/-- For any position and symbol, the concrete input row of the walk has
the original symbol, origin and definition status. No enumeration or
winner assumption. This includes local rows before first_global. -/
theorem Pass.definition (p : Pass us) {a j : Nat} {u sym}
    (file : us.val[a]? = some u) (slot : u.file.symbols.val[j]? = some sym) (on : bald_resolve_walk.Contents) :
    (walk us).files.val[a]? = some (walkFile u) ∧
    (walkFile u).origin.rank = u.file.origin.rank ∧
    (walkFile u).origin.extraction_order = u.file.origin.extraction_order ∧
    ∃ x, (walkFile u).symbols.val[j]? = some x ∧ bald_resolve_walk.sym x = sym ∧
      bald_resolve_walk.lost (walkFile u) (maskOf (walk us) a) (on.leaves a) j = false ∧
      (sym.st_shndx.val ≠ 0 → bald_resolve_walk.Counts x false ∨ x.st_shndx.val = 0xfff2) := by
  have here : (walk us).files.val[a]? = some (walkFile u) := by
    simp [walk,fast,across,file]
  rw [(symbols u).symbols,List.getElem?_map] at slot
  obtain ⟨x,at_,rfl⟩ := Option.map_eq_some_iff.mp slot
  refine ⟨here,rfl,rfl,x,at_,rfl,p.empty.visit p.collected p.published p.clear on here j,?_⟩
  intro defined
  by_cases common : x.st_shndx.val = 0xfff2
  · exact .inr common
  · exact .inl ⟨defined,common,rfl⟩

#print axioms guard_iff
#print axioms passOf
#print axioms Pass.branch
#print axioms Pass.comdat
#print axioms Pass.noLoss
#print axioms Pass.rows
#print axioms Pass.definition
end LinkReference.Equivalence.DriverBindTables
