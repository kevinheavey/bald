import DriverPcDispatch

/-! Boundary for classification proofs. At each header the provider
identifies either the silent back edge or the Place operands. Reaching
any other sink arm, or an error, cannot discharge the skip case. -/
open Aeneas Aeneas.Std Result
open LinkReference.Equivalence.DriverPositiveExample
open DriverPcHosts
namespace DriverPcDispatch

def required (file j : Nat) : Mir.Exit :=
  match AtRow file j with
  | none => .skip
  | some x => .place j x false false false

def Feeds (row : Mir.Classifier) : Prop :=
  (∀ j, j < 8 → row 0 j = required 0 j) ∧ (∀ j, j < 6 → row 1 j = required 1 j)

theorem required_ok : Feeds required := ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem operand (file j : Nat) :
    (required file j).input = AtRow file j ∧ (required file j).ordinary j := by
  unfold required
  cases h : AtRow file j with
  | none => exact ⟨rfl,trivial⟩
  | some x =>
    have inRange : x = text 8#u64 ∨ x = text 1#u64 ∨ x = data ∨ x = bss := by
      unfold AtRow at h
      split at h <;> simp_all
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
    rcases inRange with rfl|rfl|rfl|rfl <;> decide

theorem Feeds.inputs {row : Mir.Classifier} (h : Feeds row) : Classifies (Mir.projected row) := by
  constructor
  · intro j m
    rw [Mir.projected,h.1 j m]
    exact (operand 0 j).1
  · intro j m
    rw [Mir.projected,h.2 j m]
    exact (operand 1 j).1

/-- The ordinary arm side conditions hold wherever the actual iterators
visit, even for sections with no effect. -/
theorem Feeds.every {row : Mir.Classifier} (h : Feeds row) (links : Nat → Nat → Bool)
    (file : Nat) (obj : Mir.File) (get : (original.map source)[file]? = some obj)
    (j : Nat) (m : j ∈ Mir.indices false (links file) obj.count) :
    (row file j).ordinary j := by
  rw [files] at get
  rw [finalOrder,List.mem_range] at m
  match file with
  | 0 =>
    have : aFile = obj := Option.some.inj get
    subst obj
    rw [h.1 j m]
    exact (operand 0 j).2
  | 1 =>
    have : bFile = obj := Option.some.inj get
    subst obj
    rw [h.2 j m]
    exact (operand 1 j).2
  | _+2 => simp at get

/-- The exit check is part of this interface, so projecting an unsupported
outcome to none cannot confer success. -/
def Ordinary (row : Mir.Classifier) (links : Nat → Nat → Bool) (threads : Nat)
    (out : bald_layout_bin_serial.bald_layout_script_types.OutSecs) (tables : List Mir.Table) :=
  (∀ file obj, (original.map source)[file]? = some obj →
    ∀ j ∈ Mir.indices false (links file) obj.count, (row file j).ordinary j) ∧
  Mir.bin_impl gnu (original.map source) 2 threads (Mir.projected row) links out tables

theorem fromRows {row : Mir.Classifier} (h : Feeds row) (seed : BaldStage.Addresses)
    (threads : Nat) (links : Nat → Nat → Bool) :
    ∃ out tables, Ordinary row links threads out tables ∧
      ResultFields (Mir.projected row) seed out tables ∧
      ∀ other more, Ordinary row links threads other more → other = out ∧ more = tables := by
  obtain ⟨_,_,_,_,out,tables,run,f,unique⟩ := pc_dispatch h.inputs seed threads links
  exact ⟨out,tables,⟨h.every links,run⟩,f,fun _ _ k => unique _ _ k.2⟩

#print axioms required_ok
#print axioms operand
#print axioms Feeds.inputs
#print axioms Feeds.every
#print axioms fromRows
end DriverPcDispatch
