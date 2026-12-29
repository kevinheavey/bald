import DriverProviderTablesResolution

/-! Recover the split from the two concrete ELF reads and the row borrows
from successful binding queries. No file-global allocation law is needed. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverProviderTables
open DriverProviderPair
open bald_input_parse.DriverProductionCarry (Kept across)
attribute [local instance] scanEnv
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable {σ : Type} [bald_input_parse.Foreign σ]
open DriverBoundPair (Reached)
open DriverBindTables (Object)
open Relr.Elf.Objects (readInfoAs)

private def sorted (b : ByteArray) : Bool :=
  match readInfoAs 8 1 b with
  | .ok f => LinkObjects.orderedBindings f
  | _ => false

theorem splitAtOne {a : Nat} (lt : a < 2) :
    LinkObjects.orderedBindings (infos a) = true ∧
    (infos a).symbols[0]? = some DriverBoundPair.zero ∧
    ∃ z, (infos a).symbols[1]? = some z ∧ z.binding = 1 := by
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
  · have so : sorted DriverPositiveExample.PC.first = true := by decide +kernel
    refine ⟨by simpa only [sorted,left.read] using so,?_,_,startRow,rfl⟩
    rw [← Array.getElem?_toList,left.symbols]; rfl
  · have so : sorted LinkShared.second = true := by decide +kernel
    refine ⟨by simpa only [sorted,right.read] using so,?_,_,definition,rfl⟩
    rw [← Array.getElem?_toList,right.symbols]; rfl

variable [bald_input_parse.Calls σ] {r : DriverReadJoin.Reader σ (Kept σ)}
  {settings i tail strip} {us : Population σ}

theorem first (on : bald_resolve_walk.Contents) (laws : DriverReadJoin.Contracts r) (h : Reached r settings i tail strip us)
    {a : Nat} (lt : a < 2) {u} (pos : us.val[a]? = some u) :
    u.file.first_global.val = 1 := by
  obtain ⟨v,_,idx,_,_,obj⟩ := one laws h on lt
  cases Option.some.inj (idx.symm.trans pos)
  obtain ⟨order,z,_,s,b⟩ := splitAtOne lt
  have low := (obj.reads.globals order _ _ z).mp rfl
  have high := (obj.reads.globals order _ _ s).not.mp (by rw [b]; decide)
  omega

variable [ScanTypes σ]
omit [bald_input_parse.Calls σ] in

/-- The file vector and its actual cell, before projecting to a global. -/
theorem cell {x : Resolution σ} {lost a j g}
    (hit : (binding x lost).of us.val a j = some g) :
    ∃ u ids k, us.val[a]? = some u ∧ x.file_globals.val[a]? = some ids ∧
      ids.val[j - u.file.first_global.val]? = some k ∧ x.globals.val[k.val]? = some g := by
  simp only [BaldStage.Binding.of,binding,Option.bind_eq_bind] at hit
  obtain ⟨u,pos,rest⟩ := Option.bind_eq_some_iff.mp hit
  split at rest
  · contradiction
  obtain ⟨_,row,rest⟩ := Option.bind_eq_some_iff.mp rest
  rw [List.getElem?_map] at row
  obtain ⟨ids,at_,rfl⟩ := Option.map_eq_some_iff.mp row
  obtain ⟨k,num,src⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨u,ids,k,pos,at_,num,src⟩

#print axioms first
#print axioms cell
end LinkReference.Equivalence.DriverProviderTables
