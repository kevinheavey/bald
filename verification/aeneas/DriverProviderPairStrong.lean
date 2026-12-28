import DriverProviderPairFiles
import DriverResolvedStrong

/-! The ordinary selection uses the same two objects as the positive
program. Derive the strong provider and survival guards before binding. -/
open Aeneas Aeneas.Std bald_input_parse
namespace LinkReference.Equivalence.DriverProviderPair
open DriverBoundPair DriverBindTables
open DriverBindOrdinary.Pair (chosen pair success)
open DriverPositiveExample.PC (files first a)
open DriverRouteEvidence.Witness (o1)
open DriverResolvedStrong (Rows Sole Ordinary DirectRows)
open DriverProductionCarry (Kept)
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

theorem size : chosen.files.size = 2 := by rw [pair]; rfl

theorem tables : Rows chosen.files reg infos where
  size := size
  reads f lt := by
    rw [size] at lt
    rw [pair]
    rcases (show f = 0 ∨ f = 1 by omega) with rfl | rfl
    · exact ⟨first,"a.o",a,rfl,DriverPositiveExample.PC.read_a,rfl,left.read,rfl⟩
    · exact ⟨LinkShared.second,"b.o",SystemExample.b,rfl,SystemExample.read_b,rfl,right.read,rfl⟩
  plain f lt j z row global := by
    rw [size] at lt
    rcases rows lt row with ⟨_,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
    · exact (global rfl).elim
    all_goals decide

theorem ordinary : Ordinary o1 :=
  ⟨success.opts.machine,success.opts.gnu,success.opts.script,success.opts.defs,success.opts.versions⟩

theorem sole {n f j} (st : DriverStrongHome.Strong chosen.files n f j) : Sole chosen n f j :=
  ⟨st,fun _ _ other => unique other st,fun _ loc => clean st loc,
    success.external _ (by rw [getElem!_pos chosen.files f st.file]; exact Array.getElem_mem st.file)⟩

theorem start : Sole chosen "_start" 0 1 := sole strongStart
theorem target : Sole chosen "f" 1 1 := sole strongTarget

theorem survives (f : Nat) (lt : f < 2) :
    ∃ lost, chosen.dropped[f]? = some lost ∧
      chosen.files[f]!.loses lost chosen.files[f]!.symbols[1]! = false := by
  rcases (show f = 0 ∨ f = 1 by omega) with rfl | rfl
  · exact start.kept success.search
  · exact target.kept success.search

variable {σ : Type} [Foreign σ] [Calls σ] {r : DriverReadJoin.Reader σ (Kept σ)}
  {settings i tail strip} {us : Slice (Object σ)}

theorem direct (laws : DriverReadJoin.Contracts r) (h : Reached r settings i tail strip us)
    (on : bald_resolve_walk.Contents) : DirectRows (walk us) on infos us.val positions reg chosen.files :=
  ⟨tables,by rw [(count h).1]; rfl,(count h).1.symm,together laws h on⟩

/-- File and symbol in each strong visit, independently of the order in
which shards run. -/
theorem visits (laws : DriverReadJoin.Contracts r) (h : Reached r settings i tail strip us)
    (on : bald_resolve_walk.Contents) (a : Nat) (lt : a < 2) :
    ∃ v, (walk us).files.val[a]? = some v ∧
      let o := bald_resolve_walk.look v (bald_resolve_walk.maskOf (walk us) a) (on.leaves a) a 1
      (show Std.U32 from o.source.file).val = a ∧
      (show Std.U32 from o.source.sym).val = 1 ∧ o.strong = true := by
  have get := List.getElem?_eq_getElem (show a < (walk us).files.val.length by rwa [(count h).2])
  have at_ : ∃ s, (infos a).symbols[1]? = some s ∧ s.binding = 1 ∧ s.sect ≠ 0 := by
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · exact ⟨_,startRow,rfl,by decide⟩
    · exact ⟨_,definition,rfl,by decide⟩
  obtain ⟨s,row,binding,nz⟩ := at_
  have mem : (1,s) ∈ bald_resolve_walk.called (infos a) (LinkObjects.key s.name) :=
    List.mem_filter.mpr ⟨List.mk_mem_indexed_iff_getElem?.mpr (by rwa [Array.getElem?_toList]),by simp [binding]⟩
  obtain ⟨file,num,strong⟩ := (direct laws h on).visit get mem
  exact ⟨_,get,file,num,strong.mpr ⟨binding,nz⟩⟩

#print axioms tables
#print axioms start
#print axioms target
#print axioms survives
#print axioms direct
#print axioms visits
end LinkReference.Equivalence.DriverProviderPair
