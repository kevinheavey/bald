import DriverRefusalWeakPair
import DriverRefusalWeakReference

/-! Use the actual bytes and symbol numbers of the selected inputs.
Neither their order in the global vector nor the shard function is fixed. -/
open Aeneas Aeneas.Std Result BindFinish DriverResolvedStrong
namespace LinkReference.Equivalence.DriverRefusalWeak
open DriverProductionRefusal DriverDiagClosed
open bald_resolve_walk (Inputs Contents places spelling nameAt)
open bald_resolve_assign (Tabled At Three)
open Relr.Elf.Objects (FileInfo)
open bald_undefined_diagnose DriverDiagLive
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {α δ ρ σ : Type} [SharedTypes.Foreign α] [bald_undefined_diagnose.Foreign δ]
  [bald_resolve_walk.Foreign ρ] [bald_resolve_assign.Foreign σ]
  {p : BaldStage.Program α} {j : Job δ}
open bald_input_types (GlobalId)
variable {b : Batch ρ p} {f i : Nat} {z : ElfRow}


open DriverGnuDomain.MissingPair

structure Pair (b : Batch ρ p) : Prop where
  ordered : Ordered b
  entry : b.AtRow 0 1 startRow
  missing : b.AtRow 0 2 missingRow
  callee : b.AtRow 1 1 providedRow
  all : ∀ f i z, b.AtRow f i z → (f = 0 ∧ i = 1 ∧ z = startRow) ∨
    (f = 0 ∧ i = 2 ∧ z = missingRow) ∨ (f = 1 ∧ i = 1 ∧ z = providedRow)

private theorem readAt {bytes xs} (raw : b.raw[f]? = some bytes)
    (read : decoded bytes = some (true,xs)) :
    LinkObjects.orderedBindings (b.infos f) = true ∧ (b.infos f).symbols.toList = xs := by
  have d := b.direct 0 (by decide)
  have lt := (List.getElem?_eq_some_iff.mp raw).1
  rw [← d.rows.size] at lt
  obtain ⟨_,_,_,here,_,_,parse,_⟩ := d.rows.reads _ lt
  cases Option.some.inj (here.symm.trans raw)
  rw [decoded,parse] at read
  simpa [Except.toOption] using read

theorem pair (raw : b.raw = [first,LinkShared.second]) : Pair b := by
  have d := b.direct 0 (by decide)
  have size : b.inputs.files.val.length = 2 := by rw [← d.size,d.rows.size,raw]; rfl
  obtain ⟨ordA,a⟩ := readAt (b := b) (f := 0) (by rw [raw]; rfl) caller
  obtain ⟨ordB,c⟩ := readAt (b := b) (f := 1) (by rw [raw]; rfl) provider
  refine ⟨?_,⟨by omega,?_,by decide⟩,⟨by omega,?_,by decide⟩,⟨by omega,?_,by decide⟩,?_⟩
  · intro f hf
    rcases (show f = 0 ∨ f = 1 by omega) with rfl | rfl <;> assumption
  · rw [← Array.getElem?_toList,a]; rfl
  · rw [← Array.getElem?_toList,a]; rfl
  · rw [← Array.getElem?_toList,c]; rfl
  · rintro f i z ⟨hf,hi,nz⟩
    rw [← Array.getElem?_toList] at hi
    rcases (show f = 0 ∨ f = 1 by omega) with rfl | rfl
    · rw [a] at hi
      have := (List.getElem?_eq_some_iff.mp hi).1
      simp only [List.length_cons,List.length_nil] at this
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
        simp at hi <;> subst z <;> first | exact absurd rfl nz | simp
    · rw [c] at hi
      have := (List.getElem?_eq_some_iff.mp hi).1
      simp only [List.length_cons,List.length_nil] at this
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
        simp at hi <;> subst z <;> first | exact absurd rfl nz | simp

theorem Pair.absent (x : Pair b) : b.Unprovided missingRow.name := by
  intro f i z h eq
  rcases x.all _ _ _ h with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
  · exact absurd eq (by decide)
  · exact ⟨rfl,rfl⟩
  · exact absurd eq (by decide)

theorem Pair.supplied (x : Pair b) : ¬ b.Unprovided providedRow.name := by
  intro h
  exact absurd (h _ _ _ x.callee rfl).2 (by decide)

theorem Pair.incompatible (x : Pair b) (t : Tables σ b j) (few : j.res.globals.val.length < 2^32) :
    ¬ Consistent j.res j.args := by
  apply t.synthetic few x.ordered (n := LinkReserved.ascii "_end") (by unfold Three; decide)
  intro f i z h
  rcases x.all _ _ _ h with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> decide

#print axioms pair
#print axioms Pair.supplied
#print axioms Pair.incompatible
end LinkReference.Equivalence.DriverRefusalWeak
