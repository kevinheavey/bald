import DriverPcDispatchClassifier

/-! Distinguish the two thresholds, const-generic arms, file order and
skip vs sink. These controls run on the definitions checked by the
development MIR verifier. -/
open Aeneas Aeneas.Std
open DriverPcHosts
namespace DriverPcDispatch.Controls
open Mir

def atCount (n : Nat) : Mir.File := {aFile with count := n}

#guard bin_core gnu [atCount 8191] == .serial false false
#guard bin_core gnu [atCount 8191,atCount 1] == .parallel
#guard !classified 8192 16
#guard !classified 16383 2
#guard !classified 16384 1
#guard classified 16384 2
#guard bin_core {gnu with unique := true} [atCount 8192] == .serial false false
#guard bin_core {gnu with mbind := true} [atCount 8192] == .serial false false
#guard bin_core {gnu with mode := 1} [atCount 8192] == .serial false false
#guard bin_core gnu [{aFile with common := true},bFile] == .serial false false
#guard bin_core gnu [aFile,{bFile with common := true}] == .serial true false
#guard bin_core {gnu with fragment := true} [aFile,bFile] == .serial false true
#guard indices false (· == 2) 5 == [0,1,2,3,4]
#guard indices true (· == 2) 5 == [0,1,3,4,2]

theorem shortMask (threads : Nat) (emit : Emit) (links out tables) :
    ¬ Mir.bin_impl gnu [aFile,bFile] 1 threads emit links out tables := by
  intro r
  exact (by decide : ¬ 2 ≤ 1) r.2.2.2.2.2.2.2.2.1

theorem noOther {row : Classifier} (bad : row 0 2 = .other) (links threads out tables) :
    ¬ Ordinary row links threads out tables := by
  intro r
  have no := r.1 0 aFile (by rw [files]; rfl) 2 (by rw [finalOrder]; decide)
  rw [bad] at no
  exact no

theorem wrongPlace :
    ¬ (Exit.place 2 data false false false).ordinary 3 ∧
    ¬ (Exit.place 3 data true false false).ordinary 3 ∧
    ¬ (Exit.place 3 data false true false).ordinary 3 ∧
    ¬ (Exit.place 3 data false false true).ordinary 3 := by
  simp [Exit.ordinary]

theorem fileOrder :
    ¬ Classifies (fun f j => AtRow (1-f) j) := by
  intro bad
  have h := bad.1 2 (by decide)
  change some data = none at h
  cases h

theorem live (seed : BaldStage.Addresses) (threads : Nat) :
    ∃ out tables, Ordinary required (fun _ _ => false) threads out tables ∧
      ResultFields (Mir.projected required) seed out tables := by
  obtain ⟨out,tables,r,f,_⟩ := fromRows required_ok seed threads (fun _ _ => false)
  exact ⟨out,tables,r,f⟩

#print axioms shortMask
#print axioms noOther
#print axioms wrongPlace
#print axioms fileOrder
#print axioms live
end DriverPcDispatch.Controls
