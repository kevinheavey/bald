import TbdReach
import MachoDylibReadCases
import Evaluate

/-! What `reach_ok` says about the small stub of `MachoDylibReadCases`. -/
open Aeneas Aeneas.Std Result TbdReach bald_macho_dylib bald_macho_tbd_policy MachoDylibReadCases RustText
namespace TbdReachExample

def root : Str := (Evaluate.text "r").deref
run_def found : graph.reachable finder root 2#usize () edges ranges pending

/-- The first library, `r`, passes on `b` of the file and `c` outside of it. -/
theorem passed : ∃ next : Nat → List String, next 0 = ["c","r"] ∧ next 1 = ["e"] ∧
    let spec := fun s => if s = "b" then some 0 else if s = "d" then some 1 else none
    Named "r" spec next ["b"] "c" ∧ ∀ x, Named "r" spec next ["b"] x → x ≠ "r" → spec x = none → x = "c" := by
  have e : edges.val = ["c","r","e"] := Slice.from_val _ _
  have r : ranges.val = [⟨0#usize,2#usize⟩,⟨2#usize,3#usize⟩] := Slice.from_val _ _
  have p : pending.val = ["b"] := Slice.from_val _ _
  have got := (reach_ok (spec := fun s => if s = "b" then some 0 else if s = "d" then some 1 else none) (name_ := "r") (by decide +kernel) (fun n s o h k => by
      have t := alloc.string.String.bytes_of_borrow h
      have k : find s = ok o := k
      unfold find at k
      rw [← ParseRun.same k,← t]
      have b : (alloc.string.String.bytes n = [98#u8]) = (n = "b") := propext ⟨fun h => bytes_inj (h.trans (by decide +kernel)),fun h => by rw [h]; decide +kernel⟩
      have d : (alloc.string.String.bytes n = [100#u8]) = (n = "d") := propext ⟨fun h => bytes_inj (h.trans (by decide +kernel)),fun h => by rw [h]; decide +kernel⟩
      simp only [b,d]
      split <;> [rfl; split <;> rfl]) (by
      rw [r]
      intro i j a b n h1 h2 k k1 k2
      rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp at h1 h2 n
      all_goals subst h1 h2
      all_goals simp at k1 k2 ⊢
      all_goals omega) found_run).2.1
  have got : ∀ x, x ∈ found.1.2.val ↔ _ := got
  have x : found.1.2.val = ["c"] := by decide +kernel
  rw [x,e,r,p] at got
  refine ⟨passes ["c","r","e"] [⟨0#usize,2#usize⟩,⟨2#usize,3#usize⟩],by decide +kernel,by decide +kernel,((got "c").mp (by simp)).1,fun x a b c => by simpa using (got x).mpr ⟨a,b,c⟩⟩
#print axioms passed
end TbdReachExample
