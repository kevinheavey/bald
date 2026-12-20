import WasmCell

/-! The loop builds up a function that writes back visited elements.
Track its action on any sufficiently long suffix, including the one
returned by a later failed allocation. -/
open Aeneas Aeneas.Std Result memory
namespace Wasm.Room

def snapshot (it : Iter) : List Count := it.slice.val.map quantities

def Prefix (back : Back) (i : Nat) (saved : List Count) : Prop :=
  ∀ t : Iter, i ≤ t.slice.val.length →
    snapshot (back t) = saved ++ (t.slice.val.drop i).map quantities

def replaceAt (i : Nat) : Replace :=
  fun it value => match value with
    | none => it
    | some x => {it with slice := it.slice.setAtNat i x}

private theorem dropSet (xs : List Slot) (i : Nat) (x : Slot) (valid : i < xs.length) :
    (xs.set i x).drop i = x :: xs.drop (i+1) := by
  induction i generalizing xs with
  | zero => cases xs <;> simp_all
  | succ i ih =>
    cases xs with
    | nil => simp at valid
    | cons a xs => simpa using ih xs (by simpa using valid)

theorem savedAfter {back : Back} {i : Nat} {saved : List Count}
    (prev : Prefix back i saved) (x : Slot) :
    Prefix (fun t => back (replaceAt i t (some x))) (i+1) (saved ++ [quantities x]) := by
  intro t fit
  rw [prev _ (by simpa [replaceAt,Slice.setAtNat] using Nat.le_of_succ_le fit)]
  simp [replaceAt,Slice.setAtNat,dropSet _ i x fit]

theorem consume (s : Slice Slot) (i : Nat) (x : Slot) (xs : List Slot)
    (rest : s.val.drop i = x :: xs) :
    core.slice.iter.IteratorIterMut.next ⟨s,i⟩ = ok (some x,⟨s,i+1⟩,replaceAt i) ∧
    i + 1 ≤ s.val.length ∧ s.val.drop (i+1) = xs := by
  have range : i < s.val.length := by
    have h := congrArg List.length rest
    simp at h
    omega
  have atIndex : s.val[i]? = some x := by rw [← List.head?_drop,rest]; rfl
  refine ⟨?_,range,?_⟩
  · simp [core.slice.iter.IteratorIterMut.next,range]
    refine ⟨?_,by funext t v; cases v <;> rfl⟩
    change s.val[i] = x
    simpa [range] using atIndex
  · rw [← List.drop_drop,rest]; rfl

end Wasm.Room
