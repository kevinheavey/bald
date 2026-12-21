import BindPlan

/-! A mutable iterator returns a function for each outstanding borrow.
The composed function restores earlier writes while leaving the whole
unvisited tail available for the next step. -/
open Aeneas Aeneas.Std Result element
namespace Wasm.Bind

abbrev Iter := core.slice.iter.IterMut Reference
abbrev Back := Iter → Iter
abbrev Replace := Iter → Option Reference → Iter

def Prefix (back : Back) (i : Nat) (saved : List Reference) : Prop :=
  ∀ t : Iter, i ≤ t.slice.val.length →
    (back t).slice.val = saved ++ t.slice.val.drop i

def replaceAt (i : Nat) : Replace :=
  fun it value => match value with
    | none => it
    | some x => {it with slice := it.slice.setAtNat i x}

private theorem dropSet (xs : List Reference) (i : Nat) (x : Reference) (valid : i < xs.length) :
    (xs.set i x).drop i = x :: xs.drop (i+1) := by
  induction i generalizing xs with
  | zero => cases xs <;> simp_all
  | succ i ih =>
    cases xs with
    | nil => simp at valid
    | cons a xs => simpa using ih xs (by simpa using valid)

theorem extend {back : Back} {i : Nat} {saved : List Reference}
    (prev : Prefix back i saved) (x : Reference) :
    Prefix (fun t => back (replaceAt i t (some x))) (i+1) (saved ++ [x]) := by
  intro t fit
  rw [prev _ (by simpa [replaceAt,Slice.setAtNat] using Nat.le_of_succ_le fit)]
  simp [replaceAt,Slice.setAtNat,dropSet _ i x fit]

theorem consume (s : Slice Reference) (i : Nat) {x : Reference} {xs : List Reference}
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

theorem advance {T : Type} (s : Slice T) (i : Nat) {x : T} {xs : List T}
    (rest : s.val.drop i = x :: xs) :
    core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ = ok (some x,⟨s,i+1⟩) ∧
      s.val.drop (i+1) = xs := by
  have present : s.val[i]? = some x := by rw [← List.head?_drop,rest]; rfl
  obtain ⟨valid,rfl⟩ := List.getElem?_eq_some_iff.mp present
  constructor
  · simp [core.slice.iter.IteratorSliceIter.next,valid]
    rfl
  · rw [← List.drop_drop,rest]; rfl

#print axioms extend
#print axioms consume
#print axioms advance
end Wasm.Bind
