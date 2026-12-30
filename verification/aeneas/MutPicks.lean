import PartialPicks

/-! What a loop leaves in a slice whose elements it may replace. -/
open Aeneas Aeneas.Std Result ControlFlow
open PartialLoop core.slice.iter
namespace MutPicks
variable {T : Type}

private theorem same {α : Type} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

/-- Two ways to go on after the next item are the same if they are for each. -/
theorem forms {α V J K : Type} {m : Result (Option α × J × K)} {f g : Option α × J × K → Result V} (stop : ∀ j k, f (none,j,k) = g (none,j,k))
    (more : ∀ x j k, f (some x,j,k) = g (some x,j,k)) : (m >>= f) = (m >>= g) :=
  congrArg (m >>= ·) (funext fun ⟨o,j,k⟩ => by cases o; exact stop j k; exact more _ j k)

abbrev Back (T : Type) := IterMut T → IterMut T

/-- What stands in the slice once the borrows of the first `i` elements end, if `done` stands for them. -/
def Leaves (back : Back T) (i : Nat) (done : List T) : Prop := ∀ t : IterMut T, i ≤ t.slice.val.length → (back t).slice.val = done++t.slice.val.drop i

/-- **A loop that replaces some of the elements** leaves `f x` for each `x` that passes, and `x` for the others. -/
theorem relabelled {f : T → T} {ask : T → Result Bool} {body : IterMut T × Back T → Result (ControlFlow (IterMut T × Back T) (IterMut T))}
    {s : Slice T} {back : Back T} (start : back = fun x => x) {r : IterMut T} (run : loop body (⟨s,0⟩,back) = ok r)
    (is : ∀ i back, body (i,back) = (IteratorIterMut.next i >>= fun p => match p with
      | (none,j,put) => ok (.done (back (put j none)))
      | (some x,j,put) => ask x >>= fun b => if b then ok (.cont (j,fun t => back (put t (some (f x))))) else ok (.cont (j,fun t => back (put t (some x))))))
    (yes : T → Bool) (tells : ∀ x b, ask x = ok b → yes x = b) : r.slice.val = s.val.map fun x => if yes x then f x else x := by
  refine returns (inv := fun (p : IterMut T × Back T) => p.1.slice = s ∧ p.1.i ≤ s.val.length ∧ Leaves p.2 p.1.i ((s.val.take p.1.i).map fun x => if yes x then f x else x))
    (post := fun (r : IterMut T) => r.slice.val = s.val.map fun x => if yes x then f x else x) ?_
    (x := (⟨s,0⟩,back)) ⟨rfl,Nat.zero_le _,by subst start; intro t _; simp⟩ run
  rintro ⟨⟨s',i⟩,back⟩ r ⟨rfl,le,leaves⟩ h
  rw [is] at h
  dsimp only at le leaves
  unfold IteratorIterMut.next at h
  by_cases lt : i < s'.val.length
  · have more (y : T) : Leaves (fun t => back {t with slice := t.slice.setAtNat i y}) (i+1) ((s'.val.take i).map (fun x => if yes x then f x else x)++[y]) := by
      intro t fit
      show (back _).slice.val = _
      rw [leaves _ (by simpa [Slice.setAtNat] using Nat.le_of_succ_le fit)]
      have : i < t.slice.val.length := fit
      rw [List.append_assoc]
      refine congrArg _ ?_
      have set_ : (t.slice.setAtNat i y).val = t.slice.val.set i y := by simp [Slice.setAtNat]
      show (t.slice.setAtNat i y).val.drop i = _
      rw [set_,List.drop_eq_getElem_cons (by simpa using this)]
      simp [List.drop_set]
    have take_ (x : T) (at_ : s'.val[i]? = some x) : (s'.val.take (i+1)).map (fun x => if yes x then f x else x) =
        (s'.val.take i).map (fun x => if yes x then f x else x)++[if yes x then f x else x] := by
      rw [List.take_add_one,at_]; simp
    have lt' : (⟨s',i⟩ : IterMut T).i < (⟨s',i⟩ : IterMut T).slice.len := lt
    rw [dite_eq_left lt'] at h
    obtain ⟨_,h1,h⟩ := bound h
    cases same h1
    obtain ⟨b,asked,h⟩ := bound h
    have asked := tells _ _ asked
    have step := take_ (s'.val[i]) (List.getElem?_eq_getElem lt)
    have asked : yes s'.val[i] = b := asked
    cases b with
    | true =>
      cases same (show ok (cont _) = ok r from h)
      refine ⟨rfl,lt,?_⟩
      show Leaves _ (i+1) ((s'.val.take (i+1)).map _)
      rw [step,asked]; exact more _
    | false =>
      cases same (show ok (cont _) = ok r from h)
      refine ⟨rfl,lt,?_⟩
      show Leaves _ (i+1) ((s'.val.take (i+1)).map _)
      rw [step,asked]; exact more _
  · have lt' : ¬ (⟨s',i⟩ : IterMut T).i < (⟨s',i⟩ : IterMut T).slice.len := lt
    rw [dite_eq_right lt'] at h
    obtain ⟨_,h1,h⟩ := bound h
    cases same h1
    cases same (show ok (done (back ⟨s',i⟩)) = ok r from h)
    obtain rfl : i = s'.val.length := by omega
    show (back _).slice.val = _
    rw [leaves _ (Nat.le_refl _)]; simp
#print axioms relabelled
end MutPicks
