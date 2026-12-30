import PeQueue
import Mathlib.Order.Interval.Finset.Nat

/-! A pass over a list of fallbacks that only looks at some of them (`bald_pe_extract_fresh::rounds`). -/
namespace PeRounds
variable {S : Type} (cond : S → Nat × Nat → Bool) (act : S → Nat × Nat → S)

/-- What a pass does with one fallback. -/
def one (s : S) (p : Nat × Nat) : S := if cond s p then act s p else s

/-- The pass over all of them. -/
def pass (s : S) (l : List (Nat × Nat)) : S := l.foldl (one cond act) s

/-- They have a name in common. -/
def Near (p q : Nat × Nat) : Prop := p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2

/-- The pass from `s` sets the fallback at `k`. -/
def fires (s : S) (l : List (Nat × Nat)) (k : Nat) : Prop := ∃ p, l[k]? = some p ∧ cond (pass cond act s (l.take k)) p = true

/-- What a pass can set in this state, one of `last` before it in the list stands near. -/
def Fresh (s : S) (l : List (Nat × Nat)) (last : List Nat) : Prop :=
  ∀ k p, l[k]? = some p → cond s p = true → ∃ j ∈ last, k < j ∧ ∃ q, l[j]? = some q ∧ Near q p

/-- How the condition depends on what is set. -/
structure Local (Ok : S → Prop) : Prop where
  /-- A fallback is set once. -/
  once : ∀ {s p}, Ok s → cond s p = true → cond (act s p) p = false
  /-- And others only change if a fallback near them is set. -/
  kept : ∀ {s p q}, Ok s → cond s q = true → cond (act s q) p = true → cond s p = true ∨ Near q p
  stays : ∀ {s p}, Ok s → cond s p = true → Ok (act s p)

variable {cond act}

theorem pass_take {s : S} {l : List (Nat × Nat)} {k : Nat} {p : Nat × Nat} (at_ : l[k]? = some p) :
    pass cond act s (l.take (k+1)) = one cond act (pass cond act s (l.take k)) p := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp at_
  unfold pass
  rw [List.take_succ_eq_append_getElem lt,List.foldl_append]; rfl

theorem pass_ok {Ok : S → Prop} (h : Local cond act Ok) {s : S} (ok : Ok s) (l : List (Nat × Nat)) : Ok (pass cond act s l) := by
  induction l generalizing s with
  | nil => exact ok
  | cons p l ih =>
    refine ih ?_
    unfold one
    split
    · rename_i yes; exact h.stays ok yes
    · exact ok

/-- What can be set later in a pass could be before, or a fallback near it was set. -/
theorem between {Ok : S → Prop} (h : Local cond act Ok) {s : S} (ok : Ok s) {l : List (Nat × Nat)} {p : Nat × Nat} : ∀ {a b : Nat}, a ≤ b →
    cond (pass cond act s (l.take b)) p = true → cond (pass cond act s (l.take a)) p = true ∨ ∃ j, a ≤ j ∧ j < b ∧ fires cond act s l j ∧ ∃ q, l[j]? = some q ∧ Near q p := by
  intro a b le
  induction b, le using Nat.le_induction with
  | base => exact .inl
  | succ b le ih =>
    intro on
    cases at_ : l[b]? with
    | none =>
      have : l.take (b+1) = l.take b := by
        have := List.getElem?_eq_none_iff.mp at_
        rw [List.take_of_length_le (by omega),List.take_of_length_le this]
      rw [this] at on
      rcases ih on with x | ⟨j,c,d,e⟩
      · exact .inl x
      · exact .inr ⟨j,c,by omega,e⟩
    | some q =>
      rw [pass_take at_] at on
      unfold one at on
      split at on
      · rename_i yes
        rcases h.kept (pass_ok h ok _) yes on with x | near
        · rcases ih x with x | ⟨j,c,d,e⟩
          · exact .inl x
          · exact .inr ⟨j,c,by omega,e⟩
        · exact .inr ⟨b,le,Nat.lt_succ_self _,⟨q,at_,yes⟩,q,at_,near⟩
      · rcases ih on with x | ⟨j,c,d,e⟩
        · exact .inl x
        · exact .inr ⟨j,c,by omega,e⟩

/-- A pass only sets what is near something that was set last time after it, or this time before it. -/
theorem fires_near {Ok : S → Prop} (h : Local cond act Ok) {s : S} (ok : Ok s) {l : List (Nat × Nat)} {last : List Nat} (fresh : Fresh cond s l last) {k : Nat}
    (on : fires cond act s l k) : (∃ j ∈ last, k < j ∧ ∃ p q, l[k]? = some p ∧ l[j]? = some q ∧ Near q p) ∨
      ∃ j < k, fires cond act s l j ∧ ∃ p q, l[k]? = some p ∧ l[j]? = some q ∧ Near q p := by
  obtain ⟨p,at_,on⟩ := on
  rcases between h ok (Nat.zero_le k) on with x | ⟨j,_,lt,f,q,qa,near⟩
  · obtain ⟨j,m,lt,q,qa,near⟩ := fresh k p at_ (by simpa [pass] using x)
    exact .inl ⟨j,m,lt,p,q,at_,qa,near⟩
  · exact .inr ⟨j,lt,f,p,q,at_,qa,near⟩

/-- After a pass the same holds of those that it set. -/
theorem fresh_after {Ok : S → Prop} (h : Local cond act Ok) {s : S} (ok : Ok s) {l : List (Nat × Nat)} {set : List Nat} (all : ∀ k, fires cond act s l k → k ∈ set) :
    Fresh cond (pass cond act s l) l set := by
  intro k p at_ on
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  have whole : pass cond act s l = pass cond act s (l.take l.length) := by rw [List.take_length]
  rw [whole] at on
  rcases between h ok (show k+1 ≤ l.length from lt) on with x | ⟨j,le,_,f,q,qa,near⟩
  · -- Not right after its own turn.
    exfalso
    rw [pass_take at_] at x
    unfold one at x
    split at x
    · rename_i yes; rw [h.once (pass_ok h ok _) yes] at x; cases x
    · rename_i no; exact no x
  · exact ⟨j,all j f,by omega,q,qa,near⟩

end PeRounds
