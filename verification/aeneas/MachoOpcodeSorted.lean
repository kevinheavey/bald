import MachoOpcodeWeak

/-! The names of the weak stream are sorted. dyld needs that, because it
walks the streams of all images at once. -/
open Aeneas Aeneas.Std bald_macho_dyld bald_macho_dyld.bald_macho_opcodes SharedTypes.bald_macho_opcodes MachoOpcodeWeak
namespace MachoOpcodeSorted

abbrev key (x : Text) : List Nat := x.map (·.val)

theorem before_key : ∀ a b : Text, before a b = decide (key a < key b)
  | [], [] => by simp [before]
  | [], _ :: _ => by simp [before]
  | _ :: _, [] => by simp [before]
  | a :: s, b :: t => by
    rw [before]
    split
    · next e => subst e; rw [before_key s t]; simp [key]
    · next e =>
      have : a.val ≠ b.val := fun h => e (UScalar.eq_of_val_eq h)
      simp [key,List.cons_lt_cons_iff,this]

/-- `x` does not come after `y`. -/
def Le (x y : Text) : Prop := before y x = false

theorem Le.iff {x y : Text} : Le x y ↔ key x ≤ key y := by simp [Le,before_key]

theorem Le.trans {x y z : Text} (h : Le x y) (k : Le y z) : Le x z := Le.iff.mpr (le_trans (Le.iff.mp h) (Le.iff.mp k))

theorem le_before {x y : Text} (h : before x y = true) : Le x y := by
  rw [before_key,decide_eq_true_eq] at h
  exact Le.iff.mpr (le_of_lt h)

/-- The names that the steps set, in order. -/
def names : List Step → List Text
  | [] => []
  | .call x _ :: l => x :: names l
  | .pointer _ _ :: l => names l

theorem names_append (l m : List Step) : names (l ++ m) = names l ++ names m := by
  induction l with
  | nil => rfl
  | cons s l ih => cases s <;> simp [names,ih]

theorem names_own (l : List Text) : names (own l) = l := by
  induction l with
  | nil => rfl
  | cons s l ih => simpa [names,own] using ih

theorem naming_ok (x : Text) (last : Option Text) (strong : List Text) :
    (names (naming x last strong).1 = [] ∨ names (naming x last strong).1 = [x]) ∧ (naming x last strong).2.Sublist strong := by
  unfold naming
  split
  · exact ⟨.inl rfl,.refl _⟩
  · split
    · exact ⟨.inr rfl,List.tail_sublist _⟩
    · exact ⟨.inr rfl,.refl _⟩

theorem names_from : ∀ (l : List WeakBind) (last : Option Text) (strong : List Text) (old : Int), ∀ x ∈ names (steps l last strong old),
    x ∈ strong ∨ ∃ b ∈ l, x = b.name.val
  | [], _, strong, _, x, h => .inl (by simpa [steps,names_own] using h)
  | b :: l, last, strong, old, x, h => by
    have ⟨one,sub⟩ := naming_ok b.name.val last (strong.dropWhile (before · b.name.val))
    simp only [steps,names_append,names_own,names,List.mem_append] at h
    rcases h with h | h | h
    · exact .inl ((List.takeWhile_sublist _).mem h)
    · rcases one with one | one <;> rw [one] at h
      · simp at h
      · exact .inr ⟨b,List.mem_cons_self ..,by simpa using h⟩
    · rcases names_from l _ _ _ x h with h | ⟨c,m,e⟩
      · exact .inl ((List.dropWhile_sublist _).mem (sub.mem h))
      · exact .inr ⟨c,List.mem_cons_of_mem _ m,e⟩

/-- Merging two sorted lists of names gives a sorted one. -/
theorem steps_sorted : ∀ (l : List WeakBind) (last : Option Text) (strong : List Text) (old : Int),
    l.Pairwise (fun a b => Le a.name.val b.name.val) → strong.Pairwise Le → (names (steps l last strong old)).Pairwise Le
  | [], _, strong, _, _, h => by simpa [steps,names_own] using h
  | b :: l, last, strong, old, h, k => by
    have ⟨one,sub⟩ := naming_ok b.name.val last (strong.dropWhile (before · b.name.val))
    have ⟨least,h⟩ := List.pairwise_cons.mp h
    have later : (strong.dropWhile (before · b.name.val)).Pairwise Le := k.sublist (List.dropWhile_sublist _)
    have up : ∀ x ∈ strong.dropWhile (before · b.name.val), Le b.name.val x := by
      cases e : strong.dropWhile (before · b.name.val) with
      | nil => simp
      | cons y t =>
        have first := List.head?_dropWhile_not (before · b.name.val) strong
        rw [e] at first later
        have first : Le b.name.val y := by simpa [Le] using first
        intro x m
        rcases List.mem_cons.mp m with rfl | m
        · exact first
        · exact first.trans ((List.pairwise_cons.mp later).1 x m)
    have rest : ∀ x ∈ names (steps l (some b.name.val) (naming b.name.val last (strong.dropWhile (before · b.name.val))).2 b.addend.val),
        Le b.name.val x := by
      intro x m
      rcases names_from _ _ _ _ x m with m | ⟨c,k,rfl⟩
      · exact up x (sub.mem m)
      · exact least c k
    have go := steps_sorted l (some b.name.val) _ b.addend.val h (later.sublist sub)
    have low : ∀ x ∈ strong.takeWhile (before · b.name.val), Le x b.name.val := fun x m => le_before (by
      simpa using List.all_eq_true.mp (List.all_takeWhile (p := (before · b.name.val)) (l := strong)) x m)
    simp only [steps,names_append,names_own,names]
    refine List.pairwise_append.mpr ⟨k.sublist (List.takeWhile_sublist _),?_,?_⟩
    · rcases one with one | one <;> rw [one]
      · exact go
      · exact List.pairwise_cons.mpr ⟨rest,go⟩
    · intro x m y n
      rcases List.mem_append.mp n with n | n
      · rcases one with one | one <;> rw [one] at n
        · simp at n
        · obtain rfl : y = _ := by simpa using n
          exact low x m
      · exact (low x m).trans (rest y n)

#print axioms steps_sorted

end MachoOpcodeSorted
