/-! The members of a list in the order of their first use. Each table of slots has this order, and dropping some repeats earlier does not change it. -/
namespace FirstUses
variable {α β : Type} [DecidableEq α]

/-- The members that are not in `seen`, each at its first use. -/
def fresh (seen : List α) : List α → List α
  | [] => []
  | x::l => if x ∈ seen then fresh seen l else x :: fresh (x::seen) l

theorem fresh_cons (x : α) (l seen : List α) : fresh seen (x::l) = if x ∈ seen then fresh seen l else x :: fresh (x::seen) l := by
  simp only [fresh]

/-- The members in the order of their first use. -/
def firsts (l : List α) : List α := fresh [] l

theorem mem_fresh {x : α} : ∀ {l seen : List α}, x ∈ fresh seen l ↔ x ∈ l ∧ x ∉ seen
  | [], _ => by simp [fresh]
  | y::l, seen => by
    rw [fresh_cons]
    split <;> rename_i h
    · rw [mem_fresh]
      constructor
      · exact fun ⟨a,b⟩ => ⟨List.mem_cons_of_mem _ a,b⟩
      · rintro ⟨a,b⟩
        rcases List.mem_cons.1 a with rfl | a
        · exact absurd h b
        · exact ⟨a,b⟩
    · rw [List.mem_cons,mem_fresh]
      constructor
      · rintro (rfl | ⟨a,b⟩)
        · exact ⟨List.mem_cons_self,h⟩
        · exact ⟨List.mem_cons_of_mem _ a,fun c => b (List.mem_cons_of_mem _ c)⟩
      · rintro ⟨a,b⟩
        by_cases e : x = y
        · exact Or.inl e
        · refine Or.inr ⟨(List.mem_cons.1 a).resolve_left e,fun c => ?_⟩
          exact (List.mem_cons.1 c).elim e b

theorem mem_firsts {x : α} {l : List α} : x ∈ firsts l ↔ x ∈ l := by simp [firsts,mem_fresh]

theorem nodup_fresh : ∀ (l seen : List α), (fresh seen l).Nodup
  | [], _ => List.nodup_nil
  | y::l, seen => by
    rw [fresh_cons]
    split
    · exact nodup_fresh l seen
    · exact List.nodup_cons.2 ⟨fun h => (mem_fresh.1 h).2 List.mem_cons_self,nodup_fresh l _⟩

theorem nodup_firsts (l : List α) : (firsts l).Nodup := nodup_fresh l []

/-- Only the members of `seen` count. -/
theorem fresh_congr : ∀ (l : List α) {s t : List α}, (∀ x, x ∈ s ↔ x ∈ t) → fresh s l = fresh t l
  | [], _, _, _ => rfl
  | y::l, s, t, h => by
    rw [fresh_cons,fresh_cons,fresh_congr l h,fresh_congr l (s := y::s) (t := y::t) fun x => by simp [h x]]
    simp only [h y]

theorem fresh_append : ∀ (a b seen : List α), fresh seen (a++b) = fresh seen a ++ fresh (a++seen) b
  | [], _, _ => rfl
  | y::a, b, seen => by
    rw [List.cons_append,fresh_cons,fresh_cons]
    split <;> rename_i h
    · rw [fresh_append a b seen]
      congr 1
      exact fresh_congr b fun x => by
        simp only [List.cons_append,List.mem_cons,List.mem_append]
        exact ⟨Or.inr,fun e => e.elim (fun e => Or.inr (e ▸ h)) id⟩
    · rw [fresh_append a b (y::seen),List.cons_append]
      congr 2
      exact fresh_congr b fun x => by
        simp only [List.cons_append,List.mem_cons,List.mem_append]
        constructor
        · rintro (a | b | c)
          · exact Or.inr (Or.inl a)
          · exact Or.inl b
          · exact Or.inr (Or.inr c)
        · rintro (a | b | c)
          · exact Or.inr (Or.inl a)
          · exact Or.inl b
          · exact Or.inr (Or.inr c)

theorem firsts_append (a b : List α) : firsts (a++b) = firsts a ++ fresh a b := by
  simp [firsts,fresh_append]

/-- One more use adds its member at the end, or nothing. -/
theorem firsts_push (l : List α) (x : α) : firsts (l++[x]) = if x ∈ l then firsts l else firsts l ++ [x] := by
  rw [firsts_append]
  rw [fresh_cons]
  split <;> simp [fresh]

/-- Nothing changes if there are no repeats. -/
theorem fresh_self : ∀ {l seen : List α}, l.Nodup → (∀ x ∈ l, x ∉ seen) → fresh seen l = l
  | [], _, _, _ => rfl
  | y::l, seen, once, new => by
    have ⟨a,b⟩ := List.nodup_cons.1 once
    rw [fresh_cons,ite_eq_right (new y List.mem_cons_self),fresh_self b]
    intro x h c
    rcases List.mem_cons.1 c with rfl | c
    · exact a h
    · exact new x (List.mem_cons_of_mem _ h) c

theorem firsts_self {l : List α} (once : l.Nodup) : firsts l = l := fresh_self once (by simp)

/-- Two lists have the same members in the same order of first use. -/
def Same (a b : List α) : Prop := firsts a = firsts b

theorem Same.mem {a b : List α} (h : Same a b) (x : α) : x ∈ a ↔ x ∈ b := by
  rw [← mem_firsts,h,mem_firsts]

theorem Same.refl (a : List α) : Same a a := rfl

theorem Same.symm {a b : List α} (h : Same a b) : Same b a := Eq.symm h

theorem Same.trans {a b c : List α} (h : Same a b) (k : Same b c) : Same a c := Eq.trans h k

theorem same_firsts (l : List α) : Same (firsts l) l := firsts_self (nodup_firsts l)

/-- Leaving out members that were seen before gives the same. -/
theorem fresh_minus : ∀ (l : List α) {s t : List α}, (∀ x ∈ s, x ∈ t) → fresh t (fresh s l) = fresh t l
  | [], _, _, _ => rfl
  | y::l, s, t, h => by
    rw [fresh_cons y l s,fresh_cons y l t]
    split <;> rename_i old
    · rw [fresh_minus l h,ite_eq_left (h y old)]
    · rw [fresh_cons]
      split <;> rename_i out
      · refine fresh_minus l fun x k => ?_
        rcases List.mem_cons.1 k with rfl | k
        · exact out
        · exact h x k
      · congr 1
        refine fresh_minus l fun x k => ?_
        rcases List.mem_cons.1 k with rfl | k
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h x k)

theorem Same.fresh {a b : List α} (h : Same a b) (seen : List α) : fresh seen a = fresh seen b := by
  rw [← fresh_minus a (s := []) (t := seen) (by simp),← fresh_minus b (s := []) (t := seen) (by simp)]
  exact congrArg _ h

theorem Same.append {a b c d : List α} (h : Same a b) (k : Same c d) : Same (a++c) (b++d) := by
  show firsts _ = firsts _
  rw [firsts_append,firsts_append,k.fresh a,fresh_congr d h.mem,h]

/-- The lists of several files can drop their own repeats first. -/
theorem Same.flatten : ∀ {a b : List (List α)}, a.length = b.length → (∀ i (h : i < a.length) (k : i < b.length), Same a[i] b[i]) →
    Same a.flatten b.flatten
  | [], [], _, _ => rfl
  | x::a, y::b, size, h => by
    rw [List.flatten_cons,List.flatten_cons]
    refine (h 0 (by simp) (by simp)).append (Same.flatten (by simpa using size) fun i p q => ?_)
    exact h (i+1) (by simpa using p) (by simpa using q)

theorem fresh_absent {y : α} : ∀ {m seen : List α}, y ∉ m → fresh (y::seen) m = fresh seen m
  | [], _, _ => rfl
  | z::m, seen, h => by
    have a : y ≠ z := fun e => h (e ▸ List.mem_cons_self)
    have b : y ∉ m := fun k => h (List.mem_cons_of_mem _ k)
    rw [fresh_cons,fresh_cons,← fresh_absent (seen := z::seen) b,fresh_absent (seen := seen) b,
      fresh_congr m (s := z::y::seen) (t := y::z::seen) fun x => by simp only [List.mem_cons]; exact or_left_comm]
    simp only [List.mem_cons,Ne.symm a,false_or]

/-- Leaving members out by a test can come first or last. -/
theorem fresh_filter (p : α → Bool) : ∀ (l seen : List α), fresh seen (l.filter p) = (fresh seen l).filter p
  | [], _ => rfl
  | y::l, seen => by
    rw [fresh_cons]
    by_cases h : p y
    · rw [List.filter_cons_of_pos h,fresh_cons]
      split
      · exact fresh_filter p l seen
      · rw [List.filter_cons_of_pos h,fresh_filter p l]
    · rw [List.filter_cons_of_neg h]
      split
      · exact fresh_filter p l seen
      · rw [List.filter_cons_of_neg h,← fresh_filter p l]
        exact (fresh_absent fun k => h (List.mem_filter.1 k).2).symm

theorem firsts_filter (p : α → Bool) (l : List α) : firsts (l.filter p) = (firsts l).filter p := fresh_filter p l []

theorem Same.filter {a b : List α} (h : Same a b) (p : α → Bool) : Same (a.filter p) (b.filter p) := by
  show firsts _ = firsts _
  rw [firsts_filter,firsts_filter,h]

/-- Only the first of equal neighbours counts. -/
theorem same_repeat (x : α) (a b : List α) : Same (a++x::x::b) (a++x::b) := by
  refine (Same.refl a).append ?_
  show firsts _ = firsts _
  simp [firsts,fresh]

end FirstUses
