import ConstructorOrder
import LinkReferenceOrder

/-! The proved order of constructors in the terms of the reference. If `Order.first` puts one constructor before
another, `Below` does so too. So a list that `ConstructorSort.sort_exact` sorted has them in that order. -/
open LinkObjects LinkReference
namespace ArrayRows
open ConstructorOrder

/-- The last priority has the number 65536 in the reference. -/
def number (p : Part) : Nat := LinkArrays.order p.name % 65537

/-- What the sort compares. `spot` is the file and the section of the input. -/
def entry (spot : Part → Nat × Nat) (p : Part) : Entry :=
  ⟨if number p = 65536 then none else some (number p),p.name,spot p⟩

theorem rank_entry (spot : Part → Nat × Nat) (p : Part) : rank (entry spot p) = number p := by
  unfold rank entry
  by_cases h : number p = 65536 <;> simp [h]

theorem suffix_small {xs : List Nat} {n : Nat} (h : LinkArrays.suffix xs = some n) : n ≤ 65535 := by
  unfold LinkArrays.suffix at h
  simp only [guard] at h
  split at h
  · dsimp only [Option.bind_eq_bind] at h
    split at h
    · rename_i le
      cases h
      exact le
    · cases h
  · cases h

theorem classify_small {n : List Nat} {k : LinkArrays.Family} {x : Nat} (h : LinkArrays.classify n = some (k,x)) : x < 65537 := by
  unfold LinkArrays.classify at h
  have one (h : LinkArrays.modern n = some (k,x)) : x < 65537 := by
    unfold LinkArrays.modern at h
    simp only [guard] at h
    split at h
    · obtain ⟨f,_,h⟩ := List.exists_of_findSome?_eq_some h
      split at h
      · cases h; decide
      · split at h
        · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
          cases h
          have := suffix_small hy
          omega
        · cases h
    · cases h
  have two (h : LinkArrays.legacy n = some (k,x)) : x < 65537 := by
    unfold LinkArrays.legacy at h
    simp only [guard] at h
    split at h
    · obtain ⟨⟨f,base⟩,_,h⟩ := List.exists_of_findSome?_eq_some h
      dsimp only at h
      split at h
      · cases h; decide
      · split at h
        · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
          cases h
          omega
        · cases h
    · cases h
  cases hm : LinkArrays.modern n with
  | none => rw [hm] at h; exact two h
  | some y => rw [hm] at h; cases h; exact one hm

/-- Two constructors of one array compare by their numbers. -/
theorem order_number {p q : Part} (some_ : (LinkArrays.family p.name).isSome) (same : LinkArrays.family q.name = LinkArrays.family p.name) :
    (LinkArrays.order p.name < LinkArrays.order q.name ↔ number p < number q) ∧
      (LinkArrays.order p.name = LinkArrays.order q.name ↔ number p = number q) := by
  unfold LinkArrays.family at some_ same
  cases hp : LinkArrays.classify p.name with
  | none => simp [hp] at some_
  | some x =>
    cases hq : LinkArrays.classify q.name with
    | none => simp [hp,hq] at same
    | some y =>
      obtain ⟨k,n⟩ := x
      obtain ⟨l,m⟩ := y
      have : l = k := by simpa [hp,hq] using same
      subst this
      have hn := classify_small hp
      have hm := classify_small hq
      simp only [number,LinkArrays.order,hp,hq]
      rw [show (l.rank * 65537 + n) % 65537 = n by omega,show (l.rank * 65537 + m) % 65537 = m by omega]
      exact ⟨Nat.add_lt_add_iff_left,Nat.add_left_cancel_iff⟩

theorem first_below {named : List Nat} {spot : Part → Nat × Nat} {p q : Part} (some_ : (LinkArrays.family p.name).isSome)
    (same : LinkArrays.family q.name = LinkArrays.family p.name)
    (spots : Order.before named p q → earlier (spot p) (spot q)) (h : Order.first named p q) : Below (entry spot p) (entry spot q) := by
  obtain ⟨lt,eq⟩ := order_number some_ same
  unfold Below
  rw [rank_entry,rank_entry]
  rcases h with h | ⟨h,before_,name⟩
  · exact .inl (lt.mp h)
  · refine .inr ⟨eq.mp h,.inr ⟨?_,spots before_⟩⟩
    rcases name with name | last
    · exact .inr name
    · exact .inl (by simp [entry,show number p = 65536 from last])

/-- **A sorted array has its constructors in the order of the reference.** -/
theorem sorted_index {named : List Nat} {spot : Part → Nat × Nat} {xs : List Part}
    (sorted : (xs.map (entry spot)).Pairwise fun x y => ¬Below y x) {p q : Part} (mp : p ∈ xs) (mq : q ∈ xs)
    (some_ : (LinkArrays.family p.name).isSome) (same : LinkArrays.family q.name = LinkArrays.family p.name)
    (spots : Order.before named p q → earlier (spot p) (spot q)) (h : Order.first named p q) :
    ∃ i j : Nat, i < j ∧ xs[i]? = some p ∧ xs[j]? = some q := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mp
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem mq
  refine ⟨i,j,?_,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj⟩
  refine sorted_first sorted (by simpa using hi) (by simpa using hj) ?_
  simpa only [List.getElem_map] using first_below some_ same spots h

#print axioms sorted_index
end ArrayRows
