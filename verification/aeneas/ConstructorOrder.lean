/-! The order that Bald gives to the constructors of a link in GNU mode, on
their priorities, names and places in the input. -/
namespace ConstructorOrder

/-- `none` is the default priority, which comes last. The place counts files
first and then sections. -/
structure Entry where
  priority : Option Nat
  name : List Nat
  place : Nat × Nat

def rank (x : Entry) : Nat := x.priority.elim 65536 id

def earlier (a b : Nat × Nat) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

/-- `x` comes before `y`. Names decide only between equal numbers. -/
def Below (x y : Entry) : Prop :=
  rank x < rank y ∨ (rank x = rank y ∧
    ((x.priority ≠ none ∧ x.name < y.name) ∨ ((x.priority = none ∨ x.name = y.name) ∧ earlier x.place y.place)))

theorem earlier.trans {a b c} (h : earlier a b) (k : earlier b c) : earlier a c := by
  unfold earlier at *
  omega

/-- Priorities from names are below the default one. -/
def Small (x : Entry) : Prop := ∀ n, x.priority = some n → n < 65536

private theorem default_of {x y : Entry} (hx : Small x) (hy : Small y) (h : rank x = rank y) :
    x.priority = none ↔ y.priority = none := by
  unfold rank at h
  cases ex : x.priority with
  | none => cases ey : y.priority with
    | none => simp
    | some n => have := hy n ey; simp [ex,ey] at h; omega
  | some m => cases ey : y.priority with
    | none => have := hx m ex; simp [ex,ey] at h; omega
    | some n => simp

theorem Below.trans {x y z : Entry} (hx : Small x) (hy : Small y) (_hz : Small z) (h : Below x y) (k : Below y z) : Below x z := by
  rcases h with h | ⟨e,h⟩
  · rcases k with k | ⟨f,_⟩
    · exact .inl (Nat.lt_trans h k)
    · exact .inl (f ▸ h)
  rcases k with k | ⟨f,k⟩
  · exact .inl (e ▸ k)
  refine .inr ⟨e.trans f,?_⟩
  have same := default_of hx hy e
  rcases h with ⟨px,h⟩ | ⟨h,l⟩
  · rcases k with ⟨_,k⟩ | ⟨k,_⟩
    · exact .inl ⟨px,List.lt_trans h k⟩
    · rcases k with k | k
      · exact absurd (same.mpr k) px
      · exact .inl ⟨px,k ▸ h⟩
  · rcases k with ⟨py,k⟩ | ⟨k,l'⟩
    · rcases h with h | h
      · exact absurd (same.mp h) py
      · exact .inl ⟨fun n => py (same.mp n),h ▸ k⟩
    · refine .inr ⟨?_,l.trans l'⟩
      rcases h with h | h
      · exact .inl h
      · rcases k with k | k
        · exact .inl (same.mpr k)
        · exact .inr (h.trans k)

theorem Below.irrefl (x : Entry) : ¬Below x x := by
  rintro (h | ⟨_,⟨_,h⟩ | ⟨_,h⟩⟩)
  · exact Nat.lt_irrefl _ h
  · exact List.lt_irrefl _ h
  · unfold earlier at h
    omega

/-- Sorting needs this: if neither step goes down, both together do not. -/
theorem Below.away {a b c : Entry} (ha : Small a) (hb : Small b) (hc : Small c) (h : ¬Below b a) (k : ¬Below c b) :
    ¬Below c a := by
  intro l
  have ab : rank a ≤ rank b := Nat.le_of_not_lt fun x => h (.inl x)
  have bc : rank b ≤ rank c := Nat.le_of_not_lt fun x => k (.inl x)
  rcases l with l | ⟨e,l⟩
  · omega
  have e1 : rank b = rank a := by omega
  have e2 : rank c = rank b := by omega
  have d1 := default_of hb ha e1
  have d2 := default_of hc hb e2
  have h' := fun x => h (.inr ⟨e1,x⟩)
  have k' := fun x => k (.inr ⟨e2,x⟩)
  by_cases pa : a.priority = none
  · have pb := d1.mpr pa
    have pc := d2.mpr pb
    have h1 : ¬earlier b.place a.place := fun x => h' (.inr ⟨.inl pb,x⟩)
    have k1 : ¬earlier c.place b.place := fun x => k' (.inr ⟨.inl pc,x⟩)
    rcases l with ⟨no,_⟩ | ⟨_,l⟩
    · exact no pc
    · unfold earlier at *
      omega
  · have pb : b.priority ≠ none := fun x => pa (d1.mp x)
    have pc : c.priority ≠ none := fun x => pb (d2.mp x)
    have ab' : a.name ≤ b.name := List.not_lt.mp fun x => h' (.inl ⟨pb,x⟩)
    have bc' : b.name ≤ c.name := List.not_lt.mp fun x => k' (.inl ⟨pc,x⟩)
    rcases l with ⟨_,l⟩ | ⟨no | same,l⟩
    · exact List.not_lt.mpr (List.le_trans ab' bc') l
    · exact pc no
    · have ba : b.name = a.name := List.le_antisymm (same ▸ bc') ab'
      have h1 : ¬earlier b.place a.place := fun x => h' (.inr ⟨.inr ba,x⟩)
      have k1 : ¬earlier c.place b.place := fun x => k' (.inr ⟨.inr (same.trans ba.symm),x⟩)
      unfold earlier at *
      omega

/-- In a sorted list, a constructor that has to come first does. -/
theorem sorted_first {xs : List Entry} (sorted : xs.Pairwise fun x y => ¬Below y x)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (h : Below xs[i] xs[j]) : i < j := by
  rcases Nat.lt_trichotomy i j with lt | rfl | gt
  · exact lt
  · exact absurd h (Below.irrefl _)
  · exact absurd h (List.pairwise_iff_getElem.mp sorted j i hj hi gt)

#print axioms Below.trans
#print axioms Below.away
#print axioms sorted_first
end ConstructorOrder
