import Mathlib.Data.List.Induction

/-! The members that define one name, in the order of the inputs, and the first of each archive. `st i` is the first
member of the archive of input `i`. -/
namespace NameHeads

variable (st : Nat → Nat)

/-- Add a member. It leads its archive unless the archive has a leader already. -/
def add (hs : List Nat) (m : Nat) : List Nat := if hs.getLast?.any (st · = st m) then hs else hs ++ [m]

/-- The first member of each archive. -/
def heads (ms : List Nat) : List Nat := ms.foldl (add st) []

theorem heads_snoc (ms : List Nat) (m : Nat) : heads st (ms ++ [m]) = add st (heads st ms) m := by simp [heads]

/-- The members of an archive have numbers in a row, and its start is its first. -/
structure Rowed : Prop where
  le : ∀ i, st i ≤ i
  row : ∀ i n, st i ≤ n → n ≤ i → st n = st i

variable {st}

theorem Rowed.up (r : Rowed st) {i j : Nat} (le : i ≤ j) : st i ≤ st j := by
  rcases Nat.lt_or_ge i (st j) with h | h
  · exact Nat.le_trans (r.le i) (Nat.le_of_lt h)
  · exact Nat.le_of_eq (r.row j i h le)

/-- Another archive than that of a member before. -/
theorem Rowed.before (r : Rowed st) {i j : Nat} (le : i ≤ j) : i < st j ↔ st i ≠ st j := by
  constructor
  · intro lt e
    have := r.le i
    have := r.up le
    have h := r.row j (st j) (Nat.le_refl _) (r.le j)
    -- The start of `j` is in its own archive, and `i` is before it.
    have := r.row j i
    omega
  · intro ne
    rcases Nat.lt_or_ge i (st j) with h | h
    · exact h
    · exact (ne (r.row j i h le)).elim

/-- What the leaders are, and that the last one is of the last member's archive. -/
structure Leads (st : Nat → Nat) (ms hs : List Nat) : Prop where
  mem : ∀ i, i ∈ hs ↔ i ∈ ms ∧ ∀ j ∈ ms, j < i → st j ≠ st i
  last : ∀ l, ms.getLast? = some l → ∃ h, hs.getLast? = some h ∧ st h = st l
  sorted : hs.Pairwise (· < ·)

theorem heads_exact (r : Rowed st) (ms : List Nat) (sorted : ms.Pairwise (· ≤ ·)) : Leads st ms (heads st ms) := by
  induction ms using List.reverseRecOn with
  | nil => exact ⟨by simp [heads], by simp, by simp [heads]⟩
  | append_singleton ms m ih =>
    rw [List.pairwise_append] at sorted
    obtain ⟨before, -, below⟩ := sorted
    have le : ∀ i ∈ ms, i ≤ m := fun i h => below i h m (by simp)
    have old := ih before
    rw [heads_snoc, add]
    rcases List.eq_nil_or_concat ms with rfl | ⟨front, l, e⟩
    · refine ⟨?_, ?_, ?_⟩ <;> simp [heads]
    · rw [List.concat_eq_append] at e
      subst e
      obtain ⟨h, last, same⟩ := old.last l (by simp)
      have hin : h ∈ front ++ [l] := ((old.mem h).mp (List.mem_of_getLast? last)).1
      by_cases e : st h = st m
      · rw [ite_eq_left (by simp [last, e])]
        refine ⟨fun i => ?_, fun k hk => ⟨h, last, ?_⟩, old.sorted⟩
        · rw [old.mem]
          constructor
          · rintro ⟨a, b⟩
            refine ⟨List.mem_append_left _ a, fun j hj lt => ?_⟩
            rcases List.mem_append.mp hj with hj | hj
            · exact b j hj lt
            · have := le i a; simp at hj; omega
          · rintro ⟨a, b⟩
            refine ⟨?_, fun j hj => b j (List.mem_append_left _ hj)⟩
            rcases List.mem_append.mp a with a | a
            · exact a
            · simp only [List.mem_singleton] at a
              subst a
              rcases Nat.lt_or_ge h i with lt | ge
              · exact (b h (List.mem_append_left _ hin) lt e).elim
              · exact (Nat.le_antisymm ge (le h hin)) ▸ hin
        · simp at hk; exact hk ▸ e
      · rw [ite_eq_right (by simp [last, e])]
        have other : ∀ j ∈ front ++ [l], st j ≠ st m := fun j hj e2 => by
          have : j ≤ l := by
            rcases List.mem_append.mp hj with h | h
            · exact (List.pairwise_append.mp before).2.2 j h l (by simp)
            · simp at h; omega
          have := r.up this
          have := r.up (le l (by simp))
          omega
        have fresh : ∀ j ∈ front ++ [l], j < m := fun j hj =>
          Nat.lt_of_le_of_ne (le j hj) fun e2 => other j hj (e2 ▸ rfl)
        refine ⟨fun i => ?_, fun k hk => ⟨m, by simp, ?_⟩, ?_⟩
        · rw [List.mem_append, old.mem, List.mem_singleton]
          constructor
          · rintro (⟨a, b⟩ | rfl)
            · refine ⟨List.mem_append_left _ a, fun j hj lt => ?_⟩
              rcases List.mem_append.mp hj with hj | hj
              · exact b j hj lt
              · have := le i a; simp at hj; omega
            · refine ⟨by simp, fun j hj lt => ?_⟩
              rcases List.mem_append.mp hj with hj | hj
              · exact other j hj
              · simp at hj; omega
          · rintro ⟨a, b⟩
            rcases List.mem_append.mp a with a | a
            · exact .inl ⟨a, fun j hj => b j (List.mem_append_left _ hj)⟩
            · exact .inr (by simpa using a)
        · simp at hk; rw [hk]
        · rw [List.pairwise_append]
          exact ⟨old.sorted, by simp, fun a ha b hb => by
            simp at hb; exact hb ▸ fresh a ((old.mem a).mp ha).1⟩

theorem Leads.apart (r : Rowed st) {ms hs : List Nat} {h m : Nat} (l : Leads st ms hs) (sorted : ms.Pairwise (· ≤ ·)) (le : ∀ i ∈ ms, i ≤ m)
    (last : hs.getLast? = some h) (ne : st h ≠ st m) : ∀ j ∈ ms, st j ≠ st m := by
  intro j hj e
  rcases List.eq_nil_or_concat ms with rfl | ⟨front, k, rfl⟩
  · cases hj
  · rw [List.concat_eq_append] at *
    obtain ⟨x, hx, same⟩ := l.last k (by simp)
    cases last.symm.trans hx
    have : j ≤ k := by
      rcases List.mem_append.mp hj with h | h
      · exact (List.pairwise_append.mp sorted).2.2 j h k (by simp)
      · simp at h; omega
    have := r.up this
    have := r.up (le k (by simp))
    omega

theorem Leads.distinct {ms hs : List Nat} (l : Leads st ms hs) {i j : Nat} (hi : i ∈ hs) (hj : j ∈ hs) (same : st i = st j) : i = j := by
  rcases Nat.lt_trichotomy i j with lt | e | lt
  · exact (((l.mem j).mp hj).2 i ((l.mem i).mp hi).1 lt same).elim
  · exact e
  · exact (((l.mem i).mp hi).2 j ((l.mem j).mp hj).1 lt same.symm).elim

/-- Two members of one archive have the name. -/
def Twin (st : Nat → Nat) (ms : List Nat) : Prop := ∃ a ∈ ms, ∃ b ∈ ms, a ≠ b ∧ st a = st b

/-- A member makes a pair when the leader of its archive is another member. -/
theorem twin_snoc (r : Rowed st) {ms : List Nat} {m : Nat} (sorted : (ms ++ [m]).Pairwise (· ≤ ·)) :
    Twin st (ms ++ [m]) ↔ Twin st ms ∨ ∃ h, (heads st ms).getLast? = some h ∧ st h = st m ∧ h ≠ m := by
  obtain ⟨before, -, below⟩ := List.pairwise_append.mp sorted
  have le : ∀ i ∈ ms, i ≤ m := fun i h => below i h m (by simp)
  have l := heads_exact r ms before
  have pair : (∃ x ∈ ms, st x = st m ∧ x ≠ m) → ∃ h, (heads st ms).getLast? = some h ∧ st h = st m ∧ h ≠ m := by
    rintro ⟨x, hx, e, ne⟩
    have some_ : ms ≠ [] := by rintro rfl; cases hx
    obtain ⟨h, last, -⟩ := l.last _ (List.getLast?_eq_some_getLast some_)
    have eh : st h = st m := Decidable.byContradiction fun n => l.apart r before le last n x hx e
    refine ⟨h, last, eh, fun c => ?_⟩
    have := ((l.mem h).mp (List.mem_of_getLast? last)).2 x hx (by have := le x hx; omega)
    exact this (e.trans eh.symm)
  constructor
  · rintro ⟨a, ha, b, hb, ne, e⟩
    rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
    · exact .inl ⟨a, ha, b, hb, ne, e⟩
    · simp only [List.mem_singleton] at hb
      exact .inr (pair ⟨a, ha, hb ▸ e, hb ▸ ne⟩)
    · simp only [List.mem_singleton] at ha
      exact .inr (pair ⟨b, hb, ha ▸ e.symm, ha ▸ ne.symm⟩)
    · simp only [List.mem_singleton] at ha hb; exact (ne (ha.trans hb.symm)).elim
  · rintro (⟨a, ha, b, hb, ne, e⟩ | ⟨h, last, e, ne⟩)
    · exact ⟨a, List.mem_append_left _ ha, b, List.mem_append_left _ hb, ne, e⟩
    · exact ⟨h, List.mem_append_left _ ((l.mem h).mp (List.mem_of_getLast? last)).1, m, by simp, ne, e⟩

/-! The rows: each leader with the first member of its archive whose definition is real. -/

abbrev Row := Nat × Option Nat

def real (d : Nat × Bool) : Option Nat := if d.2 then some d.1 else none

def push (st : Nat → Nat) (ps : List Row) (d : Nat × Bool) : List Row :=
  match ps.getLast? with
  | some p => if st p.1 = st d.1 then ps.dropLast ++ [(p.1, p.2.or (real d))] else ps ++ [(d.1, real d)]
  | none => [(d.1, real d)]

def rows (st : Nat → Nat) (ds : List (Nat × Bool)) : List Row := ds.foldl (push st) []

theorem rows_snoc (ds : List (Nat × Bool)) (d : Nat × Bool) : rows st (ds ++ [d]) = push st (rows st ds) d := by simp [rows]

theorem rows_heads (ds : List (Nat × Bool)) : (rows st ds).map (·.1) = heads st (ds.map (·.1)) := by
  induction ds using List.reverseRecOn with
  | nil => rfl
  | append_singleton ds d ih =>
    rw [rows_snoc, List.map_append, List.map_singleton, heads_snoc, ← ih]
    rcases List.eq_nil_or_concat (rows st ds) with e | ⟨front, p, e⟩
    · simp [e, push, add]
    · rw [e, List.concat_eq_append]
      by_cases same : st p.1 = st d.1 <;> simp [push, add, same]

/-- The first member of an archive whose definition is real. -/
def strong (st : Nat → Nat) (ds : List (Nat × Bool)) (a : Nat) : Option Nat := (ds.find? fun d => d.2 && decide (st d.1 = a)).map (·.1)

theorem strong_snoc (ds : List (Nat × Bool)) (d : Nat × Bool) (a : Nat) :
    strong st (ds ++ [d]) a = (strong st ds a).or (if st d.1 = a then real d else none) := by
  unfold strong real
  rw [List.find?_append]
  cases ds.find? (fun d => d.2 && decide (st d.1 = a)) with
  | some x => simp
  | none =>
    by_cases h : st d.1 = a <;> cases k : d.2 <;> simp [h, k]

theorem strong_none {ds : List (Nat × Bool)} {a : Nat} (h : ∀ d ∈ ds, st d.1 ≠ a) : strong st ds a = none := by
  unfold strong
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro d hd
  simp [h d hd]

theorem rows_strong (r : Rowed st) (ds : List (Nat × Bool)) (sorted : (ds.map (·.1)).Pairwise (· ≤ ·)) :
    ∀ p ∈ rows st ds, p.2 = strong st ds (st p.1) := by
  induction ds using List.reverseRecOn with
  | nil => intro p hp; cases hp
  | append_singleton ds d ih =>
    rw [List.map_append, List.map_singleton] at sorted
    obtain ⟨before, -, below⟩ := List.pairwise_append.mp sorted
    have le : ∀ i ∈ ds.map (·.1), i ≤ d.1 := fun i h => below i h _ (by simp)
    have old := ih before
    have l := heads_exact r _ before
    rw [← rows_heads] at l
    rw [rows_snoc]
    rcases List.eq_nil_or_concat (rows st ds) with e | ⟨front, q, e⟩
    · have none_ : ds = [] := by
        rcases List.eq_nil_or_concat ds with h | ⟨a, b, rfl⟩
        · exact h
        · obtain ⟨h, last, -⟩ := l.last b.1 (by simp)
          rw [e] at last; cases last
      subst none_
      intro p hp
      simp only [push, rows, List.foldl_nil, List.getLast?_nil, List.mem_singleton] at hp
      subst hp
      rw [strong_snoc]; simp [strong]
    · rw [List.concat_eq_append] at e
      rw [e] at old l ⊢
      intro p hp
      by_cases same : st q.1 = st d.1
      · simp only [push, List.getLast?_append, List.getLast?_singleton, Option.some_or, same, ite_true, List.dropLast_concat,
          List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · have ne : st d.1 ≠ st p.1 := fun c => by
            have eq := l.distinct (i := p.1) (j := q.1) (by simp; exact .inl ⟨_, hp⟩) (by simp) (c.symm.trans same.symm)
            have := l.sorted
            rw [List.map_append, List.pairwise_append] at this
            have := this.2.2 p.1 (List.mem_map_of_mem hp) q.1 (by simp)
            omega
          rw [strong_snoc, old p (by simp [hp])]
          simp [ne]
        · rw [strong_snoc, old q (by simp)]
          simp [same]
      · simp only [push, List.getLast?_append, List.getLast?_singleton, Option.some_or, same, ite_false,
          List.mem_append, List.mem_singleton] at hp
        have apart := l.apart r before le (h := q.1) (by simp) same
        rcases hp with hp | rfl
        · have inside : p.1 ∈ ds.map (·.1) := ((l.mem p.1).mp (List.mem_map_of_mem (by simpa using hp))).1
          rw [strong_snoc, old p (by simpa using hp)]
          simp [(apart _ inside).symm]
        · rw [strong_snoc, strong_none (fun x hx => apart _ (List.mem_map_of_mem hx))]
          simp

#print axioms heads_exact
#print axioms twin_snoc
#print axioms rows_strong
end NameHeads
