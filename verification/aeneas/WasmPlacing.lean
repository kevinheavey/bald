import WasmPlaceSteps

/-! How data is placed, without Rust: each segment gets a block of its own, or is part of a pool of merged strings, which is placed
when its first segment comes. `Placing` says what the blocks are, and the theorems what follows of them. -/
namespace WasmPlace

/-- What a block of memory is for. -/
inductive Owner (K : Type) where
  | own (k : K)
  | pool (j : Nat)

/-- What is known of segments and pools before anything is placed. -/
structure Rules (K : Type) where
  align : K → Nat
  size : K → Nat
  /-- The pool of a segment, and where the segment starts in it. -/
  pool? : K → Option (Nat × Nat)
  length : Nat → Nat

/-- A block: its owner, address and size. -/
abbrev Row (K : Type) := Owner K × Nat × Nat

def update (base : Nat → Option Nat) (j n : Nat) : Nat → Option Nat := fun i => if i = j then some n else base i

/-- From address `n`, with some pools placed already, the segments `ks` get the addresses `xs`, up to address `e`. -/
inductive Placing {K : Type} (r : Rules K) : Nat → (Nat → Option Nat) → List K → List Nat → Nat → (Nat → Option Nat) → List (Row K) → Prop
  | nil {n base} : Placing r n base [] [] n base []
  | gap {n m base ks xs e base' rows} : n ≤ m → Placing r m base ks xs e base' rows → Placing r n base ks xs e base' rows
  | own {n base k a ks xs e base' rows} : r.pool? k = none → Least n (2^r.align k) a → Placing r (a+r.size k) base ks xs e base' rows →
      Placing r n base (k :: ks) (a :: xs) e base' ((.own k, a, r.size k) :: rows)
  | first {n base k j off ks xs e base' rows} : r.pool? k = some (j, off) → base j = none →
      Placing r (n+r.length j) (update base j n) ks xs e base' rows →
      Placing r n base (k :: ks) ((n+off) :: xs) e base' ((.pool j, n, r.length j) :: rows)
  | again {n base k j off b ks xs e base' rows} : r.pool? k = some (j, off) → base j = some b → Placing r n base ks xs e base' rows →
      Placing r n base (k :: ks) ((b+off) :: xs) e base' rows

namespace Placing
variable {K : Type} {r : Rules K} {n e : Nat} {base base' : Nat → Option Nat} {ks : List K} {xs : List Nat} {rows : List (Row K)}

theorem append {m : Nat} {mid : Nat → Option Nat} {ks' xs' rows'} (h : Placing r n base ks xs m mid rows)
    (g : Placing r m mid ks' xs' e base' rows') : Placing r n base (ks ++ ks') (xs ++ xs') e base' (rows ++ rows') := by
  induction h with
  | nil => exact g
  | gap le _ ih => exact .gap le (ih g)
  | own p a _ ih => exact .own p a (ih g)
  | first p b _ ih => exact .first p b (ih g)
  | again p b _ ih => exact .again p b (ih g)

theorem length (h : Placing r n base ks xs e base' rows) : ks.length = xs.length := by
  induction h with
  | nil => rfl
  | gap _ _ ih => exact ih
  | own _ _ _ ih | first _ _ _ ih | again _ _ _ ih => simp [ih]

/-- Blocks one after another. This is `Blocks` in WasmLinkNumbered, for rows. -/
def Ordered : Nat → List (Row K) → Nat → Prop
  | low, [], high => low ≤ high
  | low, x :: rest, high => low ≤ x.2.1 ∧ Ordered (x.2.1+x.2.2) rest high

theorem Ordered.lower {low low' high : Nat} {rows : List (Row K)} (h : Ordered low rows high) (le : low' ≤ low) : Ordered low' rows high := by
  cases rows with
  | nil => exact Nat.le_trans le h
  | cons x rest => exact ⟨Nat.le_trans le h.1, h.2⟩

/-- **Nothing overlaps.** -/
theorem ordered (h : Placing r n base ks xs e base' rows) : Ordered n rows e := by
  induction h with
  | nil => exact Nat.le_refl _
  | gap le _ ih => exact ih.lower le
  | own _ least _ ih => exact ⟨least.1, ih⟩
  | first _ _ _ ih => exact ⟨Nat.le_refl _, ih⟩
  | again _ _ _ ih => exact ih

/-- A pool stays where it is. -/
theorem keeps (h : Placing r n base ks xs e base' rows) {j b} (at_ : base j = some b) : base' j = some b := by
  induction h with
  | nil => exact at_
  | gap _ _ ih | own _ _ _ ih | again _ _ _ ih => exact ih at_
  | @first _ base _ i _ _ _ _ _ _ _ none _ ih =>
    refine ih ?_
    unfold update
    split
    next eq => subst eq; rw [none] at at_; cases at_
    · exact at_

/-- A block for each pool that was placed here. -/
theorem pools (h : Placing r n base ks xs e base' rows) {j b} (at_ : base' j = some b) (new : base j = none) : (.pool j, b, r.length j) ∈ rows := by
  induction h with
  | nil => rw [new] at at_; cases at_
  | gap _ _ ih | again _ _ _ ih => exact ih at_ new
  | own _ _ _ ih => exact List.mem_cons_of_mem _ (ih at_ new)
  | @first m base _ i _ _ _ _ _ _ _ _ rest ih =>
    by_cases eq : j = i
    · subst eq
      have := rest.keeps (j := j) (b := m) (by simp [update])
      rw [at_] at this
      cases this
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih at_ (by simp [update, eq, new]))

/-- And only one: a block's pool had no place before. -/
theorem fresh (h : Placing r n base ks xs e base' rows) {j b s} (mem : (.pool j, b, s) ∈ rows) : base j = none ∧ base' j = some b ∧ s = r.length j := by
  induction h with
  | nil => cases mem
  | gap _ _ ih | again _ _ _ ih => exact ih mem
  | own _ _ _ ih =>
    rcases List.mem_cons.mp mem with e | mem
    · cases e
    · exact ih mem
  | @first m base _ i _ _ _ _ _ _ _ none rest ih =>
    rcases List.mem_cons.mp mem with e | mem
    · cases e
      exact ⟨none, rest.keeps (by simp [update]), rfl⟩
    · obtain ⟨a, b, c⟩ := ih mem
      refine ⟨?_, b, c⟩
      unfold update at a
      split at a
      · cases a
      · exact a

/-- **Where each segment is**: in a block of its own, aligned, or in the block of its pool. -/
theorem at_ (h : Placing r n base ks xs e base' rows) : ∀ {i : Nat} {k a}, ks[i]? = some k → xs[i]? = some a →
    (r.pool? k = none ∧ a % 2^r.align k = 0 ∧ (.own k, a, r.size k) ∈ rows) ∨
      ∃ j off b, r.pool? k = some (j, off) ∧ base' j = some b ∧ a = b+off := by
  induction h with
  | nil => intro i k a hk; simp at hk
  | gap _ _ ih => exact ih
  | own p least _ ih =>
    intro i k a hk ha
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk ha
      subst hk ha
      exact .inl ⟨p, least.2.1, List.mem_cons_self⟩
    | succ i =>
      rcases ih (by simpa using hk) (by simpa using ha) with ⟨p, al, mem⟩ | pool
      · exact .inl ⟨p, al, List.mem_cons_of_mem _ mem⟩
      · exact .inr pool
  | first p none rest ih =>
    intro i k a hk ha
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk ha
      subst hk ha
      exact .inr ⟨_, _, _, p, rest.keeps (by simp [update]), rfl⟩
    | succ i =>
      rcases ih (by simpa using hk) (by simpa using ha) with ⟨p, al, mem⟩ | pool
      · exact .inl ⟨p, al, List.mem_cons_of_mem _ mem⟩
      · exact .inr pool
  | again p placed rest ih =>
    intro i k a hk ha
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk ha
      subst hk ha
      exact .inr ⟨_, _, _, p, rest.keeps placed, rfl⟩
    | succ i => exact ih (by simpa using hk) (by simpa using ha)

#print axioms ordered
#print axioms pools
#print axioms fresh
#print axioms at_
end Placing
end WasmPlace
