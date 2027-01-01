/-! Ordered identical code folding in `bald-icf-partition`. This is a
reference argument about the comparisons and the choice of leaders.
The initial classes already account for static information. A static
relocation has a slot but no candidate. -/
namespace IcfRefinement

abbrev Classes := Nat → Nat
abbrev Targets := Nat → List (Option Nat)

def signature (t : Targets) (c : Classes) (i : Nat) := (t i).map (Option.map c)

/-- The pairs that `refine_ordered` can set aside. A different length
or a static slot paired with a candidate has no constructor. -/
inductive Aligned (i j : Nat) : List (Option Nat) → List (Option Nat) → Prop where
  | nil : Aligned i j [] []
  | cons {x y xs ys} (slot : x = y ∨ (x = some i ∧ y = some j) ∨ (x = some j ∧ y = some i))
      (rest : Aligned i j xs ys) : Aligned i j (x :: xs) (y :: ys)

theorem Aligned.agree {i j xs ys} (h : Aligned i j xs ys) {c : Classes} (same : c i = c j) :
    xs.map (Option.map c) = ys.map (Option.map c) := by
  induction h with
  | nil => rfl
  | cons slot _ ih =>
    rcases slot with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [same,ih]

/-- Full refinement names each class by its earliest member. A step
groups by the old class and all target classes from the old round. -/
structure Full (t : Targets) (c : Nat → Classes) : Prop where
  earlier (n i : Nat) : c n i ≤ i
  leader (n i : Nat) : c n (c n i) = c n i
  step (n i j : Nat) : c (n+1) i = c (n+1) j ↔
    c n i = c n j ∧ signature t (c n) i = signature t (c n) j

variable {t : Targets} {c : Nat → Classes}

/-- An old leader cannot move to an earlier class on a split. -/
theorem Full.stays (h : Full t c) (n i : Nat) (self : c n i = i) : c (n+1) i = i := by
  have prev := ((h.step n (c (n+1) i) i).mp (h.leader (n+1) i)).1
  have bound := h.earlier n (c (n+1) i)
  rw [prev,self] at bound
  exact Nat.le_antisymm (h.earlier (n+1) i) bound

def Pending (t : Targets) (base : Classes) (i : Nat) : Prop :=
  i ≠ base i ∧ ¬ Aligned i (base i) (t i) (t (base i))

theorem Full.skipped (h : Full t c) (i : Nat) (skip : ¬ Pending t (c 0) i) (n : Nat) :
    c n i = c 0 i := by
  have fixed (k : Nat) : c k (c 0 i) = c 0 i := by
    induction k with
    | zero => exact h.leader 0 i
    | succ k ih => exact h.stays k _ ih
  induction n with
  | zero => rfl
  | succ n ih =>
    have same := ih.trans (fixed n).symm
    have targets : signature t (c n) i = signature t (c n) (c 0 i) := by
      by_cases self : i = c 0 i
      · exact congrArg (signature t (c n)) self
      · have pair : Aligned i (c 0 i) (t i) (t (c 0 i)) :=
          Classical.byContradiction fun diff => skip ⟨self,diff⟩
        exact pair.agree same
    exact ((h.step n i _).mpr ⟨same,targets⟩).trans (fixed (n+1))

/-- Only the pending list is fixed. The comparison uses the current leader. -/
def Leaves (t : Targets) (base old : Classes) (i : Nat) : Prop :=
  Pending t base i ∧ i ≠ old i ∧ signature t old i ≠ signature t old (old i)

theorem Full.leaves (h : Full t c) (n i : Nat) : Leaves t (c 0) (c n) i ↔ c (n+1) i ≠ c n i := by
  have fixed := h.stays n _ (h.leader n i)
  have same := h.step n i (c n i)
  rw [fixed,h.leader n i,eq_self,true_and] at same
  constructor
  · exact fun m eq => m.2.2 (same.mp eq)
  · intro moves
    refine ⟨Classical.byContradiction fun skip => moves ?_,fun self => ?_,fun eq => moves (same.mpr eq)⟩
    · exact (h.skipped i skip (n+1)).trans (h.skipped i skip n).symm
    · exact moves ((h.stays n i self.symm).trans self)

/-- Only departures are grouped. The first of each group is its new name. -/
def Group (t : Targets) (base old : Classes) (i j : Nat) : Prop :=
  Leaves t base old j ∧ old i = old j ∧ signature t old i = signature t old j

theorem Full.group (h : Full t c) (n i : Nat) (move : Leaves t (c 0) (c n) i) (j : Nat) :
    Group t (c 0) (c n) i j ↔ c (n+1) i = c (n+1) j := by
  refine ⟨fun member => (h.step n i j).mpr member.2,fun same => ?_⟩
  have pair := (h.step n i j).mp same
  exact ⟨(h.leaves n j).mpr fun stays =>
    (h.leaves n i).mp move (same.trans (stays.trans pair.1.symm)),pair⟩

theorem Full.sole (h : Full t c) (n i : Nat) (move : Leaves t (c 0) (c n) i)
    (alone : ∀ j, Leaves t (c 0) (c n) j → c n i = c n j → j = i) : c (n+1) i = i := by
  have member := (h.group n i move _).mpr (h.leader (n+1) i).symm
  exact alone _ member.1 member.2.1

def Selects (t : Targets) (base old : Classes) (i r : Nat) : Prop :=
  (¬ Leaves t base old i → r = old i) ∧
  (Leaves t base old i → Group t base old i r ∧ ∀ j, Group t base old i j → r ≤ j)

theorem Selects.unique {base old i r s} (a : Selects t base old i r) (b : Selects t base old i s) :
    r = s := by
  by_cases move : Leaves t base old i
  · exact Nat.le_antisymm ((a.2 move).2 s (b.2 move).1) ((b.2 move).2 r (a.2 move).1)
  · exact (a.1 move).trans (b.1 move).symm

theorem Full.selects (h : Full t c) (n i : Nat) : Selects t (c 0) (c n) i (c (n+1) i) := by
  constructor
  · exact fun stay => Classical.byContradiction fun changed => stay ((h.leaves n i).mpr changed)
  · intro move
    refine ⟨(h.group n i move _).mpr (h.leader (n+1) i).symm,?_⟩
    intro j member
    rw [(h.group n i move j).mp member]
    exact h.earlier (n+1) j

/-- Every round gives the same IDs as full refinement, including on cycles. -/
theorem Full.agrees (h : Full t c) (d : Nat → Classes) (start : d 0 = c 0) :
    (∀ n i, Selects t (d 0) (d n) i (d (n+1) i)) ↔ d = c := by
  constructor
  · intro scan
    funext n
    induction n with
    | zero => exact start
    | succ n ih =>
      funext i
      have chosen := scan n i
      rw [start,ih] at chosen
      exact chosen.unique (h.selects n i)
  · rintro rfl
    exact h.selects

/-- At the switch to reverse edges, keep every member of a class
that still has a pending comparison against its current leader. -/
def Active (t : Targets) (base old : Classes) (i : Nat) : Prop :=
  ∃ j, Pending t base j ∧ j ≠ old j ∧ old i = old j

theorem Full.active {a b i j : Nat} (h : Full t c) (le : a ≤ b) (move : Leaves t (c 0) (c b) i)
    (same : c b j = c b i) : Active t (c 0) (c a) j := by
  refine ⟨i,move.1,fun leader => move.2.1 ?_,?_⟩
  · show i = c b i
    clear same move
    induction le with
    | refl => exact leader
    | step _ ih => exact (h.stays _ _ ih.symm).symm
  · clear move
    induction le with
    | refl => exact same
    | step _ ih => exact ih ((h.step _ j i).mp same).1

theorem target_changed {a b : Classes} {i : Nat} (diff : signature t a i ≠ signature t b i) :
    ∃ k, some k ∈ t i ∧ a k ≠ b k := by
  apply Classical.byContradiction
  intro none
  apply diff
  apply List.map_congr_left
  intro s mem
  cases s with
  | none => rfl
  | some k =>
    have eq : a k = b k := Classical.byContradiction fun neq => none ⟨k,mem,neq⟩
    simp [eq]

/-- Construct the graph at the transition from c r to c (r+1).
Every later split has a witness among the retained edges. Its source
belongs to the class to schedule, and its target changed in the
preceding round. Even a target that became a singleton at the
transition must be included for the first schedule. -/
theorem Full.scheduled {r n i : Nat} (h : Full t c) (le : r ≤ n)
    (move : Leaves t (c 0) (c (n+1)) i) :
    ∃ j k, c (n+1) j = c (n+1) i ∧ some k ∈ t j ∧ c n k ≠ c (n+1) k ∧
      Active t (c 0) (c (r+1)) j ∧ (c r k ≠ c (r+1) k ∨ Active t (c 0) (c (r+1)) k) := by
  have change : ∃ j, c (n+1) j = c (n+1) i ∧ signature t (c n) j ≠ signature t (c (n+1)) j := by
    by_cases eq : signature t (c n) i = signature t (c (n+1)) i
    · have prev := ((h.step n i _).mp (h.leader (n+1) i).symm).2
      exact ⟨_,h.leader (n+1) i,fun fixed => move.2.2 (eq.symm.trans (prev.trans fixed))⟩
    · exact ⟨i,rfl,eq⟩
  obtain ⟨j,same,diff⟩ := change
  obtain ⟨k,edge,changed⟩ := target_changed diff
  refine ⟨j,k,same,edge,changed,h.active (Nat.succ_le_succ le) move same,?_⟩
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · exact .inl changed
  · exact .inr (h.active lt ((h.leaves n k).mpr (Ne.symm changed)) rfl)

end IcfRefinement
