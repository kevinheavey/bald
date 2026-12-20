import RelrDecisions

/-!
Compare two complete executions. Changing the order, multiplicity and
addends of records while preserving the set of packed targets preserves
the decisions and table bytes. Which changes can the loader still see?
-/
namespace Relr.Order

open History Refinement

def SameSites (xs ys : List Nat) : Prop := ∀ p, p ∈ xs ↔ p ∈ ys

inductive Parallel : Command → Command → Prop where
  | layout {xs ys : List Nat} (m n : Memory) (slots : Nat) (fit : Bool) (h : SameSites xs ys) :
      Parallel (.layout xs m slots fit) (.layout ys n slots fit)
  | absent (m n : Memory) : Parallel (.absent m) (.absent n)
  | patch {xs ys : List Record} (gone mapped : Nat → Bool) (cap : Nat)
      (h : SameSites (targets xs) (targets ys)) :
      Parallel (.patch gone xs mapped cap) (.patch gone ys mapped cap)

theorem permuted {xs ys : List Record} (gone mapped : Nat → Bool) (cap : Nat)
    (h : xs.Perm ys) : Parallel (.patch gone xs mapped cap) (.patch gone ys mapped cap) :=
  .patch gone mapped cap (fun _ => ((h.filter packed).map Record.site).mem_iff)

def Aligned (i j : State) : Prop :=
  i.present = j.present ∧ i.image.table = j.image.table

private theorem same_all {xs ys : List Nat} (h : SameSites xs ys) (f : Nat → Bool) :
    xs.all f = ys.all f := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  unfold SameSites at h
  simp only [h]

private theorem same_patch {i j : State} (start : Aligned i j) {xs ys : List Record}
    (gone mapped : Nat → Bool) (cap : Nat) (h : SameSites (targets xs) (targets ys)) :
    let a := rewrite (canonicalEncoder 8) i gone xs mapped cap
    let b := rewrite (canonicalEncoder 8) j gone ys mapped cap
    Aligned a.1 b.1 ∧ a.2 = b.2 := by
  unfold SameSites at h
  have empty : (targets xs).isEmpty = (targets ys).isEmpty := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff]
    simp only [List.eq_nil_iff_forall_not_mem, h]
  have enc (kept : List Nat) :
      canonicalEncoder 8 (kept ++ targets xs) = canonicalEncoder 8 (kept ++ targets ys) := by
    apply congrArg (encode 8)
    apply canonical_ext
    simp only [List.mem_append, h, implies_true]
  simp only [rewrite, start.1, start.2, empty, same_all h, enc]
  split
  · split
    · exact ⟨start, rfl⟩
    · split
      · split
        · split
          · exact ⟨⟨rfl, rfl⟩, rfl⟩
          · exact ⟨start, rfl⟩
        · exact ⟨start, rfl⟩
      · exact ⟨start, rfl⟩
  · split <;> exact ⟨start, rfl⟩

private theorem same_step (w : Nat) (be : Bool) {i j : State} (start : Aligned i j)
    {x y : Command} (h : Parallel x y) :
    let a := attempt w be (canonicalEncoder w) i x
    let b := attempt w be (canonicalEncoder w) j y
    Aligned a.1 b.1 ∧ a.2 = b.2 := by
  cases h with
  | absent => exact ⟨⟨rfl, rfl⟩, rfl⟩
  | @layout xs ys m n slots fit sites =>
    have same : canonicalEncoder w xs = canonicalEncoder w ys :=
      congrArg (encode w) (canonical_ext sites)
    simp only [attempt, place, same_all sites, same]
    split
    · by_cases room : (canonicalEncoder w ys).length ≤ slots ∧ fit = true <;>
        simp only [room, ite_false]
      · exact ⟨⟨rfl, rfl⟩, rfl⟩
      · exact ⟨start, trivial⟩
    · exact ⟨start, rfl⟩
  | patch gone mapped cap sites =>
    simp only [attempt]
    split
    · rename_i hw
      rw [hw.1]
      exact same_patch start gone mapped cap sites
    · exact ⟨start, rfl⟩

inductive Paired : List Command → List Command → Prop where
  | nil : Paired [] []
  | cons {x y : Command} {xs ys : List Command} (head : Parallel x y)
      (tail : Paired xs ys) : Paired (x :: xs) (y :: ys)

/-- Even malformed initial tables need only agree on tag and bytes.
The application words can be completely different. -/
theorem aligned_run (w : Nat) (hw : w = 4 ∨ w = 8) (be : Bool) {i j : State}
    (start : Aligned i j) {xs ys : List Command} (h : Paired xs ys) :
    let a := run w be (production w) i xs
    let b := run w be (production w) j ys
    Aligned a.1 b.1 ∧ a.2 = b.2 := by
  rw [Refinement.history_exact w hw, Refinement.history_exact w hw]
  induction h generalizing i j with
  | nil => exact ⟨start, rfl⟩
  | cons head _ ih =>
    obtain ⟨step, report⟩ := same_step w be start head
    obtain ⟨result, later⟩ := ih step
    simp only [run, report, later]
    exact ⟨result, trivial⟩

private theorem add_cancel (w x y bias : Nat) (hw : w = 4 ∨ w = 8) :
    (x + bias) % modulus w = (y + bias) % modulus w ↔ x % modulus w = y % modulus w := by
  unfold modulus
  rcases hw with rfl | rfl <;>
    simp only [show 256^4 = 4294967296 from rfl, show 256^8 = 18446744073709551616 from rfl] <;>
    omega

private theorem loaded_eq (w : Nat) (hw : w = 4 ∨ w = 8) (bias p : Nat) (s t : Fresh)
    (live : s.live p = t.live p) :
    freshLoader w bias s p % modulus w = freshLoader w bias t p % modulus w ↔
      s.words p % modulus w = t.words p % modulus w := by
  simp only [freshLoader, live]
  split
  · rw [Nat.mod_mod, Nat.mod_mod, add_cancel w _ _ _ hw]
  · rfl

/-- A single prediction suffices for both histories. At *each* address
the loader distinguishes the two images exactly when the last committed
values differ at target width. This works for any common bias, even zero.
A later full placement replaces the initial memory on both sides. -/
theorem distinguish (w : Nat) (hw : w = 4 ∨ w = 8) (be : Bool) (m n : Memory)
    {xs ys : List Command} (h : Paired xs ys) (bias : Nat) :
    let a := run w be (production w) (empty m) xs
    let b := run w be (production w) (empty n) ys
    let log := (Decisions.forecast w be (Decisions.initialPlan m) xs).2
    let s := reference w (freshInitial [] m) xs log
    let t := reference w (freshInitial [] n) ys log
    Aligned a.1 b.1 ∧ a.2 = log ∧ b.2 = log ∧ ∀ p,
      (loader w bias (wireCodec w be) a.1.image p % modulus w =
        loader w bias (wireCodec w be) b.1.image p % modulus w ↔
        s.words p % modulus w = t.words p % modulus w) := by
  obtain ⟨aligned, logs⟩ := aligned_run w hw be (i := empty m) (j := empty n) ⟨rfl, rfl⟩ h
  have logEq := congrArg Prod.snd (Decisions.history_exact w hw be m xs)
  obtain ⟨left, lc⟩ := Refinement.history_loader w hw be m xs bias
  obtain ⟨right, rc⟩ := Refinement.history_loader w hw be n ys bias
  refine ⟨aligned, logEq, logs.symm.trans logEq, ?_⟩
  intro p
  have same := (lc p).symm.trans ((congrArg (fun bytes => (readWire w be bytes).count p)
    aligned.2).trans (rc p))
  rw [left, right, ← logEq, logs]
  apply loaded_eq w hw
  rw [logs] at same
  split at same <;> split at same <;> simp_all only [Bool.not_eq_true, reduceCtorEq]

end Relr.Order
