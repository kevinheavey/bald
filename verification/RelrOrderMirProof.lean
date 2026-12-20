import RelrOrderMir

/-!
No assumption about the implementation of partition_point. Prove the
branchless search by following its actual choice of midpoint and next
window, including the last probe and the empty and singleton fast paths.
-/

namespace Relr.RustOrder

open RustTables

variable {pred : Rela → Bool} {rows : List Rela} {cut : Nat}

structure Partitioned (pred : Rela → Bool) (rows : List Rela) (cut : Nat) : Prop where
  fit : cut ≤ rows.length
  byIndex : ∀ i (h : i < rows.length), pred rows[i] = decide (i < cut)

private theorem final_exact (part : Partitioned pred rows cut) (base : Nat)
    (read : base < rows.length) (lo : base ≤ cut) (hi : cut ≤ base + 1) :
    Mir.final pred rows base = some cut := by
  have fit := part.fit
  simp only [Mir.final, List.getElem?_eq_getElem read, Option.bind_eq_bind, Option.bind_some,
    part.byIndex base read, decide_eq_true_eq]
  split <;> split <;> first | omega | congr 1; omega

private theorem loop_exact (part : Partitioned pred rows cut) (fuel size base : Nat)
    (enough : size ≤ fuel) (step : 1 < size) (window : base + size ≤ rows.length)
    (lo : base ≤ cut) (hi : cut ≤ base + size) :
    Mir.loop pred rows fuel base size = some cut := by
  induction fuel generalizing size base with
  | zero => omega
  | succ n ih =>
    have access : size / 2 + base < rows.length := by omega
    rw [Mir.loop]
    simp only [List.getElem?_eq_getElem access, Option.bind_eq_bind, Option.bind_some,
      part.byIndex _ access, decide_eq_true_eq]
    by_cases more : size - size / 2 > 1
    · rw [ite_eq_left more]
      apply ih <;> first | omega | split <;> omega
    · rw [ite_eq_right more]
      apply final_exact part <;> first | omega | split <;> omega

theorem search_exact (part : Partitioned pred rows cut) :
    Mir.search pred rows = some cut := by
  have fit := part.fit
  unfold Mir.search
  split
  · congr 1; omega
  · apply final_exact part <;> omega
  · apply loop_exact part <;> omega

/-- An ELF64 Rela slice occupies at most isize::MAX bytes. Both the
in-memory row and the wire representation have 24 bytes. The optimized
search reads a four-byte field at offset 20 of each in-memory row. -/
theorem probe_bounds (n base size : Nat) (fit : n < 384307168202282326)
    (step : 1 < size) (within : base + size ≤ n) :
    let mid := size / 2 + base
    24 * mid + 20 + 4 ≤ 24 * n ∧ 24 * n < 2^63 ∧ mid + 1 < 2^63 ∧
      size / 2 < size ∧ 0 < size - size / 2 ∧ size - size / 2 < size := by
  dsimp
  omega

/-- Sorted and stable within each equal-key subsequence. For a Boolean
key this captures stability even with repeated, indistinguishable rows.
There is no hypothesis about the split point. -/
structure Stable (sort : Mir.Sorter) : Prop where
  sorted : ∀ key xs, (sort key xs).Pairwise fun a b => key a = true → key b = true
  equalKeys : ∀ key xs value,
    (sort key xs).filter (fun r => key r == value) = xs.filter (fun r => key r == value)

def lead (k : Nat) (xs : List Rela) := xs.filter (fun r => r.kind == k)
def rest (k : Nat) (xs : List Rela) := xs.filter (fun r => r.kind != k)

private theorem separate (key : Rela → Bool) (ys : List Rela)
    (ok : ys.Pairwise fun a b => key a = true → key b = true) :
    ys = ys.filter (fun r => key r == false) ++ ys.filter (fun r => key r == true) := by
  induction ys with
  | nil => rfl
  | cons a ys ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ok
    cases h : key a with
    | false =>
      simpa [List.filter_cons,h] using congrArg (List.cons a) (ih tail)
    | true =>
      have empty : ys.filter (fun r => key r == false) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro b hb
        obtain ⟨mem, bad⟩ := List.mem_filter.mp hb
        simp [first b mem h] at bad
      have all : ys.filter (fun r => key r == true) = ys := by
        apply List.filter_eq_self.mpr
        intro b hb
        simp [first b hb h]
      simp only [List.filter_cons, h, empty, all]
      rfl

variable {sort : Mir.Sorter}

theorem stable_order (stable : Stable sort) (k : Nat) (xs : List Rela) :
    sort (Mir.key k) xs = lead k xs ++ rest k xs := by
  have eq := separate _ _ (stable.sorted (Mir.key k) xs)
  rw [stable.equalKeys, stable.equalKeys] at eq
  simpa [Mir.key, lead, rest, bne] using eq

theorem partition (k : Nat) (xs : List Rela) :
    Partitioned (Mir.member k) (lead k xs ++ rest k xs) (lead k xs).length := by
  refine ⟨by simp, ?_⟩
  intro i h
  by_cases pos : i < (lead k xs).length
  · rw [List.getElem_append_left pos, decide_eq_true pos]
    exact (List.mem_filter.mp (List.getElem_mem pos)).2
  · have idx : i - (lead k xs).length < (rest k xs).length := by
      rw [List.length_append] at h
      omega
    rw [List.getElem_append_right (Nat.le_of_not_lt pos), decide_eq_false pos]
    have miss := (List.mem_filter.mp (List.getElem_mem idx)).2
    simpa [bne,Mir.member] using miss

theorem new_exact (stable : Stable sort) (k : Nat) (xs : List Rela) :
    Mir.new sort k xs = some ⟨lead k xs ++ rest k xs, (lead k xs).length⟩ := by
  rw [Mir.new, stable_order stable, search_exact (partition k xs)]
  rfl

theorem ordered (stable : Stable sort) (k : Nat) (xs : List Rela) :
    ∃ o, Mir.new sort k xs = some o ∧ o.records.Perm xs ∧
      Mir.prefixOf o = some (lead k xs) ∧ o.records.drop o.split = rest k xs ∧
      o.split = (lead k xs).length := by
  rw [new_exact stable]
  refine ⟨_, rfl, ?_, ?_, ?_, rfl⟩
  · exact List.filter_append_perm (fun r : Rela => r.kind == k) xs
  · simp [Mir.prefixOf]
  · simp


/-- A constructive witness to the sort hypothesis. It drives the
executable comparison with Rust's actual sort. -/
def reference : Mir.Sorter := fun key xs =>
  xs.filter (fun x => !key x) ++ xs.filter key

private theorem uniform (key : Rela → Bool) (xs : List Rela) (v : Bool)
    (all : ∀ a ∈ xs, key a = v) :
    xs.Pairwise fun a b => key a = true → key b = true := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.forall_mem_cons] at all
    exact .cons (fun b hb => by rw [all.1, all.2 b hb]; exact id) (ih all.2)

theorem stable_reference : Stable reference := by
  constructor
  · intro key xs
    apply List.pairwise_append.mpr
    have head : ∀ a ∈ xs.filter (fun x => !key x), key a = false := by
      intro a ha
      simpa using (List.mem_filter.mp ha).2
    have tail : ∀ a ∈ xs.filter key, key a = true := fun a h => (List.mem_filter.mp h).2
    exact ⟨uniform key _ false head, uniform key _ true tail, fun _ _ b hb _ => tail b hb⟩
  · intro key xs v
    unfold reference
    rw [List.filter_append]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases v <;> cases e : key x <;>
        simp only [List.filter_cons, e, Bool.not_true, Bool.not_false, Bool.false_eq_true,
          ite_true, ite_false, List.cons_append, Bool.true_beq, Bool.false_beq] at * <;>
        simp_all

end Relr.RustOrder
