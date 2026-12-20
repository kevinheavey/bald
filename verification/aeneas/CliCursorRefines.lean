import CliScanRefines

/-! A destination grammar can veto a selector if it would own that
selector as an operand. Compare the extracted search with prefix lengths
in the independent grouping model, including its final cut. -/
open Aeneas Aeneas.Std Result ControlFlow bald_driver_options CliGroups
namespace CliDriver.Extracted

variable {σ : Type} [scan.Arity σ]

private theorem here (s : scan.Options) (target : Std.Usize) (stay : target.val ≤ s.at.val) :
    scan.Options.seek s.args s.driver s.at target = ok (decide (s.at = target), s.at) := by
  unfold scan.Options.seek scan.Options.seek_loop
  rw [loop.eq_1]
  simp [scan.Options.seek_loop.body, UScalar.lt_equiv, Nat.not_lt.mpr stay]

private theorem halt (s : scan.Options) (target : Std.Usize) (go : s.at.val < target.val)
    (i : Std.Usize) (call : advance s = ok (none, {s with «at» := i})) :
    scan.Options.seek s.args s.driver s.at target = ok (false, i) := by
  unfold advance at call
  unfold scan.Options.seek scan.Options.seek_loop
  rw [loop.eq_1]
  simp [scan.Options.seek_loop.body, UScalar.lt_equiv, go, call, core.option.Option.is_none]

private theorem step (s : scan.Options) (target : Std.Usize) (go : s.at.val < target.val)
    (i : Std.Usize) (w : Str) (values : Slice Str)
    (call : advance s = ok (some (w, values), {s with «at» := i})) :
    scan.Options.seek s.args s.driver s.at target = scan.Options.seek s.args s.driver i target := by
  unfold advance at call
  unfold scan.Options.seek scan.Options.seek_loop
  rw [loop.eq_1]
  simp [scan.Options.seek_loop.body, UScalar.lt_equiv, go, call, core.option.Option.is_none]

/-- The front of the remaining groups is the first eligible cut, or
the scanner is exhausted after encountering a visible separator. -/
def Found (target limit : Nat) (positions : List Nat) (answer : Bool) (i : Nat) : Prop :=
  (answer = true ↔ target ∈ positions) ∧
  target ≤ i ∧ i ≤ limit ∧ (i ∈ positions ∨ i = limit) ∧
  ∀ j ∈ positions, target ≤ j → i ≤ j

private theorem found_here (gs : List Group) (start t : Std.Usize) (limit : Nat)
    (le : t.val ≤ start.val) (ok : start.val ≤ limit) :
    Found t.val limit (cuts start.val gs) (decide (start = t)) start.val := by
  refine ⟨?_, le, ok, .inl (initial _ _), fun j h _ => minimum _ _ j h⟩
  rw [decide_eq_true_eq]
  constructor
  · rintro rfl; apply initial
  · intro h
    exact UScalar.eq_of_val_eq (Nat.le_antisymm (minimum _ _ _ h) le)

private theorem found_later {t n i limit : Nat} {b : Bool} {is : List Nat} (lt : n < t)
    (h : Found t limit is b i) : Found t limit (n :: is) b i := by
  rcases h with ⟨ans, lo, hi, mem, first⟩
  refine ⟨by simpa [Nat.ne_of_gt lt] using ans, lo, hi, ?_, ?_⟩
  · exact mem.imp_left (List.mem_cons_of_mem _)
  · intro j h hj
    rcases List.mem_cons.mp h with rfl | inside
    · omega
    · exact first _ inside hj

/-- A destination cursor reaches an in-bounds candidate precisely at
a cut in that grammar. It skips no later cut that might still be used.
A selector cannot be a separator, so its cut makes it a visible head. -/
theorem seek (word : String → Str) (arity : Arity)
    (sep : ∀ x, word x = toStr "--" ↔ x = "--") (d : Driver)
    (agree : ∀ (x : String) (y : Option String), ∃ n : Std.Usize,
      scan.operand_count d (word x) (y.map word) = ok n ∧ n.val = arity x y)
    (args : Slice Str) (target : Std.Usize) (bound : target.val < args.val.length)
    (ws : List String) (start : Std.Usize) (valid : start.val ≤ args.val.length)
    (rest : args.val.drop start.val = ws.map word) :
    ∃ answer i, scan.Options.seek args d start target = ok (answer, i) ∧
      Found target.val args.val.length (cuts start.val (split arity ws).options) answer i.val := by
  induction ws using split.induct arity generalizing start with
  | case1 =>
    have len := congrArg List.length rest
    simp only [List.length_drop, List.map_nil, List.length_nil] at len
    have le : target.val ≤ start.val := by omega
    exact ⟨_, _, here ⟨args, start, d⟩ target le, found_here _ _ _ _ le valid⟩
  | case2 xs =>
    by_cases go : start.val < target.val
    · rw [List.map_cons, (sep "--").mpr rfl] at rest
      have call := halt ⟨args, start, d⟩ target go _ (stop _ _ rest)
      refine ⟨_, _, call, ?_⟩
      rw [CliGroups.stop]
      simp [Found, cuts, Nat.ne_of_gt go, Nat.le_of_lt bound, Nat.not_le.mpr go]
    · exact ⟨_, _, here ⟨args, start, d⟩ target (by simp; omega), found_here _ _ _ _ (by omega) valid⟩
  | case3 x xs head n ih =>
    by_cases go : start.val < target.val
    · obtain ⟨width, count, size⟩ := agree x xs.head?
      rw [← List.head?_map] at count
      rw [List.map_cons] at rest
      obtain ⟨vs, i, call, _, endAt, tail⟩ :=
        owned ⟨args, start, d⟩ _ _ width rest (mt (sep x).mp head) count
      have moved := step ⟨args, start, d⟩ target go _ _ _ call
      simp only [size, List.length_map] at endAt
      rw [size, ← List.map_drop] at tail
      have len := congrArg List.length rest
      simp only [List.length_drop, List.length_cons, List.length_map] at len
      have next : i.val = start.val + 1 + min n xs.length := endAt
      obtain ⟨ans, j, got, found⟩ := ih i (by omega) tail
      refine ⟨ans, j, moved.trans got, ?_⟩
      rw [split, ite_eq_right head]
      simp only [cuts, List.length_take]
      rw [next] at found
      exact found_later go found
    · exact ⟨_, _, here ⟨args, start, d⟩ target (by simp; omega), found_here _ _ _ _ (by omega) valid⟩


/-- State needed between searches. An exhausted cursor can stay at EOF.
Otherwise its saved index is a cut, before or at every still eligible cut. -/
def Ready (target limit : Nat) (positions : List Nat) (i : Nat) : Prop :=
  i ≤ limit ∧ (i ∈ positions ∨ i = limit) ∧ ∀ j ∈ positions, target ≤ j → i ≤ j

theorem Ready.later {t limit i u : Nat} {positions : List Nat} (ready : Ready t limit positions i)
    (le : t ≤ u) : Ready u limit positions i :=
  ⟨ready.1, ready.2.1, fun j hj h => ready.2.2 j hj (le.trans h)⟩

/-- Restarting a cached cursor at increasing candidate positions has
exactly the same answers as rescanning the entire destination grammar.
This covers overshooting the target on a previous query. -/
theorem seek_again (word : String → Str) (arity : Arity)
    (sep : ∀ x, word x = toStr "--" ↔ x = "--") (d : Driver)
    (agree : ∀ (x : String) (y : Option String), ∃ n : Std.Usize,
      scan.operand_count d (word x) (y.map word) = ok n ∧ n.val = arity x y)
    (args : Slice Str) (ws : List String) (full : args.val = ws.map word)
    (target : Std.Usize) (bound : target.val < args.val.length) (start : Std.Usize)
    (ready : Ready target.val args.val.length (cuts 0 (split arity ws).options) start.val) :
    ∃ answer i, scan.Options.seek args d start target = ok (answer, i) ∧
      (answer = true ↔ target.val ∈ cuts 0 (split arity ws).options) ∧
      Ready target.val args.val.length (cuts 0 (split arity ws).options) i.val := by
  rcases ready with ⟨within, old, first⟩
  by_cases over : target.val < start.val
  · have not_cut : target.val ∉ cuts 0 (split arity ws).options :=
      fun h => Nat.not_le.mpr over (first _ h (Nat.le_refl _))
    have ne : start ≠ target := by rintro rfl; omega
    refine ⟨_, _, here ⟨args, start, d⟩ target (Nat.le_of_lt over), ?_, within, old, first⟩
    simp [ne, not_cut]
  have atCut := old.resolve_right (by omega)
  have future (j : Nat) (later : target.val ≤ j) :
      j ∈ cuts start.val (split arity (ws.drop start.val)).options ↔
      j ∈ cuts 0 (split arity ws).options := by
    simpa using resume arity ws 0 start.val atCut j (by omega)
  obtain ⟨answer, i, call, result, lower, upper, visited, least⟩ :=
    seek word arity sep d agree args target bound (ws.drop start.val) start within
      (by rw [full, ← List.map_drop])
  exact ⟨answer, i, call, result.trans (future _ (Nat.le_refl _)), upper,
    visited.imp_left (future _ lower).mp, fun j hj h => least _ ((future _ h).mpr hj) h⟩

end CliDriver.Extracted
