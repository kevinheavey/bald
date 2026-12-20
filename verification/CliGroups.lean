/-! Operand ownership for any driver arity table with one-word lookahead.
An unclaimed separator ends scanning. The original suffix is kept so the
partition accounts for every word, even on malformed invocations. -/
namespace CliGroups

abbrev Arity := String → Option String → Nat

structure Group where
  head : String
  values : List String
  deriving DecidableEq, Repr

structure Groups where
  options : List Group
  rest : List String
  deriving DecidableEq, Repr

def Groups.words (g : Groups) := g.options.flatMap (fun x => x.head :: x.values) ++ g.rest

def split (arity : Arity) : List String → Groups
  | [] => ⟨[], []⟩
  | x :: xs =>
    if x = "--" then ⟨[], x :: xs⟩
    else
      let n := arity x xs.head?
      let tail := split arity (xs.drop n)
      ⟨⟨x, xs.take n⟩ :: tail.options, tail.rest⟩
termination_by ws => ws.length
decreasing_by simp; omega

theorem partition (arity : Arity) (ws : List String) : (split arity ws).words = ws := by
  induction ws using split.induct arity with
  | case1 => rw [split]; rfl
  | case2 xs => rw [split, ite_eq_left rfl]; rfl
  | case3 x xs h n ih =>
    rw [split, ite_eq_right h]
    simp only [Groups.words, List.flatMap_cons, List.cons_append, List.append_assoc] at ih ⊢
    rw [ih, List.take_append_drop]

/-- A visible terminator prevents the scanner from seeing any more heads. -/
theorem stop (arity : Arity) (ws : List String) :
    split arity ("--" :: ws) = ⟨[], "--" :: ws⟩ := by
  rw [split, ite_eq_left rfl]

/-- Exact restart after the last supplied value, including a terminator
or another option-looking word. The arity may depend on the first value. -/
theorem owned (arity : Arity) (x : String) (vs rest : List String)
    (option : x ≠ "--") (n : arity x (vs ++ rest).head? = vs.length) :
    split arity (x :: (vs ++ rest)) =
      ⟨⟨x, vs⟩ :: (split arity rest).options, (split arity rest).rest⟩ := by
  rw [split, ite_eq_right option]
  rw [n]; simp

theorem truncated (arity : Arity) (x : String) (vs : List String)
    (option : x ≠ "--") (short : vs.length < arity x vs.head?) :
    split arity (x :: vs) = ⟨[⟨x, vs⟩], []⟩ := by
  rw [split, ite_eq_right option]
  simp [List.take_of_length_le (Nat.le_of_lt short), List.drop_eq_nil_of_le (Nat.le_of_lt short), split]

/-- A cut is a prefix length ending between complete groups. Include the
initial position and the position just before a visible separator. -/
def cuts (start : Nat) : List Group → List Nat
  | [] => [start]
  | g :: gs => start :: cuts (start + 1 + g.values.length) gs

theorem initial (start : Nat) (gs : List Group) : start ∈ cuts start gs := by
  cases gs <;> simp [cuts]

theorem minimum (start : Nat) (gs : List Group) (k : Nat) (h : k ∈ cuts start gs) : start ≤ k := by
  induction gs generalizing start with
  | nil => simp [cuts] at h; omega
  | cons g gs ih =>
    rw [cuts, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.le_refl _
    · have := ih _ h; omega

theorem inside (start : Nat) (g : Group) (gs : List Group) (k : Nat)
    (lower : start < k) (upper : k ≤ start + g.values.length) :
    k ∉ cuts start (g :: gs) := by
  rw [cuts, List.mem_cons]
  rintro (h | h)
  · omega
  · have := minimum _ _ k h; omega

/-- Starting again at an actual boundary preserves all subsequent cuts.
This includes the start of an unowned separator, where scanning halts. -/
theorem resume (arity : Arity) (ws : List String) (start i : Nat)
    (cut : i ∈ cuts start (split arity ws).options) (j : Nat) (later : i ≤ j) :
    j ∈ cuts i (split arity (ws.drop (i - start))).options ↔
    j ∈ cuts start (split arity ws).options := by
  induction ws using split.induct arity generalizing start with
  | case1 =>
    rw [split] at cut
    simp [cuts] at cut
    subst i
    simp
  | case2 xs =>
    rw [stop] at cut
    simp [cuts] at cut
    subst i
    simp
  | case3 x xs nonsep n ih =>
    have step : cuts start (split arity (x :: xs)).options =
        start :: cuts (start + 1 + min n xs.length) (split arity (xs.drop n)).options := by
      rw [split, ite_eq_right nonsep]
      simp only [cuts, List.length_take]
      rfl
    rw [step, List.mem_cons] at cut
    rcases cut with rfl | tail
    · simp
    have after := minimum _ _ _ tail
    have diff : i - start = (i - (start + 1 + min n xs.length) + min n xs.length) + 1 := by omega
    rw [step, List.mem_cons, or_iff_right (by omega), diff, List.drop_succ_cons]
    rw [← ih _ tail]
    by_cases enough : n ≤ xs.length
    · rw [Nat.min_eq_left enough, List.drop_drop, Nat.add_comm n]
    · have done : xs.length ≤ n := by omega
      rw [Nat.min_eq_right done, List.drop_eq_nil_of_le done, List.drop_nil, List.drop_eq_nil_of_le (by omega)]

/-- Changing the suffix at a group boundary cannot alter earlier groups if
its first word stays put. The preceding option may look ahead one word. -/
theorem same_heads (arity : Arity) (pre : List String) (x : String) (a b : List String) (start : Nat)
    (boundary : start + pre.length ∈ cuts start (split arity (pre ++ x :: a)).options)
    (same : (split arity (x :: a)).options.map Group.head =
      (split arity (x :: b)).options.map Group.head) :
    (split arity (pre ++ x :: a)).options.map Group.head =
      (split arity (pre ++ x :: b)).options.map Group.head := by
  match pre with
  | [] => exact same
  | y :: ys =>
    simp only [List.cons_append, List.length_cons] at boundary ⊢
    by_cases last : y = "--"
    · subst y
      rw [stop, stop]
    let n := arity y (ys ++ x :: a).head?
    have look : arity y (ys ++ x :: b).head? = n := by cases ys <;> rfl
    rw [split, ite_eq_right last] at boundary
    simp only [cuts, List.length_take, List.mem_cons] at boundary
    have tail := boundary.resolve_left (by omega)
    have lo := minimum _ _ _ tail
    simp only [List.length_append, List.length_cons] at lo
    have enough : n ≤ ys.length := by unfold n; omega
    have len : min n (ys ++ x :: a).length = n :=
      Nat.min_eq_left (by simp only [List.length_append]; omega)
    have next : start + 1 + n + (ys.drop n).length = start + (ys.length + 1) := by
      rw [List.length_drop]
      omega
    have cut : start + 1 + n + (ys.drop n).length ∈
        cuts (start + 1 + n) (split arity (ys.drop n ++ x :: a)).options := by
      rw [len] at tail
      rw [next, ← List.drop_append_of_le_length enough]
      exact tail
    conv => lhs; rw [split, ite_eq_right last]
    conv => rhs; rw [split, ite_eq_right last]
    simp only [look, List.map_cons, List.cons.injEq, true_and]
    rw [List.drop_append_of_le_length enough, List.drop_append_of_le_length enough]
    exact same_heads arity (ys.drop n) x a b (start + 1 + n) cut same
termination_by pre.length
decreasing_by simp; omega

/-- Values may be option names or separators. For lookahead-sensitive
options the replacement must still be consumed by the same head. -/
theorem change_values (arity : Arity) (pre : List String) (x : String) (a b rest : List String)
    (boundary : pre.length ∈ cuts 0 (split arity (pre ++ x :: (a ++ rest))).options)
    (head : x ≠ "--") (left : arity x (a ++ rest).head? = a.length)
    (right : arity x (b ++ rest).head? = b.length) :
    (split arity (pre ++ x :: (a ++ rest))).options.map Group.head =
      (split arity (pre ++ x :: (b ++ rest))).options.map Group.head := by
  apply same_heads arity pre x _ _ 0 (by simpa)
  rw [owned arity x a rest head left, owned arity x b rest head right]
  rfl

theorem after_stop (arity : Arity) (pre a b : List String)
    (boundary : pre.length ∈ cuts 0 (split arity (pre ++ "--" :: a)).options) :
    (split arity (pre ++ "--" :: a)).options.map Group.head =
      (split arity (pre ++ "--" :: b)).options.map Group.head := by
  apply same_heads arity pre "--" _ _ 0 (by simpa)
  rw [stop, stop]

end CliGroups
