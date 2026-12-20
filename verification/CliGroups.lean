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

end CliGroups
