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

end CliGroups
