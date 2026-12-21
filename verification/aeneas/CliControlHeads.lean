import CliGroups

/-! Stopping the raw scan after the last possible match cannot hide a
visible switch, including one immediately after a truncated group. -/
open CliGroups
namespace CliControl

def heads (width : Arity) (key : String → Bool) (ws : List String) :=
  ((split width ws).options.map Group.head).filter key

theorem empty (width : Arity) (key : String → Bool) : heads width key [] = [] := by
  rw [heads, split]
  rfl

theorem stopped (width : Arity) (key : String → Bool) (ws : List String) :
    heads width key ("--" :: ws) = [] := by rw [heads, stop]; rfl

theorem step (width : Arity) (key : String → Bool) (w : String) (ws : List String)
    (switch : w ≠ "--") : heads width key (w :: ws) =
      (if key w then [w] else []) ++ heads width key (ws.drop (width w ws.head?)) := by
  unfold heads
  rw [split, ite_eq_right switch]
  cases hit : key w <;> simp [hit]

theorem absent (width : Arity) (key : String → Bool) (ws : List String)
    (miss : ∀ x ∈ ws, key x = false) : heads width key ws = [] := by
  induction ws using split.induct width with
  | case1 => exact empty _ _
  | case2 => exact stopped _ _ _
  | case3 x xs h n ih =>
    have rest := ih (fun y mem => miss y (List.mem_cons_of_mem _ (List.mem_of_mem_drop mem)))
    rw [step _ _ _ _ h, rest, miss x (by simp)]
    rfl

/-- The last word retained can lose its lookahead. In that case there
are no more possible matches, irrespective of how many values it takes.
For every earlier head, both scans see the very same next word. -/
theorem truncate (width : Arity) (key : String → Bool) (ws : List String) (n : Nat)
    (miss : ∀ x ∈ ws.drop n, key x = false) :
    heads width key (ws.take n) = heads width key ws := by
  induction ws using split.induct width generalizing n with
  | case1 => simp
  | case2 xs =>
    cases n with
    | zero => rw [List.take_zero, empty, stopped]
    | succ n => rw [List.take_succ_cons, stopped, stopped]
  | case3 x xs h k ih =>
    cases n with
    | zero => rw [List.take_zero, empty, absent _ _ _ (by simpa using miss)]
    | succ n =>
      rw [List.drop_succ_cons] at miss
      rw [List.take_succ_cons, step _ _ _ _ h, step _ _ _ _ h]
      cases n with
      | zero =>
        rw [List.take_zero, List.drop_nil, empty, absent width key (xs.drop k)
          (fun y mem => miss y (by simpa using List.mem_of_mem_drop mem))]
      | succ n =>
        have same : (xs.take (n+1)).head? = xs.head? := by cases xs <;> rfl
        rw [same, List.drop_take, ih (n+1-k)]
        intro y mem
        rw [List.drop_drop] at mem
        exact miss y (List.mem_of_mem_drop (by
          rw [List.drop_drop, show n + 1 + (k - (n + 1)) = k + (n + 1 - k) by omega]
          exact mem))

/-- For zero or one word there is no need to compute the driver. -/
theorem first (width other : Arity) (key : String → Bool) (ws : List String)
    (short : ws.length ≤ 1) : heads width key ws = heads other key ws := by
  match ws with
  | [] => rw [empty, empty]
  | [x] =>
    by_cases sep : x = "--"
    · rw [sep, stopped, stopped]
    rw [step _ _ _ _ sep, step _ _ _ _ sep, List.drop_nil, List.drop_nil, empty, empty]
  | _ :: _ :: _ => simp at short

end CliControl
