import CoreLink

/-! What holds at the end of a `for` loop, from what each turn keeps. `P` says
what holds after the turns for a first part of the list. -/
namespace CoreLink

/-- A loop that cannot fail or stop early. -/
theorem loop_run {α β : Type} {P : List α → β → Prop} {f : α → β → Id (ForInStep β)} {xs : List α} {b : β}
    (start : P [] b)
    (turn : ∀ before a after b, xs = before++a::after → P before b → ∃ c, (f a b).run = .yield c ∧ P (before++[a]) c) :
    P xs (forIn xs b f).run := by
  have all : ∀ rest before b, xs = before++rest → P before b → P xs (forIn rest b f).run := by
    intro rest
    induction rest with
    | nil => intro before b eq h; simpa [show xs = before by simpa using eq] using h
    | cons a rest ih =>
      intro before b eq h
      obtain ⟨c,run,next⟩ := turn before a rest b eq h
      have run : f a b = pure (.yield c) := run
      rw [List.forIn_cons,run]
      exact ih (before++[a]) c (by simp [eq]) next
  exact all xs [] b rfl start

/-- A loop that can fail but not stop early. -/
theorem loop_ok {α β : Type} {P : List α → β → Prop} {f : α → β → Result (ForInStep β)} {xs : List α} {b d : β}
    (ok : forIn xs b f = .ok d) (start : P [] b)
    (turn : ∀ before a after b s, xs = before++a::after → P before b → f a b = .ok s → ∃ c, s = .yield c ∧ P (before++[a]) c) :
    P xs d := by
  have all : ∀ rest before b, xs = before++rest → P before b → forIn rest b f = .ok d → P xs d := by
    intro rest
    induction rest with
    | nil =>
      intro before b eq h ok
      cases ok
      simpa [show xs = before by simpa using eq] using h
    | cons a rest ih =>
      intro before b eq h ok
      rw [List.forIn_cons] at ok
      obtain ⟨s,one,ok⟩ := bind_ok.mp ok
      obtain ⟨c,rfl,next⟩ := turn before a rest b s eq h one
      exact ih (before++[a]) c (by simp [eq]) next ok
  exact all xs [] b rfl start ok

/-- Splitting a list at an entry is splitting it at the last one or before. -/
theorem snoc_split {α : Type} {xs before after : List α} {x y : α} (h : xs++[y] = before ++ x::after) :
    (after = [] ∧ xs = before ∧ x = y) ∨ ∃ rest, xs = before ++ x::rest := by
  rcases List.eq_nil_or_concat after with rfl | ⟨rest,last,rfl⟩
  · obtain ⟨a,b⟩ := List.append_inj' h rfl
    cases b; exact .inl ⟨rfl,a,rfl⟩
  · have h : xs++[y] = (before ++ x::rest)++[last] := by simpa using h
    exact .inr ⟨rest,(List.append_inj' h rfl).1⟩

end CoreLink
