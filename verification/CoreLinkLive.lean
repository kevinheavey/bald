import CoreLink

/-! Which pieces of the inputs the output needs. A format numbers its
pieces, such as sections, functions or atoms, and says what each one needs.
Rules like "a function needs its unwind record" are further edges. -/
namespace CoreLink.Live

/-- `x` is a root, or something that is needed needs it. Numbers from `n` up
name no piece. -/
inductive Needed (n : Nat) (next : Nat → List Nat) (roots : List Nat) : Nat → Prop
  | root {x : Nat} (mem : x ∈ roots) (lt : x < n) : Needed n next roots x
  | step {x y : Nat} (from_ : Needed n next roots x) (mem : y ∈ next x) (lt : y < n) : Needed n next roots y

/-- Mark what the pieces in `work` need. -/
def mark {n : Nat} (next : Nat → List Nat) (seen : Vector Bool n) : List Nat → Vector Bool n
  | [] => seen
  | x::work =>
    if lt : x < n then
      if seen[x] then mark next seen work
      else mark next (seen.set x true) (next x ++ work)
    else mark next seen work
termination_by work => (seen.toArray.count false,work.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · rename_i no
    apply Prod.Lex.left
    have size : x < seen.toArray.size := by simpa using lt
    have no : seen.toArray[x] = false := by simpa using no
    have pos : 0 < seen.toArray.count false := Array.count_pos_iff.mpr (no ▸ Array.getElem_mem size)
    have h := Array.count_set (a := true) (b := false) size
    simp only [Vector.toArray_set,h,no]
    simp
    exact Nat.sub_lt pos Nat.one_pos
  · exact Prod.Lex.right _ (by simp)

/-- Whether each piece is needed. -/
def needed (n : Nat) (next : Nat → List Nat) (roots : List Nat) : Vector Bool n :=
  mark next (Vector.replicate n false) roots

private theorem mark_exact {n : Nat} {next : Nat → List Nat} {roots : List Nat} (seen : Vector Bool n) (work : List Nat)
    (sound : ∀ x (lt : x < n), seen[x] = true ∨ x ∈ work → Needed n next roots x)
    (start : ∀ x ∈ roots, ∀ lt : x < n, seen[x] = true ∨ x ∈ work)
    (closed : ∀ x (lt : x < n), seen[x] = true → ∀ y ∈ next x, ∀ lt : y < n, seen[y] = true ∨ y ∈ work) :
    ∀ x (lt : x < n), (mark next seen work)[x] = true ↔ Needed n next roots x := by
  fun_induction mark next seen work with
  | case1 seen =>
    intro x lt
    refine ⟨fun h => sound x lt (.inl h),fun h => ?_⟩
    induction h with
    | root mem lt => simpa using start _ mem lt
    | step from_ mem lt ih => simpa using closed _ (by cases from_ <;> assumption) (ih _) _ mem lt
  | case2 seen x work lt old ih =>
    have drop : ∀ y (lt : y < n), seen[y] = true ∨ y ∈ x::work → seen[y] = true ∨ y ∈ work := fun y _ h => by
      rcases h with h | h
      · exact .inl h
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inl old
        · exact .inr h
    exact ih (fun y ly h => sound y ly (h.imp_right (List.mem_cons_of_mem _)))
      (fun y m ly => drop y ly (start y m ly)) (fun y ly s z m lz => drop z lz (closed y ly s z m lz))
  | case3 seen x work lt new ih =>
    have here := sound x lt (.inr List.mem_cons_self)
    have grow : ∀ y (ly : y < n), seen[y] = true ∨ y ∈ x::work →
        (seen.set x true)[y] = true ∨ y ∈ next x ++ work := fun y ly h => by
      by_cases e : x = y
      · subst e; exact .inl (by simp)
      · rw [Vector.getElem_set_ne _ _ e]
        rcases h with h | h
        · exact .inl h
        · rcases List.mem_cons.mp h with rfl | h
          · exact absurd rfl e
          · exact .inr (List.mem_append_right _ h)
    refine ih (fun y ly h => ?_) (fun y m ly => grow y ly (start y m ly)) (fun y ly s z m lz => ?_)
    · by_cases e : x = y
      · subst e; exact here
      · rw [Vector.getElem_set_ne _ _ e] at h
        rcases h with h | h
        · exact sound y ly (.inl h)
        · rcases List.mem_append.mp h with h | h
          · exact .step here h ly
          · exact sound y ly (.inr (List.mem_cons_of_mem _ h))
    · by_cases e : x = y
      · subst e; exact .inr (List.mem_append_left _ m)
      · rw [Vector.getElem_set_ne _ _ e] at s
        exact grow z lz (closed y ly s z m lz)
  | case4 seen x work out ih =>
    have drop : ∀ y (lt : y < n), seen[y] = true ∨ y ∈ x::work → seen[y] = true ∨ y ∈ work := fun y ly h => by
      rcases h with h | h
      · exact .inl h
      · rcases List.mem_cons.mp h with rfl | h
        · exact absurd ly out
        · exact .inr h
    exact ih (fun y ly h => sound y ly (h.imp_right (List.mem_cons_of_mem _)))
      (fun y m ly => drop y ly (start y m ly)) (fun y ly s z m lz => drop z lz (closed y ly s z m lz))

theorem needed_exact {n : Nat} {next : Nat → List Nat} {roots : List Nat} {x : Nat} (lt : x < n) :
    (needed n next roots)[x] = true ↔ Needed n next roots x :=
  mark_exact _ _ (fun x lx h => by
      rcases h with h | h
      · simp at h
      · exact .root h lx)
    (fun _ m _ => .inr m) (fun x _ h => by simp at h) x lt

end CoreLink.Live
