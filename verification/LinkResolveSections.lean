import LinkResolve

namespace LinkResolve

/-!
Section GC on a finite directed graph. Names have been resolved and the
caller has added all mandatory roots and non-relocation retention edges.
-/

def fresh (seen : List Nat) (e : Nat × Nat) : Bool :=
  seen.contains e.1 && !(seen.contains e.2)

def mark : Nat → List Nat → List (Nat × Nat) → List Nat
  | 0, seen, _ => seen
  | n + 1, seen, edges =>
    match edges.find? (fresh seen) with
    | none => seen
    | some e => mark n (e.2 :: seen) (edges.erase e)

def live (roots : List Nat) (edges : List (Nat × Nat)) : List Nat :=
  mark edges.length roots edges

inductive Reach (roots : List Nat) (edges : List (Nat × Nat)) : Nat → Prop
  | root {s} : s ∈ roots → Reach roots edges s
  | step {s t} : Reach roots edges s → (s, t) ∈ edges → Reach roots edges t

theorem mark_sound (roots : List Nat) (all : List (Nat × Nat))
    (n : Nat) (seen : List Nat) (edges : List (Nat × Nat))
    (hs : ∀ x ∈ seen, Reach roots all x) (he : ∀ e ∈ edges, e ∈ all) :
    ∀ x ∈ mark n seen edges, Reach roots all x := by
  induction n generalizing seen edges with
  | zero => exact hs
  | succ n ih =>
    rw [mark]
    split
    · exact hs
    · rename_i e find
      have head : e.1 ∈ seen := by
        have f := List.find?_some find
        simp [fresh] at f
        exact f.1
      apply ih
      · intro x h
        rcases List.mem_cons.mp h with rfl | h
        · exact .step (hs _ head) (he e (List.mem_of_find?_eq_some find))
        · exact hs x h
      · exact fun _ h => he _ (List.mem_of_mem_erase h)

def Contains (roots : List Nat) (edges : List (Nat × Nat)) (xs : List Nat) : Prop :=
  (∀ x ∈ roots, x ∈ xs) ∧ ∀ e ∈ edges, e.1 ∈ xs → e.2 ∈ xs

theorem mark_complete (n : Nat) (seen : List Nat) (edges : List (Nat × Nat))
    (fuel : edges.length ≤ n) : Contains seen edges (mark n seen edges) := by
  induction n generalizing seen edges with
  | zero =>
    have no : edges = [] := by simpa using fuel
    simp [no, Contains, mark]
  | succ n ih =>
    rw [mark]
    split
    · rename_i none
      refine ⟨fun _ h => h, ?_⟩
      intro e mem
      simpa [fresh] using List.find?_eq_none.mp none e mem
    · rename_i e find
      obtain ⟨kept, closed⟩ := ih (e.2 :: seen) (edges.erase e) (by
        rw [List.length_erase_of_mem (List.mem_of_find?_eq_some find)]
        omega)
      refine ⟨fun _ h => kept _ (List.mem_cons.mpr (.inr h)), ?_⟩
      intro f mem
      by_cases eq : f = e
      · exact fun _ => kept _ (List.mem_cons.mpr (.inl (congrArg Prod.snd eq)))
      · exact closed f ((List.mem_erase_of_ne eq).mpr mem)

theorem Reach.least {roots : List Nat} {edges : List (Nat × Nat)} {x : Nat}
    (h : Reach roots edges x) {xs : List Nat} (incl : Contains roots edges xs) : x ∈ xs := by
  induction h with
  | root h => exact incl.1 _ h
  | step _ h ih => exact incl.2 _ h ih

theorem live_exact (roots : List Nat) (edges : List (Nat × Nat)) (s : Nat) :
    s ∈ live roots edges ↔ Reach roots edges s :=
  ⟨mark_sound roots edges _ _ _ (fun _ h => .root h) (fun _ h => h) s,
    fun h => h.least (mark_complete _ _ _ (Nat.le_refl _))⟩

/-- A cache can ignore changes to outgoing edges of previously dead sections
when roots agree and all outgoing edges of previously live sections agree.
Both directions are needed: closure alone would allow orphaned cycles. -/
theorem live_reuse (rs rs' : List Nat) (es es' : List (Nat × Nat))
    (roots : ∀ x, x ∈ rs ↔ x ∈ rs')
    (outgoing : ∀ x ∈ live rs es, ∀ y, (x, y) ∈ es ↔ (x, y) ∈ es')
    (s : Nat) : s ∈ live rs es ↔ s ∈ live rs' es' := by
  simp only [live_exact] at *
  constructor
  · intro h
    induction h with
    | root h => exact .root ((roots _).mp h)
    | step src h ih => exact .step ih ((outgoing _ src _).mp h)
  · intro h
    induction h with
    | root h => exact .root ((roots _).mpr h)
    | step _ h ih => exact .step ih ((outgoing _ ih _).mpr h)

end LinkResolve
