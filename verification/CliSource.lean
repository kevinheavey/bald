import CliOffers

/-! Trace the winning raw spelling to the original arguments. This holds
even when the scanner changes grammar and vetoes some of the selectors. -/
namespace CliChoice
open CliDriver CliGroups

variable {α : Type}

private theorem from_history (p : Plan α) (o : Origin) (fallback : Bool) (i : Nat)
    (a : Offer α) (mem : a ∈ history p o fallback i) :
    ∃ g j, (p.read g j).2 = some a := by
  by_cases go : i < p.limit
  · rw [history, dite_eq_left go] at mem
    dsimp only at mem
    let g := grammar o fallback false
    have step := p.progress (grammar o fallback false) i go
    cases h : (p.read g i).2.filter (accept p o fallback i) with
    | none =>
      simp only [g] at h
      rw [h] at mem
      exact from_history p o fallback (p.read g i).1 a mem
    | some b =>
      have present : (p.read g i).2 = some b := (Option.filter_eq_some_iff.mp h).1
      simp only [g] at h
      rw [h] at mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨g, i, present⟩
      · exact from_history p o b.pe (p.read g i).1 a rest
  · simp [history, go] at mem
termination_by p.limit - i
decreasing_by all_goals omega

theorem offered (p : Plan α) (o : Origin) (fallback : Bool) (v : α)
    (mem : v ∈ result o none (history p o fallback 0)) :
    ∃ g j a, (p.read g j).2 = some a ∧ v ∈ a.name := by
  let xs := history p o fallback 0
  let first := if o = .elf then xs.head? else xs.getLast?
  change v ∈ (match first with | none => none | some a => a.name) at mem
  cases h : first with
  | none => simp [h] at mem
  | some a =>
    have shown : a ∈ xs := by
      unfold first at h
      split at h
      · exact List.mem_of_mem_head? h
      · exact List.mem_of_mem_getLast? h
    obtain ⟨g, j, hit⟩ := from_history p o fallback 0 a shown
    exact ⟨g, j, a, hit, by simpa [h] using mem⟩

variable [DecidableEq α]

def ballot (names : Names α) (pe : α → Bool) (fallback : Bool) (word : String → α)
    (g : Grammar) (group : Group) : Option (Offer α) :=
  propose names pe fallback g (word group.head) (group.values.map word)

/-- A surviving value is either an actual argument accompanying a
separate selector or the value of a joined head in the original argv. -/
theorem source (names : Names α) (pe : α → Bool) (fallback : Bool) (word : String → α)
    (o : Origin) (ws : List String) (width : Grammar → Arity) (v : α)
    (mem : v ∈ result o none (history (ofArgs ws width (ballot names pe fallback word)) o fallback 0)) :
    (names.separate ∈ ws.map word ∧ v ∈ ws.map word) ∨
      ∃ x ∈ ws, v ∈ names.joined (word x) := by
  obtain ⟨g, j, a, offered, value⟩ := offered _ _ _ _ mem
  simp only [ofArgs, readGroup] at offered
  split at offered
  · contradiction
  · contradiction
  · rename_i x xs _ drop
    have head : x ∈ ws := List.mem_of_mem_drop (i := j) (by simp [drop])
    simp only [ballot, propose, raw] at offered
    split at offered
    · rename_i eq
      simp only [Option.map_some, Option.some.injEq] at offered
      subst a
      have found := List.mem_of_mem_head? value
      obtain ⟨s, taken, rfl⟩ := List.mem_map.mp found
      have occurs : s ∈ ws := by
        apply List.mem_of_mem_drop (i := j)
        rw [drop]
        exact List.mem_cons_of_mem x (List.mem_of_mem_take taken)
      exact .inl ⟨List.mem_map.mpr ⟨x, head, eq⟩, List.mem_map_of_mem occurs⟩
    · split at offered
      · contradiction
      · cases h : names.joined (word x) <;> simp [h] at offered
        subst a
        exact .inr ⟨x, head, by simpa [h] using value⟩

end CliChoice
