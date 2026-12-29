import MachoLinkHintAreas

/-! What carried-out hints leave alone, and which words the claim about them looks at. -/
namespace MachoLink.Meaning

/-- `Loosened` is only about the instructions that hints name. -/
theorem Loosened.congr {cell hints a want have_ skipped} {want' new : Nat → Nat} (h : Loosened cell hints a want have_ skipped)
    (same : ∀ g ∈ hints, ∀ o ∈ g.2, want' o = want o ∧ new o = have_ o) : Loosened cell hints a want' new skipped := by
  have back : ∀ g ∈ hints, ∀ o ∈ g.2, before skipped new o = before skipped have_ o := fun g hg o ho => by
    unfold before; rw [(same g hg o ho).2]
  refine ⟨fun g hg no => ?_,fun g hg o ho alone => ?_,fun s hs => ?_⟩
  · have words : ∀ {u v : Nat → Nat}, (∀ o ∈ g.2, u o = v o) → (g.2.map fun o => (a+o,u o)) = g.2.map fun o => (a+o,v o) :=
      fun eq => List.map_congr_left fun o ho => by rw [eq o ho]
    rcases h.groups g hg no with id | alike
    · exact .inl fun o ho => by rw [back g hg o ho,(same g hg o ho).1,id o ho]
    · refine .inr ?_
      rw [words (back g hg),words fun o ho => (same g hg o ho).1]
      exact alike
  · rw [back g hg o ho,(same g hg o ho).1]; exact h.others g hg o ho alone
  · obtain ⟨gone,g,hg,page,last,first,hf,repeats⟩ := h.skips s hs
    have mem := List.mem_of_getLast? last
    refine ⟨(same g hg _ mem).2.trans gone,g,hg,page,last,first,hf,?_⟩
    simpa only [Repeats,back g hg _ mem,back g hg _ hf] using repeats

/-- Instructions that no hint names stay. -/
theorem Acts.others {cell areas} : ∀ {hs : List (Nat × List Nat)} {now new : Nat → Nat}, Acts cell areas hs now new →
    ∀ a, (∀ h ∈ hs, a ∉ h.2) → new a = now a
  | [], _, _, .none, _, _ => rfl
  | h :: _, _, _, .more act rest, a, out => by
    refine (Acts.others rest a fun g hg => out g (List.mem_cons_of_mem _ hg)).trans ?_
    have here := out h List.mem_cons_self
    cases act with
    | keep => rfl
    | group _ _ _ same => exact same a here
    | page _ _ _ _ is _ _ _ _ _ _ same => exact same a fun e => here (by simp [is,e])

end MachoLink.Meaning
