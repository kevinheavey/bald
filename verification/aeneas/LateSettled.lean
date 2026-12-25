import SeedNeeds

/-! When the drain drops a queued reference without loading a member. A
reference that comes after its provider's archive, or from a linker script,
needs nothing more once any loaded file defines the name. Other references
were queued because nothing defined the name, so they stay. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open LinkResolve (Object Demand Served)
namespace LateSettled
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open SeedNeeds

theorem target_exact (e : Entry) : ∃ u, e.target = ok u := by
  unfold bald_resolve_extract_queue.QueueEntry.target
  generalize core.option.Option.unwrap_or e.member e.fallback = m
  obtain ⟨⟨x,hx⟩⟩ := m
  have pos : 1 ≤ x.val := by
    rcases Nat.eq_zero_or_pos x.val with h | h
    · exact (hx (by scalar_tac)).elim
    · exact h
  obtain ⟨y,sub,wrap,_⟩ := Straight.minus32 x 1#u32 pos
  refine ⟨UScalar.cast .Usize y,?_⟩
  refine (Straight.pass (x := (⟨⟨x,hx⟩⟩ : bald_resolve_lazy_providers.MemberIndex)) rfl _).trans ?_
  unfold bald_resolve_lazy_providers.MemberIndex.index
  simp only [core.num.nonzero.NonZero.get,bind_ok]
  first | exact Straight.pass sub _ | exact Straight.pass (congrArg ok wrap) _

/-- No default version of a name (`foo@@V`) is involved. -/
theorem open_ {t : Table} (plain : t.default_guards.entries = []) (e : bald_resolve_lazy_table.EntryRef) (m : Std.Usize) :
    t.default_blocked e m = ok false := by
  unfold bald_resolve_lazy_table.LazyTable.default_blocked
  exact (Straight.pass (x := true) (by simp [std.collections.hash.map.HashMap.is_empty,plain]) _).trans rfl

theorem defined_exact (n : Nat) (small : n ≤ 3) : (state n).is_defined = ok (decide (1 ≤ n)) := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  unfold bald_resolve_lazy_table.Definition.is_defined
  rcases this with h | h | h | h <;> subst h <;> simp [differs,state]

theorem settled_exact {t : Table} {e : Entry} {live : List Object} {d : Demand} (records : Records t e live d.ref.key)
    (plain : t.default_guards.entries = []) (ordinary : d.upgrade = false) (kind : e.upgrade_common = false) (visible : e.local = false ∨ Unshared t e.entry) :
    ∃ b, e.settled t = ok b ∧
      (b = true ↔ e.blocked = true ∨ ((e.after_provider = true ∨ e.expression = true) ∧ Served live d)) := by
  have both := (state_exact records).2
  have small := strongest_le live d.ref.key
  have known : bald_resolve_extract_queue.QueueEntry.definition_state e t = ok (state (strongest live d.ref.key)) := by
    unfold bald_resolve_extract_queue.QueueEntry.definition_state
    by_cases l : e.local = true
    · rw [l]
      exact regular_exact records (visible.resolve_left (by simp [l]))
    · rw [kind,Bool.eq_false_iff.mpr l]
      exact both
  obtain ⟨u,target⟩ := target_exact e
  have serve := served_iff live d
  rw [ordinary] at serve
  refine ⟨e.blocked || ((e.after_provider || e.expression) && decide (1 ≤ strongest live d.ref.key)),?_,?_⟩
  · unfold bald_resolve_extract_queue.QueueEntry.settled
    refine (Straight.pass known _).trans ?_
    by_cases b : e.blocked = true
    · rw [ite_eq_left b,b]; rfl
    · rw [ite_eq_right b]
      refine (Straight.pass target _).trans ((Straight.pass (open_ plain _ u) _).trans ?_)
      rw [Bool.eq_false_iff.mpr b]
      rw [ite_eq_right (by decide)]
      by_cases a : e.after_provider = true
      · rw [ite_eq_left a,a]; simpa using defined_exact _ small
      · rw [ite_eq_right a,Bool.eq_false_iff.mpr a]
        by_cases x : e.expression = true
        · rw [ite_eq_left x,x]; simpa using defined_exact _ small
        · rw [ite_eq_right x,Bool.eq_false_iff.mpr x]; rfl
  · rw [serve]
    simp

#print axioms settled_exact
end LateSettled
