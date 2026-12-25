import LateSettled
import MemberReference

/-! Whether the drain loads a member for an ordinary reference: it does so
unless the reference is settled or its provider is loaded. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open LinkResolve (Object Demand Served)
namespace DrainChoice

open SeedNeeds (Table Entry Records state strongest strongest_le state_exact served_iff)
open ProviderPick (number)

theorem same_exact (a b : SeedNeeds.State) :
    bald_resolve_lazy_table.Definition.Insts.CoreCmpPartialEqDefinition.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> rfl

/-- A name of a loaded member needs a provider if no loaded file serves it. -/
theorem unmet_exact {F : Type} (inst : core.ops.function.FnOnce F Unit Bool) (hidden : F) {t : Table} {e : Entry}
    {live : List Object} {d : Demand} (records : Records t e live d.ref.key) (ordinary : d.upgrade = false)
    (own : SeedNeeds.Unshared t e.entry ∨ inst.call_once hidden () = ok false) :
    ∃ b, bald_resolve_lazy_table.EntryRef.unmet inst e.entry t hidden = ok b ∧ (b = true ↔ ¬Served live d) := by
  obtain ⟨⟨r,s,here,most_,regular⟩,both⟩ := state_exact records
  have small := strongest_le live d.ref.key
  have serve := served_iff live d
  rw [ordinary] at serve
  have zero : state (strongest live d.ref.key) = .None ↔ strongest live d.ref.key = 0 := by
    have : strongest live d.ref.key = 0 ∨ strongest live d.ref.key = 1 ∨ strongest live d.ref.key = 2 ∨ strongest live d.ref.key = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> simp [state]
  refine ⟨decide (state (strongest live d.ref.key) = .None),?_,?_⟩
  · unfold bald_resolve_lazy_table.EntryRef.unmet
    refine (Straight.pass both _).trans ((Straight.pass (same_exact _ _) _).trans ?_)
    by_cases h : state (strongest live d.ref.key) = .None
    · simp [h]
    · have again : bald_resolve_lazy_table.EntryRef.regular_state ⟨e.entry.ordinal,()⟩ t = ok (state r) := regular
      rcases own with own | shown
      · rw [own r s here,Nat.max_eq_left (Nat.zero_le _)] at most_
        simp [h,again,same_exact,most_]
      · simp only [h,again,same_exact,shown,bind_ok]
        by_cases z : state r = .None <;> simp [z]
  · rw [decide_eq_true_eq,zero,serve]
    simp

/-- An ordinary reference loads its provider exactly if it is not settled
and the provider is not loaded. -/
theorem wanted_exact {t : Table} {e : Entry} {live : List Object} {d : Demand} (records : Records t e live d.ref.key)
    (plain : t.default_guards.entries = []) (ordinary : d.upgrade = false) (kind : e.upgrade_common = false) (visible : e.local = false ∨ SeedNeeds.Unshared t e.entry)
    {m : MemberReference.Member} (target : e.member = some m) (loaded : Slice Bool) (inside : number m < loaded.val.length) :
    ∃ res, e.wanted t loaded = ok res ∧ (res = none ∨ ∃ i, res = some i ∧ i.val = number m) ∧
      (res = none ↔ (e.blocked = true ∨ ((e.after_provider = true ∨ e.expression = true) ∧ Served live d)) ∨
        loaded.val[number m]? = some true) := by
  obtain ⟨b,settled,why⟩ := LateSettled.settled_exact records plain ordinary kind visible
  obtain ⟨i,index,ei⟩ := ProviderPick.index_exact m
  obtain ⟨l,look,el⟩ := Straight.result (Slice.index_usize_spec loaded i (by rw [ei]; exact inside))
  have here : loaded.val[number m]? = some l := by rw [← ei,el]; exact List.getElem?_eq_getElem _
  unfold bald_resolve_extract_queue.QueueEntry.wanted
  cases b with
  | true =>
    exact ⟨none,Straight.pass settled _,.inl rfl,by simp [why.mp rfl]⟩
  | false =>
    have no : ¬(e.blocked = true ∨ ((e.after_provider = true ∨ e.expression = true) ∧ Served live d)) := fun h => by
      cases why.mpr h
    refine ⟨if l = true then none else some i,?_,?_,?_⟩
    · refine (Straight.pass settled _).trans ?_
      simp only [Bool.false_eq_true,ite_false]
      rw [target]
      refine (Straight.pass (x := core.ops.control_flow.ControlFlow.Continue m) rfl _).trans ?_
      refine (Straight.pass index _).trans ((Straight.pass look _).trans ?_)
      cases l <;> rfl
    · cases l
      · exact .inr ⟨i,rfl,ei⟩
      · exact .inl rfl
    · rw [here]
      cases l <;> simp [no]

/-- With one provider for the name, the drain drops the reference exactly
if a loaded file serves it. The first assumption says that a loaded provider
serves the demand, the second that no other file in an archive does. This is
the choice of a `Queued` run of the reference. -/
theorem choice_exact {t : Table} {e : Entry} {live : List Object} {d : Demand} (records : Records t e live d.ref.key)
    (plain : t.default_guards.entries = []) (ordinary : d.upgrade = false) (kind : e.upgrade_common = false) (visible : e.local = false ∨ SeedNeeds.Unshared t e.entry)
    (free : e.blocked = false) {m : MemberReference.Member} (target : e.member = some m) (loaded : Slice Bool)
    (inside : number m < loaded.val.length) (serves : loaded.val[number m]? = some true → Served live d)
    (sole : Served live d → loaded.val[number m]? = some true) :
    ∃ res, e.wanted t loaded = ok res ∧ (res = none ∨ ∃ i, res = some i ∧ i.val = number m) ∧ (res = none ↔ Served live d) := by
  obtain ⟨res,run,shape,why⟩ := wanted_exact records plain ordinary kind visible target loaded inside
  refine ⟨res,run,shape,why.trans ⟨?_,fun h => .inr (sole h)⟩⟩
  rintro ((h | h) | h)
  · rw [free] at h; cases h
  · exact h.2
  · exact serves h

#print axioms choice_exact
#print axioms unmet_exact
#print axioms wanted_exact
end DrainChoice
