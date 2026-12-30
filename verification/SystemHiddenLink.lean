import SystemExampleHidden
import SystemObjectsLink
import SystemLinkOnceProofs

/-! A link with --allow-multiple-definition of two objects that define `f`. It is hidden in the second one. -/
namespace SystemHiddenLink
open SystemLink LinkEvaluate LinkShared
open SystemObjectsLink (two)
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

noncomputable def hidden := SystemExample.Hidden.c
theorem machine : hidden.machine = .x86 := rfl

def request : Request := {multiple := true}
noncomputable def run : CoreLink.Result Choosing := do
  let c ← request.begin_
  let c ← c.load (.object two true (two.summary {}))
  c.load (.object hidden true (hidden.summary {}))
noncomputable def chosen : Choosing := run.toOption.getD {}

section
attribute [local cbv_eval] Std.HashSet.contains_insert Std.HashSet.contains_emptyWithCapacity Std.HashSet.isEmpty_emptyWithCapacity Std.HashSet.isEmpty_insert
  Std.HashMap.getElem?_insert Std.HashMap.getElem?_emptyWithCapacity Std.HashMap.contains_insert Std.HashMap.contains_emptyWithCapacity
theorem loads : run.toOption.isSome = true := by cbv
theorem settings : chosen.multiple = true := by cbv
/-- The Lean linker doesn't listen to the definition that loses. -/
theorem seen : noted (Resolved.notes chosen []) "f" = 0 := by cbv
theorem shown : (chosen.files.toList.map (·.withheld)) = [false,false] := by cbv
end

theorem history : ∃ x y l m, chosen.History request.base [] [.object two x l,.object hidden y m] ∧ chosen.Once false ∧ (∀ n, l.contains n = false) ∧ ∀ n, m.contains n = false := by
  obtain ⟨c,ran⟩ : ∃ c, run = .ok c := by
    have := loads
    cases h : run with
    | error => rw [h] at this; cases this
    | ok c => exact ⟨c,rfl⟩
  have is : chosen = c := by rw [chosen,ran]; rfl
  rw [is]
  unfold run at ran
  obtain ⟨c0,r0,ran⟩ := CoreLink.bind_ok.mp ran
  obtain ⟨c1,r1,r2⟩ := CoreLink.bind_ok.mp ran
  have h0 := (Request.begin_history r0).1
  obtain ⟨e1,i1,h1,_⟩ := Choosing.load_history h0 (supplied := {}) (x := .object two true (two.summary {})) rfl r1
  obtain ⟨e2,i2,h2,_⟩ := Choosing.load_history h1 (supplied := {}) (x := .object hidden true (hidden.summary {})) rfl r2
  cases e1 with
  | shared => cases i1
  | object o x l =>
  cases i1
  cases e2 with
  | shared => cases i2
  | object o y m =>
  cases i2
  have none_ : ∀ {b : ObjectFile} {d : Std.HashSet Nat} {seen}, b.comdats = [] → (∀ n, n ∈ d ↔ Choosing.Lost seen b.comdats n) → ∀ n, d.contains n = false := by
    intro b d seen empty is n
    refine Bool.eq_false_iff.mpr fun yes => ?_
    obtain ⟨before,g,after,split,_⟩ := (is n).mp (Std.HashSet.contains_iff_mem.mp yes)
    rw [empty] at split
    simp at split
  obtain ⟨tidy1,lost1⟩ := h2.groups [] two x l _ rfl
  obtain ⟨tidy2,lost2⟩ := h2.groups [.object two x l] hidden y m [] rfl
  exact ⟨x,y,l,m,h2,((Request.begin_once r0).load r1).load r2,none_ (by cases tidy1; rfl) lost1,none_ (by cases tidy2; rfl) lost2⟩

theorem sorted (x l y m) : Sorted request.base [.object two x l,.object hidden y m] :=
  ⟨fun o ho => by simp only [Request.base,List.mem_toArray,List.mem_map] at ho; obtain ⟨_,_,rfl⟩ := ho; rfl,fun _ _ mem => by simp at mem⟩

#print axioms history
#print axioms seen
end SystemHiddenLink
