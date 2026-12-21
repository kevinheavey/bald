import DynScriptIndex

/-! Resolve DISCARD in input-rule order. A later catch-all cannot
remove an input already claimed by a named output. -/
namespace Relr.Dynamic.Script

inductive OrphanPolicy where
  | place | warn | error | discard
  deriving Repr, DecidableEq

def dropping (c : Command) := c.assignment.isNone && c.name == "/DISCARD/"

def first (cs : List Command) (x : Merge.Input) :=
  cs.find? fun c => claims c x

def excluded (policy : Option OrphanPolicy) (cs : List Command) (x : Merge.Input) :=
  match first cs x with
  | some c => dropping c
  | none => policy == some OrphanPolicy.discard

def omissions (policy : Option OrphanPolicy) (cs : List Command) (xs : List Merge.Input) :=
  if policy == some OrphanPolicy.discard || cs.any dropping then xs.filter (excluded policy cs) else []

theorem excluded_iff {policy cs xs x} :
    x ∈ omissions policy cs xs ↔ x ∈ xs ∧
      ((∃ c, first cs x = some c ∧ dropping c) ∨
       (first cs x = none ∧ policy = some OrphanPolicy.discard)) := by
  have iff : x ∈ omissions policy cs xs ↔ x ∈ xs ∧ excluded policy cs x := by
    unfold omissions
    split
    · exact List.mem_filter
    · rename_i neg
      simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true,not_or,not_exists] at neg
      simp only [List.not_mem_nil, false_iff]
      rintro ⟨_,test⟩
      unfold excluded at test
      split at test
      · rename_i c hit
        exact neg.2 c ⟨List.mem_of_find?_eq_some hit,test⟩
      · exact neg.1 (by simpa using test)
  rw [iff]
  cases h : first cs x <;> simp [excluded,h]

/-- Distinguish a real script rejection from a section that has no rule. -/
theorem orphan_iff (cs : List Command) (x : Merge.Input) :
    first cs x = none ↔ ∀ c ∈ cs, ∀ a ∈ c.body, accepts x a = false := by
  simp [first,List.find?_eq_none,claims,← Bool.not_eq_true]

end Relr.Dynamic.Script
