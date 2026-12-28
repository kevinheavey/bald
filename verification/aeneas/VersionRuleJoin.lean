import VersionRuleProofs
import VersionLocalize

/-! Connect the extracted decisions to the reference's actual localization
map. The spelling comes from the owner, not necessarily from the lookup key.
Only the finite rule family of VersionRuleMatrix is claimed here. -/
namespace SystemLink.VersionRules
open VersionDecisions

theorem named_row {r t : Resolved} {o : Options} {k : Nat} {x : Global}
    (lld eg el g l sg sl later d : Bool)
    (rules : o.versions = script lld eg el g l sg sl later)
    (run : r.localize o = .ok t) (key : r.globals[k]? = some x) (own : x.own = true)
    (spelling : written r x = if d then "n@@V" else "n@V") :
    ∃ keep, version_rules.namedDecision lld d el eg el g l sg sl = .ok keep ∧
      t.globals[k]? = some (if keep then x else {x with visibility := strict x.visibility 2}) := by
  refine ⟨_,version_rules.named_ok ..,?_⟩
  rw [row (by rw [rules]; rfl) run key,revise,rules,spelling,named]
  cases exports lld d el eg el g l sg sl <;> simp [own]

theorem plain_row {r t : Resolved} {o : Options} {k : Nat} {x : Global}
    (lld eg el g l sg sl later : Bool)
    (rules : o.versions = script lld eg el g l sg sl later)
    (run : r.localize o = .ok t) (key : r.globals[k]? = some x) (own : x.own = true)
    (spelling : written r x = "n") :
    ∃ c, version_rules.plainDecision lld false (if eg then some false else if el then some true else none)
      false g (l || later) later sg sl false = .ok c ∧
      t.globals[k]? = some (if c = .hide then {x with visibility := strict x.visibility 2} else x) := by
  refine ⟨_,version_rules.plain_ok ..,?_⟩
  rw [row (by rw [rules]; rfl) run key,revise,rules,spelling,plain]
  simp [own]

#print axioms named_row
#print axioms plain_row
end SystemLink.VersionRules
