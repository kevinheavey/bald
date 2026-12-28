import VersionRules
import VersionDecisions

/-! Translated decisions of bald-version-script, after node lookup, literal
ranking and pattern matching. Keep the short circuits of the Rust caller. -/
open Aeneas Aeneas.Std Result
open VersionDecisions
namespace version_rules

def namedDecision (lld d anyLocal eg el g l sg sl : Bool) : Result Bool :=
  let anyNode := lld && d
  let global := !anyNode && eg
  let localHit := if anyNode then anyLocal else !global && el
  Aeneas.Std.bind (literal lld d global localHit) fun
  | some keep => ok keep
  | none => Aeneas.Std.bind (global_wins lld g sg) fun wins =>
    if wins then ok true else Aeneas.Std.bind (hidden sg l sl) fun h => ok (!h)

set_option maxHeartbeats 2000000 in
theorem named_ok (lld d a eg el g l sg sl : Bool) :
    namedDecision lld d a eg el g l sg sl = ok (exports lld d a eg el g l sg sl) := by
  cases lld <;> cases d <;> cases eg <;> cases el <;>
    simp [namedDecision,literal,exports]
  all_goals cases g <;> cases sg <;> cases l <;> cases sl <;> simp [global_wins,hidden]

def plainDecision (lld anon : Bool) (winner : Option Bool) (hasAt g l later sg sl laterStar : Bool) :
    Result Choice :=
  Aeneas.Std.bind (version_rules.exact lld anon winner hasAt) fun
  | .Global => ok .literal
  | .Local => ok .hide
  | .Base => ok .base
  | .Patterns => Aeneas.Std.bind (plain lld g l (lld && later)) fun
    | some keep => ok (if keep then .specific else .hide)
    | none => Aeneas.Std.bind (plain lld sg sl (lld && laterStar)) fun
      | some keep => ok (if keep then .star else .hide)
      | none => ok .fallback

set_option maxHeartbeats 2000000 in
theorem plain_ok (lld anon : Bool) (winner : Option Bool) (hasAt g l later sg sl laterStar : Bool) :
    plainDecision lld anon winner hasAt g l later sg sl laterStar =
      ok (classifyWith lld anon winner hasAt g l later sg sl laterStar) := by
  cases winner with
  | some b => cases lld <;> cases anon <;> cases b <;> simp [plainDecision,version_rules.exact,classifyWith,VersionDecisions.exact]
  | none =>
    cases lld <;> cases anon <;> cases hasAt <;> simp [plainDecision,version_rules.exact,classifyWith,VersionDecisions.exact] <;>
      cases g <;> cases l <;> cases later <;> simp [plain,patterns] <;>
        cases sg <;> cases sl <;> cases laterStar <;> simp

#print axioms named_ok
#print axioms plain_ok
end version_rules
