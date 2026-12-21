import RuntimeGate

/-! In isolation the GC and section checks supply the default table
directly. Their verdict agrees with the path through the interfaces. -/
open Aeneas Aeneas.Std Result kind kind.policy_input link
open Wasm.Kind Wasm.Kind.Link
namespace Wasm.Runtime

def single : ThreadRequests := ⟨false,false⟩
def plain : table.Configured := .Ready (.Defined false false)

def validateDefault (q : Requests) (g : Option Bool) (s : Strip) (z : Bool) :
    Result Verdict := do
  let pair ← defaults none z g
  prepare {pair.1 with strip := s} q pair.2

theorem defaultCheck (q : Requests) (g : Option Bool) (s : Strip) (z : Bool) :
    validateDefault q g s z = ok (if invalid q single g s z
      then .Err ⟨inputs single g s z,q,false⟩
      else .Ok ⟨mode q,active q g,(entry q).map .Borrowed,sections s z,.Defined false false⟩) := by
  have base : defaults none z g = ok (inputs single g .None z,plain) := by
    simp [defaults,inputs,single,plain,LinkOptions.Insts.CoreDefaultDefault.default,
      Strip.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,
      core.option.Option.Insts.CoreDefaultDefault.default,table.Policy.Insts.CoreDefaultDefault.default]
  rw [validateDefault,base,bind_ok]
  change prepare (inputs single g s z) q plain = _
  have check : reject (inputs single g s z) q plain = invalid q single g s z :=
    checks q single g s z
  rw [Link.validate,verdict,check]
  cases h : invalid q single g s z with
  | true => rfl
  | false =>
    rw [enabled q single g s z h]
    simp [Link.select,inputs,plain,policyOf]

theorem collectionErrors (q : Requests) (g : Option Bool) :
    invalid q single g .None false =
      ((q.pie && (q.relocatable || q.shared)) || (q.relocatable && g == some true)) := by
  simp [invalid,single]

def stripping (stripAll debugOnly : Bool) :=
  if stripAll then Strip.All else if debugOnly then .Debug else .None

theorem stripErrors (rel stripAll debugOnly z : Bool) :
    (if debugOnly then kind.debug (if stripAll then .All else .None)
      else ok (if stripAll then .All else .None)) = ok (stripping stripAll debugOnly) ∧
    invalid ⟨rel,false,false⟩ single none (stripping stripAll debugOnly) z =
      (z && (rel || !(stripAll || debugOnly))) := by
  cases stripAll <;> cases debugOnly <;> cases z <;> cases rel <;>
    simp [invalid,single,alsoDebug,all,keeps,stripping]

#print axioms defaultCheck
#print axioms collectionErrors
#print axioms stripErrors
end Wasm.Runtime
