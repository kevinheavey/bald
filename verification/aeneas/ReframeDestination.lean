import ReframeDelta
import ReframeField

/-! The section start has priority even in a code section. An explicit
field in code suppresses fallback, including when its body is absent. -/
open Aeneas Aeneas.Std Result reframe
namespace Wasm.Reframe

def destination (m : Layout) (q : OldOffset) (s : Section) : Option Nat :=
  if q.val = s.old.start.val then some s.new.start.val
  else if !s.code then payload s q
  else match exactKey m.fields.entries q with
       | some f => (exactKey m.bodies.entries f.body).bind fun b => fieldPosition m b f
       | none => fallback m q

-- The continuation shared by each way of selecting a section. The
-- final proof matches it against all four arms of Layout.offset.
def translate (sub : Minus) (m : Layout) (q : OldOffset) (s : Section) :
    Result (Option NewOffset) := do
  let b ← OldOffset.Insts.CoreCmpPartialEqOldOffset.eq q s.old.start
  if b then ok (some s.new.start)
  else if s.code then
    let f ← m.field q
    match f with
    | none => viaBody sub m q
    | some f => fieldOffset m f
  else dataOffset s q

theorem translate_eq {sub : Minus} (law : Exact sub) {m : Layout} (maps : Maps m)
    (fits : Fits m) (q : OldOffset) (s : Section) :
    translate sub m q s ⦃ v => v.map UScalar.val = destination m q s ⦄ := by
  simp only [translate,OldOffset.Insts.CoreCmpPartialEqOldOffset.eq,bind_ok,decide_eq_true_eq]
  by_cases same : q = s.old.start
  · simp [same,destination]
  have diff : q.val ≠ s.old.start.val := fun e => same (UScalar.eq_of_val_eq e)
  cases code : s.code with
  | false => simp only [same,code,Bool.false_eq_true,ite_false,dataOffset_eq,WP.spec_ok,destination,diff,Bool.not_false,
      ite_true,move]
  | true =>
    simp only [same,code,ite_false,ite_true,destination,diff,Bool.not_true,
      Bool.false_eq_true,lookupField maps,bind_ok]
    cases exactKey m.fields.entries q with
    | none => exact viaPrevious law maps fits q
    | some f => exact fieldOffset_eq maps f

def answer (m : Layout) (q : OldOffset) :=
  (m.sections.val.find? (hit q)).bind (destination m q)

def applyTo (sub : Minus) (m : Layout) (q : OldOffset) (o : Option Section) :
    Result (Option NewOffset) := do
  let next ← core.option.Try.branch o
  match next with
  | core.ops.control_flow.ControlFlow.Continue s => translate sub m q s
  | core.ops.control_flow.ControlFlow.Break e => core.option.FromResidual.from_residual NewOffset e

theorem applyTo_eq {sub : Minus} (law : Exact sub) {m : Layout} (maps : Maps m)
    (fits : Fits m) (q : OldOffset) (o : Option Section)
    (same : o = m.sections.val.find? (hit q)) :
    applyTo sub m q o ⦃ v => v.map UScalar.val = answer m q ⦄ := by
  rw [answer,← same]
  cases o with
  | none => simp [applyTo,core.option.Try.branch,core.option.FromResidual.from_residual]
  | some s =>
    simp only [applyTo,core.option.Try.branch,bind_ok,Option.bind_some]
    exact translate_eq law maps fits q s

#print axioms translate_eq

end Wasm.Reframe
