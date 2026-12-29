import DriverSavedCursorData
import DriverSavedCursorStepsBase

/-! Interpret the unique normal callback words on Rest.first and
Rest.undefined. Other fields and effects remain foreign. Only bind sees
the extended vector, as the input to classify. -/
open Aeneas Aeneas.Std Result Control_bald_resolve_run
namespace LinkReference.Equivalence.DriverSavedCursor
open DriverRefusalWork bald_resolve_assign
open private unbind equal from OrderedNames
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def exec (words : Option (List (List Step))) (s : Fields) (n : Nat) : Result Fields :=
  match words with
  | some [[]] => ok s
  | some [[.reset]] => ok { s with first := n }
  | some [[.extend,.pendingDefault,.classify]] => extend s n
  | _ => fail .panic

variable {σ O : Type} [Foreign σ]

structure State (O : Type) where
  core : O
  fields : Fields

structure ForeignSteps (σ O : Type) [Foreign σ] where
  other : order.Others (σ := σ) O
  classify : alloc.vec.Vec Std.U32 → order.Others (σ := σ) O

def hooks (f : ForeignSteps σ O) : order.Others (σ := σ) (State O) where
  target_bounds s sh gs xs := do
    let t ← exec (steps fn_target frameView) s.fields gs.val.length
    let (a,b,c,d) ← f.other.target_bounds s.core sh gs xs
    ok (a,b,⟨c,t⟩,d)
  before_numbers s arena sh gs v := do
    let t ← exec (steps fn_reset resetView) s.fields gs.val.length
    let (a,b,c,d,e) ← f.other.before_numbers s.core arena sh gs v
    ok (a,b,c,⟨d,t⟩,e)
  before_forced s arena sh gs v := do
    let t ← exec (steps fn_before frameView) s.fields gs.val.length
    let (a,b,c,d,e) ← f.other.before_forced s.core arena sh gs v
    ok (a,b,c,⟨d,t⟩,e)
  after_forced s arena sh gs v := do
    let t ← exec (steps fn_after frameView) s.fields gs.val.length
    let (a,b,c,d,e) ← f.other.after_forced s.core arena sh gs v
    ok (a,b,c,⟨d,t⟩,e)
  bind s sh gs v := do
    let t ← exec (steps fn_bind bindView) s.fields gs.val.length
    let (a,b,c,d) ← (f.classify t.undefined).bind s.core sh gs v
    ok (a,b,⟨c,t⟩,d)
  «alias» s sh gs v xs := do
    let t ← exec (steps fn_aliases frameView) s.fields gs.val.length
    let (a,b,c,d) ← f.other.alias s.core sh gs v xs
    ok (a,b,⟨c,t⟩,d)

def cursor (f : ForeignSteps σ O) : Cursor (hooks f) where
  first s := s.fields.first
  ids s := s.fields.ids
  target := by
    intro s _ _ _ r ran
    simp only [hooks,targetSteps,exec,bind_ok] at ran
    obtain ⟨⟨a,b,c,d⟩,_,h⟩ := unbind ran
    cases equal h
    rfl
  reset := by
    intro s _ _ _ _ r ran
    simp only [hooks,resetSteps,exec,bind_ok] at ran
    obtain ⟨⟨a,b,c,d,e⟩,_,h⟩ := unbind ran
    cases equal h
    exact ⟨rfl,rfl⟩
  before := by
    intro s _ _ _ _ r ran
    simp only [hooks,beforeSteps,exec,bind_ok] at ran
    obtain ⟨⟨a,b,c,d,e⟩,_,h⟩ := unbind ran
    cases equal h
    exact ⟨rfl,rfl⟩
  after := by
    intro s _ _ _ _ r ran
    simp only [hooks,afterSteps,exec,bind_ok] at ran
    obtain ⟨⟨a,b,c,d,e⟩,_,h⟩ := unbind ran
    cases equal h
    exact ⟨rfl,rfl⟩
  bind := by
    intro s _ _ _ r ran
    simp only [hooks,bindSteps,exec] at ran
    obtain ⟨t,added,ran⟩ := unbind ran
    obtain ⟨⟨a,b,c,d⟩,_,h⟩ := unbind ran
    cases equal h
    exact appended added
  aliases := by
    intro s _ _ _ _ r ran
    simp only [hooks,aliasesSteps,exec,bind_ok] at ran
    obtain ⟨⟨a,b,c,d⟩,_,h⟩ := unbind ran
    cases equal h
    rfl

/-- At the post-bounds length, all original IDs survive and no synthetic
ID is appended. This also proves that the range checks can succeed. -/
theorem resetBind (s : Fields) (n : Nat) :
    (do
      let t ← exec (steps fn_reset resetView) s n
      exec (steps fn_bind bindView) t n) = ok { s with first := n } := by
  rw [resetSteps,bindSteps]
  simp only [exec,bind_ok]
  exact empty { s with first := n }

#print axioms cursor
#print axioms resetBind
end LinkReference.Equivalence.DriverSavedCursor
