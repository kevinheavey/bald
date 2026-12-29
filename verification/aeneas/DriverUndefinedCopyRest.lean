import DriverProductionEligibilityTables
import DriverSavedCursorStepsBase
import Batteries.Tactic.OpenPrivate

/-! A projection of the GNU Rest callbacks for arbitrary numbers and
forced names. Keep the actual vector, including stale entries. Only the
classifier sees it. The foreign state cannot replace it on return.
Use the normal callback words checked in DriverSavedCursorSteps. -/
open Aeneas Aeneas.Std Result Control_bald_resolve_run
open LinkReference.Equivalence.DriverSavedCursor
open bald_resolve_assign
open private unbind equal from OrderedNames
namespace DriverUndefinedCopy
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

abbrev Ids := alloc.vec.Vec Std.U32

structure Rest (O : Type) where
  core : O
  first : Nat
  undefined : Ids

def ids (v : Ids) := v.val.map (·.val)

/-- The range is checked before casting, even in the unchecked build. -/
def extend (v : Ids) (first stop : Nat) : Result Ids :=
  let xs := List.range' first (stop - first)
  if h : ∀ i ∈ xs, i < 2^32 then
    let more : List Std.U32 := xs.pmap (fun i hi => UScalar.ofNatCore i hi) h
    if room : (v.val ++ more).length ≤ Usize.max then
      ok (alloc.vec.Vec.from (v.val ++ more) room)
    else fail .panic
  else fail .panic

theorem appended {v w : Ids} {first stop : Nat} (ran : extend v first stop = ok w) :
    ids w = ids v ++ List.range' first (stop - first) := by
  unfold extend at ran
  dsimp only at ran
  split at ran
  · split at ran
    · simp only [ok.injEq] at ran; subst w
      simp [ids,List.map_pmap,UScalar.ofNatCore_val_eq]
    · simp at ran
  · simp at ran

variable {σ O : Type} [Foreign σ]

/-- Lift calls on the remaining fields. After the reset, the installer
and alias calls can change their own state but have no cursor access. -/
structure CallsOn (σ O : Type) [Foreign σ] where
  other : order.Others (σ := σ) O
  classify : Ids → order.Others (σ := σ) O

def hooks (f : CallsOn σ O) : order.Others (σ := σ) (Rest O) where
  target_bounds s sh gs xs := do
    let (a,b,c,d) ← f.other.target_bounds s.core sh gs xs
    ok (a,b,{ s with core := c },d)
  before_numbers s arena sh gs v :=
    match steps fn_reset resetView with
    | some [[.reset]] => do
      let (a,b,c,d,e) ← f.other.before_numbers s.core arena sh gs v
      ok (a,b,c,⟨d,gs.val.length,s.undefined⟩,e)
    | _ => fail .panic
  before_forced s arena sh gs v := do
    let (a,b,c,d,e) ← f.other.before_forced s.core arena sh gs v
    ok (a,b,c,{ s with core := d },e)
  after_forced s arena sh gs v := do
    let (a,b,c,d,e) ← f.other.after_forced s.core arena sh gs v
    ok (a,b,c,{ s with core := d },e)
  bind s sh gs v :=
    match steps fn_bind bindView with
    | some [[.extend,.pendingDefault,.classify]] => do
      let w ← extend s.undefined s.first gs.val.length
      let (a,b,c,d) ← (f.classify w).bind s.core sh gs v
      ok (a,b,⟨c,s.first,w⟩,d)
    | _ => fail .panic
  «alias» s sh gs v xs := do
    let (a,b,c,d) ← f.other.alias s.core sh gs v xs
    ok (a,b,{ s with core := c },d)

variable {f : CallsOn σ O} [Calls σ]

theorem gathered {sh gs keys wanted s xs sh' gs' s'}
    (run : order.take_bounds (hooks f) sh gs keys wanted s = ok (xs,sh',gs',s')) :
    s'.undefined = s.undefined := by
  unfold order.take_bounds at run
  cases wanted
  · simp only [Bool.false_eq_true,ite_false] at run
    cases equal run; rfl
  · simp only [ite_true] at run
    obtain ⟨⟨_,_,_⟩,_,run⟩ := unbind run
    simp only [uncurry] at run
    obtain ⟨⟨_,_,_,_⟩,other,run⟩ := unbind run
    simp only [uncurry] at run
    cases equal run
    simp only [hooks] at other
    obtain ⟨⟨_,_,_,_⟩,_,h⟩ := unbind other
    cases equal h
    rfl

#print axioms appended
#print axioms gathered
end DriverUndefinedCopy
