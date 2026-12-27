import DriverRefusalJoinedControls
import DriverRefusalReturnsWork
import Batteries.Tactic.OpenPrivate

/-! Finite work-list controls and execution of the same serial job with one
changed explicit global number. -/
open Aeneas Aeneas.Std Result bald_undefined_diagnose
namespace LinkReference.Equivalence.DriverRefusalReturns.Controls
open DriverProductionRefusal DriverPositiveDiag UndefinedCandidatesCases
open DriverRefusalJoined.Controls
open private trial from DriverRefusalJoinedControls
attribute [local instance] instCallsUnit_driverRefusalJoinedControls
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private def explicit (n : Std.U32) : Job Unit :=
  let j := trial false false
  { j with res := {j.res with undefined := alloc.vec.Vec.from [n] (by scalar_tac)} }

/-- Distinguish an invalid candidate read from a normally reported link error. -/
private def answer (j : Job Unit) : Option Bool :=
  match observe (some j) with
  | .returned (.error _) => some true
  | .returned (.ok _) => some false
  | _ => none

#guard answer (explicit 1#u32) == some true
#guard answer (trial true false) == some false
#guard match observe (some (explicit 6#u32)) with
  | .failed .arrayOutOfBounds => true
  | _ => false

private theorem onlyOne (weak : Bool) (k : Nat) (g : bald_resolve_types.Global (σ := Unit))
    (slot : (trial weak false).res.globals.val[k]? = some g) (no : ¬ Quiet g) :
    k = 1 ∧ g = global 0#u8 (if weak then 0#u32 else 3#u32) := by
  let strong := global 3#u8 0#u32
  have good : Quiet strong := fun h => False.elim ((by decide : (3#u8 : Std.U8) ≠ 0#u8) h)
  change [strong,global 0#u8 (if weak then 0#u32 else 3#u32),strong,strong,strong,strong][k]? =
    some g at slot
  match k with
  | 1 => exact ⟨rfl,(Option.some.inj slot).symm⟩
  | 0 | 2 | 3 | 4 | 5 =>
    have eq : strong = g := Option.some.inj slot
    exact False.elim (no (eq ▸ good))
  | k+6 => simp at slot

/-- Both ordinary and weak jobs pass the finite input check. The check
therefore does not prescribe the outcome of diagnosis. -/
theorem accepted (weak : Bool) : Work (trial weak false) := by
  constructor
  · intro id mem
    have eq : id = 1#u32 := List.mem_singleton.mp (show id ∈ [1#u32] from mem)
    subst id
    change 1 < 6
    decide
  · change [1,3,4,5].Nodup
    decide
  · intro k g slot no
    obtain ⟨rfl,rfl⟩ := onlyOne weak k g slot no
    exact ⟨rfl,rfl,fun i x atX notQuiet => (onlyOne weak i x atX notQuiet).1⟩

/-- Index six is outside the array. Three is in range but repeats a
global that the tail walk visits. -/
theorem rejected : ¬ Work (explicit 6#u32) ∧ ¬ Work (explicit 3#u32) := by
  constructor
  · intro work
    have bad := work.valid 6#u32 (show 6#u32 ∈ [6#u32] from List.mem_cons_self)
    exact (Nat.lt_irrefl 6) bad
  · intro work
    have bad : [3,3,4,5].Nodup := work.unique
    exact (by decide : ¬ [3,3,4,5].Nodup) bad

#print axioms accepted
#print axioms rejected

end LinkReference.Equivalence.DriverRefusalReturns.Controls
