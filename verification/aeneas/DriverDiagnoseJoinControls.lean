import DriverDiagnoseJoin
import DriverDiagClosedControls
import DriverQuietRequiredControls
import Batteries.Tactic.OpenPrivate

/-! Exercise the joined value path on decoded PC32 inputs. These are
witnesses for the call contracts, not implementations of alias selection. -/
namespace LinkReference.Equivalence.DriverDiagnoseJoin.Controls
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverProductionRefusal DriverResolutionState DriverDiagClosed.Controls
open private job home walk from DriverDiagClosedControls
open private elf rooted from DriverQuietRequiredControls

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private def stale (j : Job Unit) : Job Unit :=
  let args := { j.args with gc_sections := false, require_defined := Slice.from ["missing"] (by scalar_tac) }
  { j with args := args }

private def before := stale (job true false false home)
private def zeroed := { home with «def» := .Absolute 0#u64 0#u64 0#u8 false }
private def after := { before.res with globals := alloc.vec.Vec.from [zeroed] (by scalar_tac) }

private def trial : Path Unit where
  base := DriverDiagClosed.Controls.instCallsUnit_driverDiagClosedControls
  policy := DriverQuietRequired.Controls.policy
  elf := elf
  dsos := Slice.new _
  allocate := true
  print := false
  finish := ⟨id,id,id⟩
  sites := ⟨fun _ _ => some after,fun _ => some,
    fun _ shared script r => match shared,script with
      | false,some none => some r
      | _,_ => none,
    fun _ => some,fun _ mask _ => if mask.isNone then some () else none⟩

/-- The one-slot rewrite survives the projected reference check and is
the state used by both the installed diagnostic and its back function. -/
theorem changed :
    before.args.require_defined.val = ["missing"] ∧ before.res ≠ after ∧
    Outcome trial before after := by
  have aliases : Writes AliasWrite before.res after := by
    refine ⟨rfl,rfl,?_⟩
    intro i g hit
    cases i with
    | zero =>
      have eq : zeroed = g := Option.some.inj hit
      subst g
      exact ⟨home,rfl,.inr ⟨⟨⟨1#u32,1#u32⟩,rfl⟩,rfl⟩⟩
    | succ n => exact absurd (show (none : Option _) = some g from hit) (by simp)
  have h : Earlier trial before after after :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,aliases,fun _ => rfl,rfl,
      ⟨rfl,rfl,fun _ g hit => ⟨g,hit,.inl rfl⟩⟩,rfl,rfl⟩
  refine ⟨rfl,?_,through trial before after after h rfl rfl rfl ?_ (fun _ mem => nomatch mem)⟩
  · intro eq
    have bad := congrArg (fun r => r.globals.val[0]?.map (·.def)) eq
    change some home.def = some zeroed.def at bad
    cases bad
  · intro g mem
    change g ∈ [home] at mem
    rw [List.mem_singleton.mp mem]
    rfl

/-- Leave both walked globals unchanged for the provider comparison.
Distinguish a Rust refusal from an earlier stop or a foreign panic. -/
private def observePair (q : Path Unit) (provider : Bool) : Option Bool := do
  let g ← walk provider false
  let j ← arrive q (stale (job provider false false g))
  match (@Job.call Unit _ q.installed j).match with
  | .ok (.Ok (),_,_) => some true
  | .ok (.Err _,_,_) => some false
  | _ => none

private def keep := { trial with sites := { trial.sites with discarded_alias_values := fun _ => some } }
#guard observePair keep true == some true
#guard observePair keep false == some false
#guard observePair { keep with sites := { keep.sites with bind := fun _ _ => none } } true == none

-- A real nonempty required list reaches the failing policy environment.
-- The base diagnostic slot alone would have let this call pass.
#guard (match arrive { keep with elf := rooted } before with
  | none => false
  | some j => match (@Job.call Unit _ keep.installed j).match with
    | .vis (.fail .panic) _ => j.args.require_defined.val == ["missing"]
    | _ => false)

#print axioms changed
end LinkReference.Equivalence.DriverDiagnoseJoin.Controls
