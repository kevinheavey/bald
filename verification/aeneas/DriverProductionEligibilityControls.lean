import DriverProductionEligibilityTables

/-! Controls at the actual predicate boundary. No candidate or relocation
walk is run. The same strong field is present even with no live uses. -/
open Aeneas Aeneas.Std Result
namespace bald_undefined_diagnose.DriverProductionEligibility.Controls
open bald_undefined_collect.candidates
open bald_resolve_types (Global)

local instance : Foreign Unit := by constructor <;> exact Unit
local instance : Calls Unit := by constructor <;> intros <;> exact fail .panic

private def unresolved (strong : Std.U32) : Global (σ := Unit) :=
  ⟨(),strong,.WeakUndef,0#u8,0#u8,0#u8,0#u8,.None,false,false,0#u8⟩

private def candidate (g : Global (σ := Unit)) : Option Bool :=
  match (needs_definition g ⟨false,false,false,false⟩).match with
  | .ok answer => some answer
  | _ => none

private def file := unresolved 3#u32
private def forced := unresolved 1#u32
private def expression := unresolved 2#u32
private def weak := unresolved 0#u32

-- No relocation is needed for a file reference to be a candidate.
#guard !clear file && candidate file == some true
#guard !clear forced && candidate forced == some true
#guard !clear expression && candidate expression == some true
#guard clear weak && candidate weak == some false
#guard candidate { file with lost_copy := .Weak } == some true

-- Guaranteed reserved definitions can still have rank zero.
private def reserved : Global (σ := Unit) := { forced with «def» := .LinkerDefined }
#guard clear reserved && candidate reserved == some false
#guard candidate { file with «def» := .DeferredUndef } == some false

-- A placed weak definition beats an undefined demand too.
private def placed : Global (σ := Unit) :=
  { file with rank := 1#u8, «def» := .Section ⟨0#u32,1#u32⟩ }
#guard clear placed && candidate placed == some false
#guard candidate { placed with rank := 3#u8 } == some false

theorem unprovided (strong : Std.U32) :
    clear (unresolved strong) = true ↔ strong = 0#u32 := by
  simp [clear_iff,unresolved]

#print axioms unprovided
end bald_undefined_diagnose.DriverProductionEligibility.Controls
