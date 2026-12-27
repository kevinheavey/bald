import DriverInputGroupsControl

namespace LinkReference.Equivalence.DriverProductionRoot.Groups
open Aeneas.Control Control_bald_input Control_bald_input_expansion_group
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def one := Choice.arm "bald_input_expansion_group::RawGroup::One"
def noTarget := region 0 [(0,one)]
def file := region 0 [(0,.other)]
def noPlan (success : Bool) := region 0 [(0,good success),(1,.other)]
def registry (equal : Bool) :=
  region 0 [(3,flag (!equal)),(11,flag false),(15,flag false)]

/-- No callback inspecting a positional script or literal is reached. -/
theorem guards (success : Bool) :
    traces fn_target noTarget 6 = some [[0,1,7]] ∧
    traces fn_literal file 6 = some [[0,4,5]] ∧
    traces fn_registered (noPlan success) 6 =
      some [if success then [0,1,9,10] else [0,9,10]] := by
  cases success <;> decide +kernel

/-- Both any predicates returned false. A stale group vector is
rejected before either predicate can run. -/
theorem registryCases :
    traces fn_registry (registry true) 20 = some [[0,1,2,3,9,10,11,13,14,15,149,150,151]] ∧
    traces fn_registry (registry false) 20 = some [[0,1,2,3,4,5,6,7,8,151]] := by
  decide +kernel

/-- Target change reaches the first assignment, before consulting the
old result. An earlier search directory on Err reaches the second. -/
theorem retries :
    traces fn_groups (row true true) 30 =
      some [[53,54,189,190,191,192,193,194,197,198,199,200,201,202,203,204]] ∧
    traces fn_groups (row false false false) 50 =
      some [[53,54,189,190,191,192,193,194,197,198,215,216,220,222,223,254,255,256,
        262,263,267,268,271,272,273,274,275,277,278,279,286,288,289,290,291,292,
        293,294,295,296,297,298]] := by
  decide +kernel

def finish := region 53 [(54,.arm "core::option::Option::None"),(56,.other),
  (82,next),(84,.other)]

theorem returned :
    traces fn_groups finish 40 = some [[53,54,55,56,78,79,80,81,82,83,84,150,151,
      152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,243]] := by
  decide +kernel

#print axioms guards
#print axioms registryCases
#print axioms retries
#print axioms returned
end LinkReference.Equivalence.DriverProductionRoot.Groups
