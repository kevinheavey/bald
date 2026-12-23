import ArgsUnresolved

/-! Short runs of undefined-reference options, seen from an executable. -/
open Aeneas Aeneas.Std Result bald_args_unresolved
namespace UnresolvedPolicyCases
open bald_args_elf (Unresolved OutputKind)

/-- Whether objects and shared libraries are checked. -/
def checks (run : UnresolvedPolicy → Result UnresolvedPolicy) (kind : OutputKind) (left : Bool) : Option (Bool × Bool) :=
  let run := do
    let p ← run ⟨.Inherit,.Inherit⟩
    let r ← p.resolve left
    let mode ← ResolvedPolicy.mode r
    let defs ← ResolvedPolicy.no_undefined r
    let objects ← Unresolved.checks_object_undefined mode kind defs
    let libraries ← ResolvedPolicy.libraries r
    let shared ← Unresolved.checks_shlib_undefined mode kind (libraries matches .Ignore) (libraries matches .Report)
    ok (objects,shared)
  match run.match with
  | .ok r => some r
  | _ => none

def PolicyLeft := checks (fun p => p.set_defs) .Executable true
def PolicyDefs := checks (fun p => do let p ← p.set_defs; p.set_mode .Default) .Shared false
def PolicyLibraries := checks (fun p => do let p ← p.set_undefs; p.set_allow_shlib_undefined true) .Executable false

end UnresolvedPolicyCases
