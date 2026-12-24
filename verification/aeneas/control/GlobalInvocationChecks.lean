import GlobalInvocation

/-! Read the full compiled event stream in value-sensitive examples.
Use different answers for the caller and the redirected invocation. -/
open Aeneas.Control Observe.Contract
namespace GlobalEffects.Examples

private def query (kind : Kind) (values variants : List String) : Tests :=
  { kind, answer := fun
    | .variant place => variants.contains place
    | .value operand => values.contains operand }

private def check (k : Kind) (bits options : List String) (want : Assignment) : IO Unit := do
  let q := query k bits options
  let xs := execute compiled q.ask 196 0
  unless xs == some (outcome k q) && xs.bind decode == some want && assigned k q == want do
    throw (IO.userError s!"wrong {repr k} result for {bits}, {options}: {repr xs}")

def run : IO Unit := do
  check .common [] [] ⟨.ok,.previous⟩
  check .absolute [] [] ⟨.ok,.absolute⟩
  check .discarded [] [] cleared
  check .deferred [] [] cleared
  check .section ["move _29"] ["_34"] cleared
  check .section [] [] ⟨.failed,.previous⟩
  check .section [] ["_34"] ⟨.failed,.previous⟩
  check .section [] ["_34","_37"] ⟨.ok,.frame⟩
  check .section [] ["_48"] ⟨.ok,.section⟩
  check .section ["move _80"] ["_48"] ⟨.failed,.section⟩
  check .section ["move _80"] ["_48","_86"] ⟨.ok,.section⟩
  check .section ["move _80"] ["_34","_37"] ⟨.failed,.frame⟩
  check .linker ["move _207"] ["_213","_240"] cleared
  check .linker [] ["_213","_240"] ⟨.failed,.previous⟩
  check .linker [] [] ⟨.failed,.previous⟩
  check .linker [] ["_240"] ⟨.ok,.linker⟩
  check .dynamic [] [] ⟨.ok,.dynamic⟩
  check .dynamic ["move _183"] [] ⟨.ok,.dynamic⟩
  check .dynamic ["move _179","move _183"] [] cleared
  check .weak [] [] cleared
  let redirect := ["move _148","move _153","move _155"]
  check .weak ("move _142" :: redirect) [] cleared
  check .weak redirect [] ⟨.retry,.previous⟩
  for ok in [true,false] do
    let caller : Call := ⟨query .weak redirect [],query .weak [] (if ok then ["_240"] else []),some (fun _ => !ok)⟩
    let want : Assignment := if ok then ⟨.ok,.linker⟩ else ⟨.failed,.previous⟩
    let delegated : List Fast.Signal := if ok then [.delegate,.compact,.success] else [.delegate,.error]
    unless caller.resolve == want &&
        (execute compiled caller.reentry.ask 196 0).bind decode == some want &&
        execute Fast.actual (caller.answers (fun _ => !ok)).ask 91 0 == some delegated do
      throw (IO.userError "weak retry did not determine the fast caller result")

end GlobalEffects.Examples

def main : IO Unit := do
  GlobalEffects.Examples.run
  IO.println "Checked stored values and error timing for all definition kinds and both retry results."
