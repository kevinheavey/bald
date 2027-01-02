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
  check .section ["move _30"] ["_35"] cleared
  check .section [] [] ⟨.failed,.previous⟩
  check .section [] ["_35"] ⟨.failed,.previous⟩
  check .section [] ["_35","_38"] ⟨.ok,.frame⟩
  check .section [] ["_49"] ⟨.ok,.section⟩
  check .section ["move _81"] ["_49"] ⟨.failed,.section⟩
  check .section ["move _81"] ["_49","_87"] ⟨.ok,.section⟩
  check .section ["move _81"] ["_35","_38"] ⟨.failed,.frame⟩
  check .linker ["move _208"] ["_214","_241"] cleared
  check .linker [] ["_214","_241"] ⟨.failed,.previous⟩
  check .linker [] [] ⟨.failed,.previous⟩
  check .linker [] ["_241"] ⟨.ok,.linker⟩
  check .dynamic [] [] ⟨.ok,.dynamic⟩
  check .dynamic ["move _184"] [] ⟨.ok,.dynamic⟩
  check .dynamic ["move _180","move _184"] [] cleared
  check .weak [] [] cleared
  let redirect := ["move _149","move _154","move _156"]
  check .weak ("move _143" :: redirect) [] cleared
  check .weak redirect [] ⟨.retry,.previous⟩
  for ok in [true,false] do
    let caller : Call := ⟨query .weak redirect [],query .weak [] (if ok then ["_241"] else []),some (fun _ => !ok)⟩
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
