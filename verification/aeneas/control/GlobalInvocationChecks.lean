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
  let xs := execute compiled q.ask 621 0
  unless xs == some (outcome k q) && xs.bind decode == some want && assigned k q == want do
    throw (IO.userError s!"wrong {repr k} result for {bits}, {options}: {repr xs}")

def run : IO Unit := do
  check .common [] [] ⟨.ok,.previous⟩
  check .absolute [] [] ⟨.ok,.absolute⟩
  check .discarded [] [] cleared
  check .deferred [] [] cleared
  check .section ["move _32"] ["_18"] cleared
  check .section [] [] ⟨.failed,.previous⟩
  check .section ["move _39"] ["_18"] ⟨.failed,.previous⟩
  check .section ["move _39"] ["_18","_42"] ⟨.ok,.frame⟩
  check .section [] ["_18","_53"] ⟨.ok,.section⟩
  check .section ["move _96"] ["_53"] ⟨.failed,.section⟩
  check .section ["move _96","move _108"] ["_53"] ⟨.ok,.section⟩
  check .section ["move _96","move _120","copy _173"] ["_18","_53"] ⟨.failed,.section⟩
  check .section ["move _96","move _120","copy _173"] ["_18","_53","_176"] ⟨.ok,.section⟩
  check .section ["move _82"] ["_18","_53","_85"] ⟨.ok,.stub⟩
  check .section ["move _82","move _96","move _100"] ["_18","_53","_85"] ⟨.failed,.stub⟩
  check .linker ["move _531","move _536","move _538"] [] cleared
  check .linker ["move _547"] [] cleared
  check .linker ["move _559"] [] cleared
  check .linker ["move _575"] ["_570.0","(_570.0 as variant core::option::Option::Some)._0","_630"] ⟨.failed,.previous⟩
  check .linker [] [] ⟨.failed,.previous⟩
  check .linker [] ["_630"] ⟨.ok,.linker⟩
  check .dynamic [] [] cleared
  check .dynamic [] ["(*_424)","_486"] ⟨.ok,.copy⟩
  check .dynamic ["move _462"] ["(*_424)","_449","_486"] cleared
  check .dynamic ["move _461"] ["(*_424)","_449","_486"] ⟨.ok,.plt⟩
  check .dynamic ["move _467","move _472"] ["(*_424)","_449"] ⟨.ok,.plt⟩
  check .weak [] [] cleared
  let redirect := ["move _283","move _288","move _290"]
  check .weak ("move _277" :: redirect) [] cleared
  check .weak redirect [] ⟨.retry,.previous⟩
  for ok in [true,false] do
    let caller : Call := ⟨query .weak redirect [],query .weak [] (if ok then ["_630"] else []),some (fun _ => !ok)⟩
    let want : Assignment := if ok then ⟨.ok,.linker⟩ else ⟨.failed,.previous⟩
    let delegated : List Fast.Signal := if ok then [.delegate,.compact,.success] else [.delegate,.error]
    unless caller.resolve == want &&
        (execute compiled caller.reentry.ask 621 0).bind decode == some want &&
        execute Fast.actual (caller.answers (fun _ => !ok)).ask 91 0 == some delegated do
      throw (IO.userError "weak retry did not determine the fast caller result")

end GlobalEffects.Examples

def main : IO Unit := do
  GlobalEffects.Examples.run
  IO.println "Checked stored values and error timing for all definition kinds and both retry results."
