import MachoLinkClaim

/-! Check a finished image against what the claim about whole links asks of it:

    MachoLinkClaimMain a.out -arch arm64 -platform_version macos 13.0 13.0 main.o -lSystem -/
namespace MachoLink.Meaning
open CoreLink

/-- Every way to select files, beginning with that of the Lean linker. -/
def ways : List Rules :=
  [false,true].flatMap fun overrides => [false,true].flatMap fun byPlace => [false,true].map fun aliasFirst =>
    { lax := true, overrides, byPlace, aliasFirst }

def report (path : String) (args : List String) : IO Unit := do
  let b ← IO.FS.readBinFile path
  let attempt (rules : Rules) : IO (Result Unit) := do
    let j ← readJob rules args
    return do
      let l ← Link.make j
      let _ ← l.audit (fun x => .ok (l.find x)) b
  match ← attempt { lax := true } with
  | .ok () => pure ()
  | .error e =>
    for rules in ways.drop 1 do
      if (← attempt rules).toBool then IO.println "right"; return
    throw (IO.userError e)
  IO.println "right"

end MachoLink.Meaning

def main : List String → IO UInt32
  | out :: args => do
    try MachoLink.Meaning.report out args; return 0
    catch e => IO.eprintln s!"{out}: {e}"; return 1
  | [] => do IO.eprintln "usage: MachoLinkClaimMain IMAGE LINKER-ARGUMENTS..."; return 2
